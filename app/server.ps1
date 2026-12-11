$ErrorActionPreference = 'Stop'
$root = Split-Path -Parent (Split-Path -Parent $MyInvocation.MyCommand.Path)
$web = Join-Path $root 'app\web'
$assets = Join-Path $root 'assets'
$data = Join-Path $root 'data'
$logs = Join-Path $root 'logs'
foreach ($d in $data, $logs) { if (-not (Test-Path $d)) { New-Item -ItemType Directory -Path $d | Out-Null } }
$utf8 = New-Object System.Text.UTF8Encoding $false
$portFile = Join-Path $data 'port.txt'

function Write-Log([string]$text) {
    $file = Join-Path $logs ('Catalab-' + (Get-Date -Format 'yyyy-MM-dd') + '.log')
    $stamp = Get-Date -Format 'yyyy-MM-dd HH:mm:ss'
    $lines = ($text -split "`n" | Where-Object { $_.Trim() -ne '' } | ForEach-Object { "$stamp  $($_.TrimEnd())" })
    if ($lines) { [System.IO.File]::AppendAllText($file, (($lines -join "`r`n") + "`r`n"), $utf8) }
}

function Open-Window([string]$url) {
    $edge = @(
        "${env:ProgramFiles(x86)}\Microsoft\Edge\Application\msedge.exe",
        "$env:ProgramFiles\Microsoft\Edge\Application\msedge.exe",
        "$env:LOCALAPPDATA\Microsoft\Edge\Application\msedge.exe"
    ) | Where-Object { Test-Path $_ } | Select-Object -First 1
    if ($edge) { Start-Process -FilePath $edge -ArgumentList @("--app=$url", '--window-size=1320,880') }
    else { Start-Process $url }
}

$mutex = New-Object System.Threading.Mutex($false, 'Local\Catalab-4b81d0e3')
if (-not $mutex.WaitOne(0)) {
    if (Test-Path $portFile) {
        $saved = (Get-Content $portFile -Raw).Trim()
        if ($saved -match '^\d{4,5}$') { Open-Window "http://localhost:$saved/" }
    }
    exit
}

Get-ChildItem -Path $logs -Filter 'Catalab-*.log' -ErrorAction SilentlyContinue |
    Where-Object { $_.LastWriteTime -lt (Get-Date).AddDays(-14) } | Remove-Item -Force -ErrorAction SilentlyContinue

$listener = $null
$port = 0
foreach ($p in 18740..18760) {
    try {
        $l = New-Object System.Net.HttpListener
        $l.Prefixes.Add("http://localhost:$p/")
        $l.Start()
        $listener = $l
        $port = $p
        break
    } catch { }
}
if (-not $listener) { Write-Log 'App: could not open a local port (18740-18760)'; exit 1 }
[System.IO.File]::WriteAllText($portFile, [string]$port, $utf8)
Write-Log "App: Catalab 1.0.0 started on port $port"

$mime = @{
    '.html' = 'text/html; charset=utf-8'; '.js' = 'text/javascript; charset=utf-8'; '.css' = 'text/css; charset=utf-8'
    '.svg' = 'image/svg+xml'; '.woff2' = 'font/woff2'; '.ico' = 'image/x-icon'; '.png' = 'image/png'; '.json' = 'application/json'
}

function Send([System.Net.HttpListenerResponse]$res, [byte[]]$bytes, [string]$type, [int]$code = 200) {
    $res.StatusCode = $code
    $res.ContentType = $type
    $res.Headers.Add('Cache-Control', 'no-store')
    $res.Headers.Add('X-Content-Type-Options', 'nosniff')
    $res.Headers.Add('X-Frame-Options', 'DENY')
    $res.Headers.Add('Referrer-Policy', 'no-referrer')
    $res.ContentLength64 = $bytes.Length
    $res.OutputStream.Write($bytes, 0, $bytes.Length)
}
function Send-Text($res, [string]$text, [string]$type = 'application/json', [int]$code = 200) { Send $res ($utf8.GetBytes($text)) $type $code }
function Read-Data([string]$name, [string]$fallback) {
    $f = Join-Path $data $name
    if (Test-Path $f) { $t = [System.IO.File]::ReadAllText($f, $utf8).Trim(); if ($t) { return $t } }
    return $fallback
}
function Write-Data([string]$name, [string]$text) {
    $f = Join-Path $data $name
    $tmp = "$f.tmp"
    [System.IO.File]::WriteAllText($tmp, $text, $utf8)
    Move-Item -Path $tmp -Destination $f -Force
}

Open-Window "http://localhost:$port/"

$origin = "http://localhost:$port"
$maxBody = 4MB
function Test-Json([string]$text) {
    try { $null = ConvertFrom-Json -InputObject $text; return $true } catch { return $false }
}

$last = Get-Date
$seen = $false
while ($listener.IsListening) {
    $task = $listener.GetContextAsync()
    $stop = $false
    while (-not $task.Wait(1000)) {
        $idle = ((Get-Date) - $last).TotalSeconds
        if (($seen -and $idle -gt 180) -or ((-not $seen) -and $idle -gt 120)) { $stop = $true; break }
    }
    if ($stop) { break }
    $ctx = $task.Result
    $req = $ctx.Request
    $res = $ctx.Response
    try {
        $path = $req.Url.AbsolutePath
        $hostOk = $req.Headers['Host'] -eq "localhost:$port"
        $from = $req.Headers['Origin']
        if (-not $hostOk) {
            Send-Text $res 'Forbidden' 'text/plain' 403
        } elseif ($path.StartsWith('/api/')) {
            if ($req.HttpMethod -ne 'POST' -and $path -ne '/api/state') { Send-Text $res '{}' 'application/json' 405; continue }
            if ($req.HttpMethod -eq 'POST' -and $from -ne $origin) { Send-Text $res '{}' 'application/json' 403; continue }
            if ($req.ContentLength64 -gt $maxBody) { Send-Text $res '{}' 'application/json' 413; continue }
            $body = ''
            if ($req.HasEntityBody) {
                $sr = New-Object System.IO.StreamReader($req.InputStream, $utf8)
                $body = $sr.ReadToEnd()
                $sr.Close()
            }
            $last = Get-Date
            $seen = $true
            switch ($path) {
                '/api/state' { Send-Text $res ('{"settings":' + (Read-Data 'settings.json' '{}') + ',"nvram":' + (Read-Data 'nvram.json' 'null') + '}') }
                '/api/settings' { if (Test-Json $body) { Write-Data 'settings.json' $body; Send-Text $res '{}' } else { Send-Text $res '{}' 'application/json' 400 } }
                '/api/nvram' { if (Test-Json $body) { Write-Data 'nvram.json' $body; Send-Text $res '{}' } else { Send-Text $res '{}' 'application/json' 400 } }
                '/api/log' { Write-Log (($body -replace '[^\x09\x0A\x0D\x20-\x7E\u00A0-\uFFFF]', '')); Send-Text $res '{}' }
                '/api/ping' { Send-Text $res '{}' }
                '/api/bye' { Send-Text $res '{}'; $seen = $true; $last = (Get-Date).AddSeconds(-170) }
                default { Send-Text $res '{}' 'application/json' 404 }
            }
        } else {
            $rel = [System.Uri]::UnescapeDataString($path).TrimStart('/')
            if ($rel -eq '') { $rel = 'index.html' }
            $base = $web
            if ($rel.StartsWith('assets/')) { $base = $assets; $rel = $rel.Substring(7) }
            $baseFull = [System.IO.Path]::GetFullPath($base).TrimEnd('\') + '\'
            $full = [System.IO.Path]::GetFullPath((Join-Path $base ($rel -replace '/', '\')))
            if ($req.HttpMethod -eq 'GET' -and $full.StartsWith($baseFull, [System.StringComparison]::OrdinalIgnoreCase) -and (Test-Path $full -PathType Leaf)) {
                $ext = [System.IO.Path]::GetExtension($full).ToLower()
                $type = $mime[$ext]
                if (-not $type) { $type = 'application/octet-stream' }
                Send $res ([System.IO.File]::ReadAllBytes($full)) $type
            } else {
                Send-Text $res 'Not found' 'text/plain' 404
            }
        }
    } catch {
        Write-Log ('App: ' + $_.Exception.Message)
        try { $res.StatusCode = 500 } catch { }
    } finally {
        try { $res.Close() } catch { }
    }
}
$listener.Stop()
Write-Log 'App: Catalab closed'
Remove-Item -Path $portFile -Force -ErrorAction SilentlyContinue
$mutex.ReleaseMutex()
