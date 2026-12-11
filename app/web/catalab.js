'use strict';
const sleep=ms=>new Promise(r=>setTimeout(r,ms));
const rp=(s,n)=>{s=String(s);return s.length>=n?s:s+' '.repeat(n-s.length)};
const lp=(s,n)=>{s=String(s);return s.length>=n?s:' '.repeat(n-s.length)+s};
const z2=n=>String(n).padStart(2,'0');
const z3=n=>String(n).padStart(3,'0');
const MON=['Jan','Feb','Mar','Apr','May','Jun','Jul','Aug','Sep','Oct','Nov','Dec'];
const DOW=['Sun','Mon','Tue','Wed','Thu','Fri','Sat'];
const MODEL='C9200L-48P-4X',SERIAL='JAE25411K9Q',VER='17.09.04a',VERS='17.9.4a',POE_BUDGET=370;
const BASE=[0x70,0x1f,0x53,0xa2,0x4c,0x80];
const macFmt=b=>{const h=b.map(x=>x.toString(16).padStart(2,'0')).join('');return h.slice(0,4)+'.'+h.slice(4,8)+'.'+h.slice(8,12)};
function bmac(n){const v=BASE[4]*256+BASE[5]+n;return macFmt([BASE[0],BASE[1],BASE[2],BASE[3],(v>>8)&255,v&255])}
const BRIDGE=bmac(0),SVIMAC=bmac(0x47);
function randMac(oui){const b=oui.slice();while(b.length<6)b.push(Math.floor(Math.random()*256));return macFmt(b)}
function normMac(s){const h=s.toLowerCase().split('.').map(x=>x.padStart(4,'0')).join('');return h.slice(0,4)+'.'+h.slice(4,8)+'.'+h.slice(8)}
const ip2n=s=>s.split('.').reduce((a,b)=>a*256+ +b,0);
const n2ip=n=>[Math.floor(n/16777216)%256,Math.floor(n/65536)%256,Math.floor(n/256)%256,n%256].join('.');
function isIp(s){const m=/^(\d{1,3})\.(\d{1,3})\.(\d{1,3})\.(\d{1,3})$/.exec(s);return !!m&&m.slice(1).every(x=>+x<=255)}
function maskLen(m){const n=ip2n(m);let c=0,z=false;for(let i=31;i>=0;i--){const bit=Math.floor(n/2**i)%2;if(bit){if(z)return -1;c++}else z=true}return c}
const lenMask=l=>n2ip(l===0?0:(2**32-2**(32-l)));
const netOf=(ip,l)=>{const n=ip2n(ip),s=2**(32-l);return n-(n%s)};
const inNet=(ip,net,l)=>netOf(ip,l)===net;
function wildLen(w){const m=n2ip(2**32-1-ip2n(w));return maskLen(m)}
const XLAT='dsfd;kfoA,.iyewrkldJKDHSUBsgvca69834ncxv9873254k;fg87';
function enc7(pw,seed){let s=z2(seed);for(let i=0;i<pw.length;i++)s+=(pw.charCodeAt(i)^XLAT.charCodeAt((seed+i)%53)).toString(16).toUpperCase().padStart(2,'0');return s}
function dec7(h){if(!/^\d\d([0-9A-Fa-f]{2})+$/.test(h))return null;const seed=+h.slice(0,2);if(seed>15)return null;let s='';for(let i=2;i<h.length;i+=2)s+=String.fromCharCode(parseInt(h.substr(i,2),16)^XLAT.charCodeAt((seed+(i-2)/2)%53));return s}
function strHash(s){let h=2166136261;for(let i=0;i<s.length;i++){h^=s.charCodeAt(i);h=Math.imul(h,16777619)}return h>>>0}
const B64='./0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz';
function hash9(pw,salt){if(!salt){salt='';let x=strHash(pw+Math.random()+Date.now());for(let i=0;i<14;i++){x=Math.imul(x^(i*977),2654435761)>>>0;salt+=B64[x%64]}}let d='',x=strHash(salt+pw);for(let i=0;i<43;i++){x=strHash(salt+pw+x+i);d+=B64[x%64]}return '$9$'+salt+'$'+d}
function checkSecret(stored,pw){if(!stored)return false;const m=/^\$9\$([^$]+)\$/.exec(stored);return !!m&&hash9(pw,m[1])===stored}
const pwShow=o=>o.e?'7 '+enc7(o.p,strHash(o.p)%16):o.p;
const K_START='startup',K_VLAN='vlandat';
const NV={startup:null,vlandat:null};
let saveNv=()=>{};
const store={get(k){return NV[k]?JSON.parse(JSON.stringify(NV[k])):null},set(k,v){NV[k]=JSON.parse(JSON.stringify(v));saveNv()},del(k){NV[k]=null;saveNv()}};
const PORTS=[];for(let i=1;i<=48;i++)PORTS.push('GigabitEthernet1/0/'+i);for(let i=1;i<=4;i++)PORTS.push('TenGigabitEthernet1/1/'+i);
function kindOf(n){return n.startsWith('Gig')?'gi':n.startsWith('Ten')?'te':n.startsWith('Vlan')?'vl':n.startsWith('Port')?'po':'lo'}
const sh=n=>n.replace(/^TenGigabitEthernet/,'Te').replace(/^GigabitEthernet/,'Gi').replace(/^Port-channel/,'Po').replace(/^Loopback/,'Lo').replace(/^Vlan/,'Vl');
const isPhys=n=>{const k=kindOf(n);return k==='gi'||k==='te'};
const pnum=n=>{const m=/(\d+)$/.exec(n);return kindOf(n)==='te'?48+ +m[1]:+m[1]};
const numOf=n=>+(/(\d+)$/.exec(n)[1]);
function ifCmp(order){return(a,b)=>{const ka=order[kindOf(a)],kb=order[kindOf(b)];if(ka!==kb)return ka-kb;return numOf(a)-numOf(b)}}
const RUN_ORDER=ifCmp({lo:0,po:1,gi:2,te:3,vl:4}),BRIEF_ORDER=ifCmp({vl:0,gi:1,te:2,po:3,lo:4});
function mkPort(n){return{name:n,desc:'',shut:false,mode:'dynamic auto',access:1,voice:null,native:1,allowed:null,nonego:false,pf:null,bg:null,cost:null,pprio:null,ps:{on:false,max:1,viol:'shutdown',sticky:false,macs:[]},speed:'auto',duplex:'auto',cg:null,poe:'auto',poeMax:null,cdp:true,l3:false,ip:null,aclIn:null,aclOut:null,trust:false,storm:null}}
function mkSvi(n){return{name:n,desc:'',shut:false,ip:null,sec:[],helper:[],aclIn:null,aclOut:null}}
function mkLine(vty){return{pw:null,login:vty?'login':null,tmo:[10,0],sync:false,transport:null,priv:null,acl:null}}
function defaultState(){
  const S={hostname:'Switch',secret:null,enpw:null,spe:false,motd:null,bLogin:null,bExec:null,domain:null,lookup:true,ns:[],users:{},rsa:null,sshVer:null,sshTmo:null,sshRetry:null,dg:null,routing:false,routes:[],stpMode:'rapid-pvst',stpPrio:{},pfDef:false,bgDef:false,vtpMode:'server',vtpDomain:'',vtpVer:1,vtpPw:null,cdp:true,lldp:false,ntp:[],logHosts:[],logBuf:null,logCon:true,snmp:[],snmpLoc:null,snmpCon:null,acls:{},snoop:false,snoopVlans:[],opt82:true,errCauses:[],errInt:300,http:true,https:true,tz:null,aging:300,macStatic:[],ifaces:{},lines:{con:mkLine(false),vty:[]},lastChange:null};
  for(let i=0;i<16;i++)S.lines.vty.push(mkLine(true));
  PORTS.forEach(n=>S.ifaces[n]=mkPort(n));
  S.ifaces.Vlan1=mkSvi('Vlan1');S.ifaces.Vlan1.shut=true;
  return S;
}
function defaultVlans(){return{1:{name:'default',state:'active',shut:false},1002:{name:'fddi-default',state:'active',shut:false},1003:{name:'token-ring-default',state:'active',shut:false},1004:{name:'fddinet-default',state:'active',shut:false},1005:{name:'trnet-default',state:'active',shut:false}}}
const RESV=v=>v>=1002&&v<=1005;
const BAD_KEYS=new Set(['__proto__','constructor','prototype']);
const clean=x=>x==null?null:JSON.parse(JSON.stringify(x),(k,v)=>BAD_KEYS.has(k)?undefined:v);
const IF_NAME=/^(GigabitEthernet1\/0\/([1-9]|[1-3]\d|4[0-8])|TenGigabitEthernet1\/1\/[1-4]|Vlan([1-9]\d{0,3})|Port-channel([1-9]\d{0,2})|Loopback\d{1,9})$/;
function mergeShape(base,src){if(!src||typeof src!=='object'||Array.isArray(src))return base;for(const k of Object.keys(base)){if(!(k in src))continue;const b=base[k],v=src[k];if(b===null||v===null)base[k]=v;else if(Array.isArray(b))base[k]=Array.isArray(v)?v:b;else if(typeof b==='object')base[k]=mergeShape(b,v);else if(typeof v===typeof b)base[k]=v}return base}
function restoreState(raw){const s=clean(raw)||{};const d=defaultState();const ifs=s.ifaces&&typeof s.ifaces==='object'?s.ifaces:{};delete s.ifaces;mergeShape(d,s);
  if(s.users&&typeof s.users==='object')d.users=Object.fromEntries(Object.entries(s.users).filter(([u,x])=>/^\S{1,64}$/.test(u)&&x&&typeof x==='object'&&(typeof x.secret==='string'||x.pw&&typeof x.pw.p==='string')).map(([u,x])=>[u,{priv:Number.isInteger(x.priv)?x.priv:null,...(typeof x.secret==='string'?{secret:x.secret}:{pw:{p:x.pw.p,e:!!x.pw.e}})}]));
  const pw=o=>o&&typeof o==='object'&&typeof o.p==='string'?{p:o.p,e:!!o.e}:null;
  d.secret=typeof d.secret==='string'?d.secret:null;d.enpw=pw(d.enpw);
  const ln=(x,vty)=>{const l=mergeShape(mkLine(vty),x);l.pw=pw(l.pw);if(!Array.isArray(l.tmo)||l.tmo.length!==2||!l.tmo.every(Number.isInteger))l.tmo=[10,0];if(l.transport&&!Array.isArray(l.transport))l.transport=null;return l};
  const sl=s.lines&&typeof s.lines==='object'?s.lines:{};d.lines={con:ln(sl.con,false),vty:Array.from({length:16},(_,k)=>ln(Array.isArray(sl.vty)?sl.vty[k]:null,true))};
  if(s.acls&&typeof s.acls==='object')d.acls=Object.fromEntries(Object.entries(s.acls).filter(([a,x])=>/^\S{1,64}$/.test(a)&&x&&Array.isArray(x.entries)).map(([a,x])=>[a,{type:x.type==='extended'?'extended':'standard',numbered:!!x.numbered,entries:x.entries.filter(e=>e&&Number.isInteger(e.seq)&&typeof e.text==='string').map(e=>({seq:e.seq,text:e.text,disp:typeof e.disp==='string'?e.disp:e.text,remark:!!e.remark}))}]));
  if(s.stpPrio&&typeof s.stpPrio==='object')d.stpPrio=Object.fromEntries(Object.entries(s.stpPrio).filter(([v,p])=>/^\d{1,4}$/.test(v)&&Number.isInteger(p)));
  for(const n of Object.keys(ifs)){if(!IF_NAME.test(n))continue;const k=kindOf(n);const base=d.ifaces[n]||(k==='vl'||k==='lo'?mkSvi(n):mkPort(n));d.ifaces[n]=mergeShape(base,ifs[n])}
  if(!d.ifaces.Vlan1)d.ifaces.Vlan1=mkSvi('Vlan1');return d}
function restoreVlans(raw){const v=clean(raw);if(!v||typeof v!=='object')return null;const o={};for(const k of Object.keys(v)){const n=+k;if(!/^\d{1,4}$/.test(k)||n<1||n>4094||!v[k]||typeof v[k]!=='object')continue;o[n]=mergeShape({name:'VLAN'+String(n).padStart(4,'0'),state:'active',shut:false},v[k]);o[n].name=String(o[n].name).slice(0,32)}return Object.keys(o).length?o:null}
let S=defaultState(),V=defaultVlans(),MODE='boot',CUR={},PIPE=null;
const R={boot:Date.now(),ports:{},st:{},logbuf:[],arp:{},dirty:false,clockOff:0,clockSet:false,termLen:24,hist:{exec:[],cfg:[]},devSeq:0,promptLen:0,cfgCount:0,vtpRev:0,vlanDat:true};
PORTS.forEach(n=>R.ports[n]=mkRun());
function mkRun(){return{dev:null,linked:false,stp:'BLK',timers:[],errdis:null,errAt:0,learned:[],viol:0,cin:0,cout:0,bin:0,bout:0,bcast:0,resets:0,last:null}}
function saveVlans(){store.set(K_VLAN,V);R.vtpRev++}
function markDirty(){R.dirty=true;S.lastChange=Date.now()+R.clockOff}
function nowD(){const tz=S.tz?S.tz.h*3600e3+Math.sign(S.tz.h||1)*S.tz.m*60e3:0;return new Date(Date.now()+R.clockOff+tz)}
const tzName=()=>S.tz?S.tz.name:'UTC';
const auth=()=>R.clockSet||S.ntp.length?'':'*';
function hms(d,ms){return z2(d.getUTCHours())+':'+z2(d.getUTCMinutes())+':'+z2(d.getUTCSeconds())+(ms?'.'+z3(d.getUTCMilliseconds()):'')}
function ts(){const d=nowD();return auth()+MON[d.getUTCMonth()]+' '+lp(d.getUTCDate(),2)+' '+hms(d,true)}
function clockStr(){const d=nowD();return auth()+hms(d,true)+' '+tzName()+' '+DOW[d.getUTCDay()]+' '+MON[d.getUTCMonth()]+' '+d.getUTCDate()+' '+d.getUTCFullYear()}
function uptime(ms){let s=Math.floor(ms/1000),m=Math.floor(s/60),h=Math.floor(m/60),d=Math.floor(h/24);m%=60;h%=24;const p=[];if(d)p.push(d+(d>1?' days':' day'));if(h)p.push(h+(h>1?' hours':' hour'));p.push(m+(m!==1?' minutes':' minute'));return p.join(', ')}
let onLog=()=>{};
function log(fac,sev,mn,msg){const l=ts()+': %'+fac+'-'+sev+'-'+mn+': '+msg;R.logbuf.push(l);if(R.logbuf.length>400)R.logbuf.shift();if(S.logCon)onLog(l)}
const vlanOk=v=>!!V[v]&&V[v].state==='active'&&!V[v].shut&&!RESV(v);
function vlanStatus(v){const x=V[v];if(RESV(v))return'act/unsup';if(x.state==='suspend')return'suspended';if(x.shut)return'act/lshut';return'active'}
function operMode(n){const i=S.ifaces[n];if(i.l3)return'routed';if(i.mode==='access')return'access';if(i.mode==='trunk')return'trunk';const d=R.ports[n]&&R.ports[n].dev;if(d&&d.type==='switch'&&i.mode==='dynamic desirable')return'trunk';return'access'}
const allowedList=i=>i.allowed===null?Object.keys(V).map(Number).filter(v=>!RESV(v)):i.allowed;
function portVlans(n){const i=S.ifaces[n],m=operMode(n);if(m==='routed')return[];if(m==='access'){const a=[i.access];if(i.voice&&i.voice!==i.access)a.push(i.voice);return a.filter(vlanOk)}return allowedList(i).filter(vlanOk)}
const isUp=n=>{const i=S.ifaces[n],r=R.ports[n];if(!r)return !!i&&kindOf(n)==='po'&&ifState(n).link==='up';return !i.shut&&!r.errdis&&r.linked};
const isFwd=n=>!!R.ports[n]&&isUp(n)&&R.ports[n].stp==='FWD';
function poMembers(id){return PORTS.filter(n=>S.ifaces[n].cg&&S.ifaces[n].cg.id===id)}
function bundled(n){const i=S.ifaces[n],r=R.ports[n];if(!i.cg||!isUp(n))return false;if(i.cg.mode==='on')return true;return r.dev&&r.dev.type==='switch'&&!(i.cg.mode==='passive'&&false)}
function anyFwdInVlan(v){return PORTS.some(n=>isFwd(n)&&portVlans(n).includes(v))}
function ifState(n){const i=S.ifaces[n],k=kindOf(n);let link,proto;
  if(k==='gi'||k==='te'){link=i.shut?'admin':isUp(n)?'up':'down';proto=link==='up'?'up':'down'}
  else if(k==='vl'){const v=numOf(n);link=i.shut?'admin':V[v]&&!RESV(v)&&V[v].state==='active'?'up':'down';proto=link==='up'&&anyFwdInVlan(v)?'up':'down'}
  else if(k==='po'){link=i.shut?'admin':poMembers(numOf(n)).some(bundled)?'up':'down';proto=link==='up'?'up':'down'}
  else{link=i.shut?'admin':'up';proto=link==='up'?'up':'down'}
  return{link,proto}}
let onPanel=()=>{};
function sync(quiet){
  for(const n of Object.keys(S.ifaces).sort(BRIEF_ORDER)){const s=ifState(n),p=R.st[n];
    if(p&&!quiet){
      if(s.link!==p.link){if(s.link==='admin')log('LINK',5,'CHANGED','Interface '+n+', changed state to administratively down');else log('LINK',3,'UPDOWN','Interface '+n+', changed state to '+s.link)}
      if(s.proto!==p.proto)log('LINEPROTO',5,'UPDOWN','Line protocol on Interface '+n+', changed state to '+s.proto)}
    R.st[n]=s}
  for(const n of Object.keys(R.st))if(!S.ifaces[n])delete R.st[n];
  onPanel()}
const OUI={pc:[0x00,0x50,0x79],phone:[0x00,0x1e,0x7a],switch:[0x00,0x19,0xe8],server:[0x00,0x0c,0x29]};
function mkDev(type){R.devSeq++;const m=randMac(OUI[type]);
  if(type==='phone')return{type,name:'SEP'+m.replace(/\./g,'').toUpperCase(),macs:[m],poe:6.3,platform:'Cisco IP Phone 8841',plat:'IP Phone',port:'Port 1',cap:'H P M',lcap:'B,T'};
  if(type==='switch')return{type,name:'ACCESS-SW'+R.devSeq,macs:[m],bridge:m,platform:'C9200L-24T-4G',plat:'C9200L-24',port:'GigabitEthernet1/0/24',cap:'S I',lcap:'B,R'};
  return{type,name:(type==='server'?'SRV':'PC')+R.devSeq,macs:[m],poe:0}}
function later(n,ms,fn){const r=R.ports[n];const t=setTimeout(()=>{r.timers=r.timers.filter(x=>x!==t);fn()},ms);r.timers.push(t)}
function clearT(n){const r=R.ports[n];r.timers.forEach(clearTimeout);r.timers=[]}
const poeOk=n=>kindOf(n)==='gi'&&S.ifaces[n].poe!=='never'&&poeUsed()+6.3<=POE_BUDGET;
function poeUsed(){return PORTS.reduce((a,n)=>{const r=R.ports[n];return a+(r.dev&&r.dev.type==='phone'&&r.powered?r.dev.poe:0)},0)}
function relink(n,delay){const r=R.ports[n],i=S.ifaces[n];if(!r)return;clearT(n);const was=r.linked;r.linked=false;r.stp='BLK';r.learned=[];
  if(r.powered&&(i.shut||i.poe==='never'||!r.dev||r.dev.type!=='phone')){r.powered=false;log('ILPOWER',5,'IEEE_DISCONNECT','Interface '+sh(n)+': PD removed')}
  if(was||!r.dev)sync();
  if(!r.dev||i.shut||r.errdis)return;
  if(r.dev.type==='phone'){if(!poeOk(n)&&!r.powered)return;
    if(!r.powered){later(n,500,()=>log('ILPOWER',7,'DETECT','Interface '+sh(n)+': Power Device detected: IEEE PD'));
      later(n,1100,()=>{r.powered=true;log('ILPOWER',5,'POWER_GRANTED','Interface '+sh(n)+': Power granted');onPanel()})}}
  later(n,delay||(r.dev.type==='phone'?3000:2200),()=>{r.linked=true;r.resets++;afterUp(n)})}
const pfOper=n=>{const i=S.ifaces[n];if(i.pf==='disable')return false;const m=operMode(n);if(i.pf==='on')return m==='access';if(i.pf==='trunk')return true;return S.pfDef&&m==='access'};
const bgOper=n=>{const i=S.ifaces[n];if(i.bg==='enable')return true;if(i.bg==='disable')return false;return S.bgDef&&pfOper(n)};
function afterUp(n){const r=R.ports[n],i=S.ifaces[n];sync();
  if(i.l3){r.stp='FWD';learn(n);sync();return}
  if(r.dev.type==='switch'&&bgOper(n)){log('SPANTREE',2,'BLOCK_BPDUGUARD','Received BPDU on port '+n+' with BPDU Guard enabled. Disabling port.');errDisable(n,'bpduguard');return}
  if(pfOper(n)&&r.dev.type!=='switch'){r.stp='FWD';learn(n);sync();return}
  if(r.dev.type==='switch'&&S.stpMode!=='pvst'){r.stp='LRN';onPanel();later(n,900,()=>{r.stp='FWD';learn(n);sync()});return}
  r.stp=S.stpMode==='pvst'?'LIS':'BLK';onPanel();
  later(n,15000,()=>{r.stp='LRN';onPanel();later(n,15000,()=>{r.stp='FWD';learn(n);sync()})})}
function macVlan(n,mac){const i=S.ifaces[n],r=R.ports[n],m=operMode(n);if(m==='routed')return null;if(m==='trunk')return i.native;if(r.dev&&r.dev.type==='phone'&&r.dev.macs[0]===mac&&i.voice)return i.voice;return i.access}
function learn(n){const r=R.ports[n];if(!r.dev)return;for(const m of r.dev.macs.slice()){learnMac(n,m);if(r.errdis)break}}
function learnMac(n,mac){const r=R.ports[n],i=S.ifaces[n];if(r.stp!=='FWD'||!isUp(n))return;const v=macVlan(n,mac);if(v==null||!vlanOk(v))return;if(r.learned.some(e=>e.mac===mac))return;
  if(i.ps.on){const conf=i.ps.macs.find(e=>e.mac===mac);
    if(!conf){const total=i.ps.macs.length+r.learned.filter(e=>e.secure&&!e.conf).length;
      if(total>=i.ps.max){violation(n,mac,v);return}
      if(i.ps.sticky){i.ps.macs.push({mac,vlan:v,sticky:true});markDirty();r.learned.push({mac,vlan:v,type:'STATIC',secure:true,conf:true})}
      else r.learned.push({mac,vlan:v,type:'STATIC',secure:true})}
    else r.learned.push({mac,vlan:v,type:'STATIC',secure:true,conf:true});
    r.last=mac+':'+v}
  else r.learned.push({mac,vlan:v,type:'DYNAMIC'})}
function violation(n,mac,v){const i=S.ifaces[n],r=R.ports[n];if(i.ps.viol==='protect')return;r.viol++;
  if(i.ps.viol==='restrict'){log('PORT_SECURITY',2,'PSECURE_VIOLATION','Security violation occurred, caused by MAC address '+mac+' on port '+n+'.');return}
  log('PM',4,'ERR_DISABLE','psecure-violation error detected on '+sh(n)+', putting '+sh(n)+' in err-disable state');
  log('PORT_SECURITY',2,'PSECURE_VIOLATION','Security violation occurred, caused by MAC address '+mac+' on port '+n+'.');
  errDisable(n,'psecure-violation',true)}
function errDisable(n,cause,silent){const r=R.ports[n];if(!silent)log('PM',4,'ERR_DISABLE',cause+' error detected on '+sh(n)+', putting '+sh(n)+' in err-disable state');
  clearT(n);r.errdis=cause;r.errAt=Date.now();r.linked=false;r.learned=[];r.stp='BLK';sync();scheduleRecovery(n)}
function scheduleRecovery(n){const r=R.ports[n];if(!r.errdis||!S.errCauses.includes(r.errdis))return;const at=r.errAt;
  setTimeout(()=>{if(r.errdis&&r.errAt===at&&S.errCauses.includes(r.errdis)){log('PM',4,'ERR_RECOVER','Attempting to recover from '+r.errdis+' err-disable state on '+sh(n));r.errdis=null;relink(n)}},S.errInt*1000)}
function plug(n,type){const r=R.ports[n],i=S.ifaces[n];if(r.dev)return;r.dev=mkDev(type);if(type==='switch'&&i.cg){const o=poMembers(i.cg.id).find(m=>m!==n&&R.ports[m].dev&&R.ports[m].dev.type==='switch');if(o){const d=R.ports[o].dev;Object.assign(r.dev,{name:d.name,bridge:d.bridge,macs:d.macs.slice(),port:'GigabitEthernet1/0/'+(23+poMembers(i.cg.id).indexOf(n)+1)})}}relink(n)}
function unplug(n){const r=R.ports[n];if(!r.dev)return;const wasPow=r.powered;r.dev=null;clearT(n);r.linked=false;r.stp='BLK';r.learned=[];if(wasPow){r.powered=false;log('ILPOWER',5,'IEEE_DISCONNECT','Interface '+sh(n)+': PD removed')}sync()}
function addHost(n){const r=R.ports[n];if(!r.dev)return;const m=randMac(OUI.pc);r.dev.macs.push(m);r.dev.hub=true;learnMac(n,m);sync()}
function relearn(n){const r=R.ports[n];if(!r)return;r.learned=[];if(isFwd(n))learn(n)}
function sviUp(v){const s=R.st['Vlan'+v];return s&&s.proto==='up'}
function hostIp(n){const r=R.ports[n],i=S.ifaces[n];if(!r.dev)return null;let ip=null,l;
  if(i.l3){if(!i.ip)return null;ip=i.ip.a;l=i.ip.l}else{const v=macVlan(n,r.dev.macs[0]);const s=S.ifaces['Vlan'+v];if(!s||!s.ip)return null;ip=s.ip.a;l=s.ip.l}
  const net=netOf(ip,l),size=2**(32-l);if(size<4)return null;let h=(pnum(n)+99)%(size-2)+1;let x=net+h;if(n2ip(x)===ip)x=net+(h%(size-2))+1;return n2ip(x)}
function connected(){const L=[];for(const n of Object.keys(S.ifaces)){const i=S.ifaces[n];if(!i.ip)continue;const st=R.st[n];if(!st||st.proto!=='up')continue;[i.ip].concat(i.sec||[]).forEach(x=>L.push({n,a:x.a,l:x.l,net:netOf(x.a,x.l)}))}return L}
function parseVlist(s){if(!/^\d+(-\d+)?(,\d+(-\d+)?)*$/.test(s))return null;const out=new Set();for(const p of s.split(',')){const [a,b]=p.split('-').map(Number);const e=b===undefined?a:b;if(a<1||e>4094||e<a)return null;for(let v=a;v<=e;v++)out.add(v)}return[...out].sort((x,y)=>x-y)}
function vfmt(a){if(!a.length)return'none';const o=[];let s=a[0],p=a[0];for(let k=1;k<=a.length;k++){const v=a[k];if(v===p+1){p=v;continue}o.push(s===p?''+s:s+'-'+p);s=p=v}return o.join(',')}
function lineCfg(l,isCon){const o=[];
  if(l.acl)o.push(' access-class '+l.acl+' in');
  if(l.tmo[0]!==10||l.tmo[1]!==0)o.push(' exec-timeout '+l.tmo[0]+' '+l.tmo[1]);
  if(l.priv!=null)o.push(' privilege level '+l.priv);
  if(l.pw)o.push(' password '+pwShow(l.pw));
  if(l.sync)o.push(' logging synchronous');
  if(l.login==='local')o.push(' login local');else if(l.login==='login'&&!isCon)o.push(' login');else if(l.login==='login')o.push(' login');
  if(l.transport)o.push(' transport input '+l.transport.join(' '));
  if(isCon)o.push(' stopbits 1');
  return o}
function aclLine(e,numbered,name){return(numbered?'access-list '+name+' ':' ')+e.text}
function ifCfg(n){const i=S.ifaces[n],k=kindOf(n),L=['interface '+n];
  if(i.desc)L.push(' description '+i.desc);
  if(k==='vl'||k==='lo'){
    if(i.ip){L.push(' ip address '+i.ip.a+' '+lenMask(i.ip.l));(i.sec||[]).forEach(x=>L.push(' ip address '+x.a+' '+lenMask(x.l)+' secondary'))}else L.push(' no ip address');
    (i.helper||[]).forEach(h=>L.push(' ip helper-address '+h));
    if(i.aclIn)L.push(' ip access-group '+i.aclIn+' in');if(i.aclOut)L.push(' ip access-group '+i.aclOut+' out');
    if(i.shut)L.push(' shutdown');return L}
  if(i.l3){L.push(' no switchport');if(i.ip)L.push(' ip address '+i.ip.a+' '+lenMask(i.ip.l));else L.push(' no ip address')}
  else{
    if(i.access!==1)L.push(' switchport access vlan '+i.access);
    if(i.native!==1)L.push(' switchport trunk native vlan '+i.native);
    if(i.allowed!==null)L.push(' switchport trunk allowed vlan '+vfmt(i.allowed));
    if(i.mode!=='dynamic auto')L.push(' switchport mode '+i.mode);
    if(i.nonego)L.push(' switchport nonegotiate');
    if(i.voice)L.push(' switchport voice vlan '+i.voice);
    if(i.ps.max!==1)L.push(' switchport port-security maximum '+i.ps.max);
    if(i.ps.viol!=='shutdown')L.push(' switchport port-security violation '+i.ps.viol);
    if(i.ps.sticky)L.push(' switchport port-security mac-address sticky');
    i.ps.macs.forEach(m=>L.push(' switchport port-security mac-address '+(m.sticky?'sticky ':'')+m.mac));
    if(i.ps.on)L.push(' switchport port-security');
  }
  if(i.aclIn)L.push(' ip access-group '+i.aclIn+' in');if(i.aclOut)L.push(' ip access-group '+i.aclOut+' out');
  if(i.speed!=='auto')L.push(' speed '+i.speed);if(i.duplex!=='auto')L.push(' duplex '+i.duplex);
  if(i.poe==='never')L.push(' power inline never');else if(i.poe==='static')L.push(' power inline static'+(i.poeMax?' max '+i.poeMax:''));else if(i.poeMax)L.push(' power inline auto max '+i.poeMax);
  if(!i.cdp)L.push(' no cdp enable');
  if(i.storm)L.push(' storm-control broadcast level '+i.storm);
  if(i.cg)L.push(' channel-group '+i.cg.id+' mode '+i.cg.mode);
  if(i.pf==='on')L.push(' spanning-tree portfast');else if(i.pf==='trunk')L.push(' spanning-tree portfast trunk');else if(i.pf==='disable')L.push(' spanning-tree portfast disable');
  if(i.bg)L.push(' spanning-tree bpduguard '+i.bg);
  if(i.cost)L.push(' spanning-tree cost '+i.cost);if(i.pprio!=null)L.push(' spanning-tree port-priority '+i.pprio);
  if(i.trust)L.push(' ip dhcp snooping trust');
  if(i.shut)L.push(' shutdown');
  return L}
function genRun(){const L=[];const d=S.lastChange?new Date(S.lastChange):null;
  L.push('!');if(d)L.push('! Last configuration change at '+hms(d)+' '+tzName()+' '+DOW[d.getUTCDay()]+' '+MON[d.getUTCMonth()]+' '+d.getUTCDate()+' '+d.getUTCFullYear()+' by console');
  L.push('!','version 17.9','service timestamps debug datetime msec','service timestamps log datetime msec');
  if(S.spe)L.push('service password-encryption');
  L.push('service call-home','platform punt-keepalive disable-kernel-core','!','hostname '+S.hostname,'!','!');
  if(S.secret)L.push('enable secret '+(S.secret.startsWith('$9$')?'9 ':S.secret.startsWith('$1$')?'5 ':'8 ')+S.secret);
  if(S.enpw)L.push('enable password '+pwShow(S.enpw));
  L.push('!','no aaa new-model','switch 1 provision c9200l-48p-4x');
  if(S.tz)L.push('clock timezone '+S.tz.name+' '+S.tz.h+' '+S.tz.m);
  if(S.routing)L.push('ip routing');
  L.push('!');
  if(!S.lookup)L.push('no ip domain lookup');
  if(S.domain)L.push('ip domain name '+S.domain);
  if(S.ns.length)L.push('ip name-server '+S.ns.join(' '));
  L.push('!','!','!','login on-success log');
  if(S.snoop){if(S.snoopVlans.length)L.push('ip dhcp snooping vlan '+vfmt(S.snoopVlans));if(!S.opt82)L.push('no ip dhcp snooping information option');L.push('ip dhcp snooping')}
  L.push('!');
  if(S.vtpDomain)L.push('vtp domain '+S.vtpDomain);
  if(S.vtpMode!=='server')L.push('vtp mode '+S.vtpMode);
  if(S.vtpVer!==1)L.push('vtp version '+S.vtpVer);
  L.push('!','!','!','license boot level network-essentials addon dna-essentials','!','!','diagnostic bootup level minimal','!');
  L.push('spanning-tree mode '+S.stpMode);
  if(S.pfDef)L.push('spanning-tree portfast default');
  if(S.bgDef)L.push('spanning-tree portfast bpduguard default');
  L.push('spanning-tree extend system-id');
  const pv={};Object.keys(S.stpPrio).forEach(v=>{(pv[S.stpPrio[v]]=pv[S.stpPrio[v]]||[]).push(+v)});
  Object.keys(pv).sort((a,b)=>a-b).forEach(p=>L.push('spanning-tree vlan '+vfmt(pv[p].sort((a,b)=>a-b))+' priority '+p));
  S.errCauses.forEach(c=>L.push('errdisable recovery cause '+c));
  if(S.errInt!==300)L.push('errdisable recovery interval '+S.errInt);
  if(S.aging!==300)L.push('mac address-table aging-time '+S.aging);
  S.macStatic.forEach(m=>L.push('mac address-table static '+m.mac+' vlan '+m.vlan+' interface '+m.ifn));
  L.push('memory free low-watermark processor 11071','!');
  Object.keys(S.users).forEach(u=>{const x=S.users[u];L.push('username '+u+(x.priv!=null?' privilege '+x.priv:'')+(x.secret?' secret 9 '+x.secret:' password '+pwShow(x.pw)))});
  L.push('!','redundancy',' mode sso','!','!','!','!','!','transceiver type all',' monitoring','!');
  if(S.vtpMode==='transparent'||S.vtpMode==='off'){Object.keys(V).map(Number).filter(v=>v!==1&&!RESV(v)).sort((a,b)=>a-b).forEach(v=>{L.push('vlan '+v);if(V[v].name!=='VLAN'+String(v).padStart(4,'0'))L.push(' name '+V[v].name);if(V[v].state!=='active')L.push(' state suspend');if(V[v].shut)L.push(' shutdown');L.push('!')})}
  L.push('!','class-map match-any system-cpp-police-ios-routing',' description L2 Protocol Packets','!','policy-map system-cpp-policy','!');
  Object.keys(S.ifaces).sort(RUN_ORDER).forEach(n=>{L.push(...ifCfg(n),'!')});
  L.push('ip forward-protocol nd');
  if(S.http)L.push('ip http server');L.push('ip http authentication local');if(S.https)L.push('ip http secure-server');
  if(S.dg)L.push('ip default-gateway '+S.dg);
  S.routes.forEach(r=>L.push('ip route '+r.net+' '+r.mask+' '+r.nh+(r.ad!==1?' '+r.ad:'')));
  if(S.sshVer)L.push('ip ssh version '+S.sshVer);if(S.sshTmo)L.push('ip ssh time-out '+S.sshTmo);if(S.sshRetry!=null)L.push('ip ssh authentication-retries '+S.sshRetry);
  L.push('!');
  Object.keys(S.acls).forEach(a=>{const x=S.acls[a];if(x.numbered)return;L.push('ip access-list '+x.type+' '+a);x.entries.forEach(e=>L.push(' '+e.seq+' '+e.text))});
  L.push('!');
  Object.keys(S.acls).forEach(a=>{const x=S.acls[a];if(!x.numbered)return;x.entries.forEach(e=>L.push('access-list '+a+' '+e.text))});
  S.logHosts.forEach(h=>L.push('logging host '+h));if(S.logBuf)L.push('logging buffered '+S.logBuf);if(!S.logCon)L.push('no logging console');
  S.snmp.forEach(c=>L.push('snmp-server community '+c.name+' '+c.mode+(c.acl?' '+c.acl:'')));
  if(S.snmpLoc)L.push('snmp-server location '+S.snmpLoc);if(S.snmpCon)L.push('snmp-server contact '+S.snmpCon);
  L.push('!','!','!','control-plane',' service-policy input system-cpp-policy','!');
  if(S.bLogin)L.push('banner login ^C'+S.bLogin+'^C');if(S.motd)L.push('banner motd ^C'+S.motd+'^C');if(S.bExec)L.push('banner exec ^C'+S.bExec+'^C');
  L.push('!','line con 0',...lineCfg(S.lines.con,true));
  const groups=[];let st=0;for(let k=1;k<=16;k++){if(k===16||k===5||JSON.stringify(S.lines.vty[k])!==JSON.stringify(S.lines.vty[st])){groups.push([st,k-1]);st=k}}
  groups.forEach(([a,b])=>L.push('line vty '+a+(b!==a?' '+b:''),...lineCfg(S.lines.vty[a],false)));
  L.push('!');S.ntp.forEach(x=>L.push('ntp server '+x.ip+(x.prefer?' prefer':'')));
  L.push('!','!','!','!','!','end');
  return L}
function statusStr(n){const i=S.ifaces[n],r=R.ports[n];if(kindOf(n)==='po'){return i.shut?'disabled':ifState(n).link==='up'?'connected':'notconnect'}
  if(i.shut)return'disabled';if(r.errdis)return'err-disabled';if(!r.linked)return'notconnect';if(!i.l3&&operMode(n)==='access'&&!V[i.access])return'inactive';return'connected'}
function spd(n){const i=S.ifaces[n],te=kindOf(n)==='te';const up=isUp(n);
  let s=i.speed==='auto'?(up?(te?'a-10G':'a-1000'):'auto'):(i.speed==='10000'?'10G':i.speed),d=i.duplex==='auto'?(up?'a-full':'auto'):i.duplex;if(te&&i.speed==='auto'&&!up){s='10G';d='full'}return{s,d}}
function ifType(n){if(kindOf(n)==='te'){const r=R.ports[n];return r.dev?'SFP-10GBase-SR':'Not Present'}return'10/100/1000BaseTX'}
function showIntStatus(filter){out('');out('Port         Name               Status       Vlan       Duplex  Speed Type');
  const list=[...PORTS,...Object.keys(S.ifaces).filter(n=>kindOf(n)==='po').sort(RUN_ORDER)];
  for(const n of list){const i=S.ifaces[n],st=statusStr(n);if(filter&&!filter(n,st))continue;const{s,d}=spd(n);
    let vl=i.l3?'routed':operMode(n)==='trunk'&&st==='connected'?'trunk':i.mode==='trunk'?'trunk':String(i.access);if(kindOf(n)==='po')vl=i.mode==='trunk'?'trunk':String(i.access);
    out(rp(sh(n),13)+rp(i.desc.slice(0,18),19)+rp(st,13)+rp(vl,11)+lp(d,6)+' '+lp(s,6)+' '+(kindOf(n)==='po'?'':ifType(n)))}}
function showErrStatus(){out('');out('Port         Name               Status       Reason               Err-disabled Vlans');
  PORTS.filter(n=>R.ports[n].errdis&&!S.ifaces[n].shut).forEach(n=>out(rp(sh(n),13)+rp(S.ifaces[n].desc.slice(0,18),19)+rp('err-disabled',13)+R.ports[n].errdis))}
function showIpBrief(){out('Interface              IP-Address      OK? Method Status                Protocol');
  for(const n of Object.keys(S.ifaces).sort(BRIEF_ORDER)){const i=S.ifaces[n],s=ifState(n);
    const status=s.link==='admin'?'administratively down':s.link;out(rp(n,23)+rp(i.ip?i.ip.a:'unassigned',16)+'YES '+rp(i.ip?'manual':'unset',7)+rp(status,22)+s.proto)}}
function showIntDesc(){out('Interface                      Status         Protocol Description');
  for(const n of Object.keys(S.ifaces).sort(BRIEF_ORDER)){const s=ifState(n);out(rp(sh(n),31)+rp(s.link==='admin'?'admin down':s.link,15)+rp(s.proto,9)+S.ifaces[n].desc)}}
function showIntDetail(n){const i=S.ifaces[n],k=kindOf(n),s=ifState(n),r=R.ports[n];
  const ls=s.link==='admin'?'administratively down':s.link;
  let tail='';if(isPhys(n)){const st=statusStr(n);tail=' ('+st+')'}
  out(n+' is '+ls+', line protocol is '+s.proto+tail+' ');
  if(k==='vl'){out('  Hardware is Ethernet SVI, address is '+SVIMAC+' (bia '+SVIMAC+')');if(i.desc)out('  Description: '+i.desc);if(i.ip)out('  Internet address is '+i.ip.a+'/'+i.ip.l);
    out('  MTU 1500 bytes, BW 1000000 Kbit/sec, DLY 10 usec, ','     reliability 255/255, txload 1/255, rxload 1/255','  Encapsulation ARPA, loopback not set','  Keepalive not supported ','  ARP type: ARPA, ARP Timeout 04:00:00','  Last input never, output never, output hang never','  Last clearing of "show interface" counters never','  Input queue: 0/375/0/0 (size/max/drops/flushes); Total output drops: 0','  Queueing strategy: fifo','  Output queue: 0/40 (size/max)','  5 minute input rate 0 bits/sec, 0 packets/sec','  5 minute output rate 0 bits/sec, 0 packets/sec','     0 packets input, 0 bytes, 0 no buffer','     0 packets output, 0 bytes, 0 underruns','     0 output errors, 0 interface resets');return}
  if(k==='lo'){out('  Hardware is Loopback');if(i.desc)out('  Description: '+i.desc);if(i.ip)out('  Internet address is '+i.ip.a+'/'+i.ip.l);out('  MTU 1514 bytes, BW 8000000 Kbit/sec, DLY 5000 usec, ','  Encapsulation LOOPBACK, loopback not set');return}
  if(k==='po'){const mem=poMembers(numOf(n));out('  Hardware is EtherChannel, address is '+bmac(0x60+numOf(n))+' (bia '+bmac(0x60+numOf(n))+')');if(i.desc)out('  Description: '+i.desc);
    out('  MTU 1500 bytes, BW '+(mem.filter(bundled).length*1000000||1000000)+' Kbit/sec, DLY 10 usec, ','  Members in this channel: '+mem.filter(bundled).map(sh).join(' '));return}
  const mac=bmac(pnum(n)),te=k==='te',up=isUp(n);
  out('  Hardware is '+(te?'Ten Gigabit Ethernet':'Gigabit Ethernet')+', address is '+mac+' (bia '+mac+')');if(i.desc)out('  Description: '+i.desc);if(i.l3&&i.ip)out('  Internet address is '+i.ip.a+'/'+i.ip.l);
  out('  MTU 1500 bytes, BW '+(te?'10000000':'1000000')+' Kbit/sec, DLY 10 usec, ','     reliability 255/255, txload 1/255, rxload 1/255','  Encapsulation ARPA, loopback not set','  Keepalive set (10 sec)');
  out(up?'  Full-duplex, '+(te?'10Gb/s':'1000Mb/s')+', media type is '+ifType(n):'  Auto-duplex, Auto-speed, media type is '+ifType(n));
  out('  input flow-control is on, output flow-control is unsupported ','  ARP type: ARPA, ARP Timeout 04:00:00','  Last input '+(up?'00:00:0'+Math.floor(Math.random()*9):'never')+', output '+(up?'00:00:01':'never')+', output hang never','  Last clearing of "show interface" counters never','  Input queue: 0/2000/0/0 (size/max/drops/flushes); Total output drops: 0','  Queueing strategy: fifo','  Output queue: 0/40 (size/max)');
  out('  5 minute input rate '+(up?Math.floor(Math.random()*2000):0)+' bits/sec, '+(up?1:0)+' packets/sec','  5 minute output rate '+(up?Math.floor(2000+Math.random()*3000):0)+' bits/sec, '+(up?3:0)+' packets/sec');
  out('     '+r.cin+' packets input, '+r.bin+' bytes, 0 no buffer','     Received '+r.bcast+' broadcasts ('+Math.floor(r.bcast/2)+' multicasts)','     0 runts, 0 giants, 0 throttles ','     0 input errors, 0 CRC, 0 frame, 0 overrun, 0 ignored','     0 watchdog, '+Math.floor(r.bcast/2)+' multicast, 0 pause input','     0 input packets with dribble condition detected','     '+r.cout+' packets output, '+r.bout+' bytes, 0 underruns','     0 output errors, 0 collisions, '+r.resets+' interface resets','     0 unknown protocol drops','     0 babbles, 0 late collision, 0 deferred','     0 lost carrier, 0 no carrier, 0 pause output','     0 output buffer failures, 0 output buffers swapped out')}
function showSwitchport(n){const i=S.ifaces[n],m=operMode(n),up=isUp(n);out('Name: '+sh(n));
  if(i.l3){out('Switchport: Disabled');return}
  out('Switchport: Enabled','Administrative Mode: '+(i.mode==='access'?'static access':i.mode),'Operational Mode: '+(!up?'down':m==='trunk'?'trunk':'static access'),'Administrative Trunking Encapsulation: dot1q','Operational Trunking Encapsulation: '+(up&&m==='trunk'?'dot1q':'native'),'Negotiation of Trunking: '+(i.nonego||i.mode==='access'?'Off':'On'),
    'Access Mode VLAN: '+i.access+' ('+(V[i.access]?V[i.access].name:'Inactive')+')','Trunking Native Mode VLAN: '+i.native+' ('+(V[i.native]?V[i.native].name:'Inactive')+')','Administrative Native VLAN tagging: enabled','Voice VLAN: '+(i.voice?i.voice+' ('+(V[i.voice]?V[i.voice].name:'Inactive')+')':'none'),
    'Administrative private-vlan host-association: none ','Administrative private-vlan mapping: none ','Operational private-vlan: none','Trunking VLANs Enabled: '+(i.allowed===null?'ALL':vfmt(i.allowed)),'Pruning VLANs Enabled: 2-1001','Capture Mode Disabled','Capture VLANs Allowed: ALL','','Protected: false','Unknown unicast blocked: disabled','Unknown multicast blocked: disabled','Appliance trust: none')}
function showTrunk(){const T=PORTS.filter(n=>isUp(n)&&operMode(n)==='trunk');if(!T.length)return;
  const mode=n=>S.ifaces[n].mode==='trunk'?'on':S.ifaces[n].mode.replace('dynamic ','');
  out('','Port        Mode             Encapsulation  Status        Native vlan');T.forEach(n=>out(rp(sh(n),12)+rp(mode(n),17)+rp('802.1q',15)+rp('trunking',14)+S.ifaces[n].native));
  out('','Port        Vlans allowed on trunk');T.forEach(n=>out(rp(sh(n),12)+(S.ifaces[n].allowed===null?'1-4094':vfmt(S.ifaces[n].allowed))));
  out('','Port        Vlans allowed and active in management domain');T.forEach(n=>out(rp(sh(n),12)+vfmt(portVlans(n))));
  out('','Port        Vlans in spanning tree forwarding state and not pruned');T.forEach(n=>out(rp(sh(n),12)+(R.ports[n].stp==='FWD'?vfmt(portVlans(n)):'none')))}
function vlanPorts(v){return PORTS.filter(n=>{const i=S.ifaces[n];if(i.l3)return false;if(isUp(n)&&operMode(n)==='trunk')return false;if(i.mode==='trunk')return false;return i.access===v||i.voice===v}).map(sh)}
function vlanRows(list){out('','VLAN Name                             Status    Ports','---- -------------------------------- --------- -------------------------------');
  for(const v of list){const p=vlanPorts(v);const head=rp(v,5)+rp(V[v].name.slice(0,32),33)+rp(vlanStatus(v),10);
    if(!p.length){out(head);continue}for(let k=0;k<p.length;k+=4)out((k===0?head:' '.repeat(48))+p.slice(k,k+4).join(', '))}}
function vlanTypes(list){out('','VLAN Type  SAID       MTU   Parent RingNo BridgeNo Stp  BrdgMode Trans1 Trans2','---- ----- ---------- ----- ------ ------ -------- ---- -------- ------ ------');
  const ty={1002:'fddi ',1003:'tr   ',1004:'fdnet',1005:'trnet'};list.forEach(v=>out(rp(v,5)+(ty[v]||'enet ')+' '+rp(100000+v,11)+'1500  -      -      -        '+(v===1004||v===1005?'ieee ':'-    ')+'-        0      0'));
  out('','Remote SPAN VLANs','------------------------------------------------------------------------------','','','Primary Secondary Type              Ports','------- --------- ----------------- ------------------------------------------','')}
const vlanIds=()=>Object.keys(V).map(Number).sort((a,b)=>a-b);
function showMac(f){out('          Mac Address Table','-------------------------------------------','','Vlan    Mac Address       Type        Ports','----    -----------       --------    -----');let c=0;
  if(!f){['0100.0ccc.cccc','0100.0ccc.cccd','0180.c200.0000','0180.c200.0001','0180.c200.0002','0180.c200.0003','0180.c200.0004','0180.c200.0005','0180.c200.0006','0180.c200.0007','0180.c200.0008','0180.c200.0009','0180.c200.000a','0180.c200.000b','0180.c200.000c','0180.c200.000d','0180.c200.000e','0180.c200.000f','0180.c200.0010','ffff.ffff.ffff'].forEach(m=>{out(' All    '+m+'    STATIC      CPU');c++})}
  const rows=[];Object.keys(S.ifaces).filter(n=>kindOf(n)==='vl'&&ifState(n).link==='up').forEach(n=>rows.push({vlan:numOf(n),mac:SVIMAC,type:'STATIC',port:sh(n)}));
  S.macStatic.forEach(m=>rows.push({vlan:m.vlan,mac:m.mac,type:'STATIC',port:sh(m.ifn)}));
  PORTS.forEach(n=>R.ports[n].learned.forEach(e=>{let p=sh(n);const i=S.ifaces[n];if(i.cg&&bundled(n))p='Po'+i.cg.id;rows.push({vlan:e.vlan,mac:e.mac,type:e.type,port:p,ifn:n})}));
  rows.sort((a,b)=>a.vlan-b.vlan||a.mac.localeCompare(b.mac)).filter(x=>!f||f(x)).forEach(x=>{out(lp(x.vlan,4)+'    '+x.mac+'    '+rp(x.type,12)+x.port);c++});
  out('Total Mac Addresses for this criterion: '+c)}
function cost(n){const i=S.ifaces[n];if(i.cost)return i.cost;const sp=i.speed;if(kindOf(n)==='te')return 2;if(sp==='100')return 19;if(sp==='10')return 100;return 4}
function stpPorts(v){const L=[],seen=new Set();PORTS.forEach(n=>{if(!isUp(n)||S.ifaces[n].l3||!portVlans(n).includes(v))return;const i=S.ifaces[n];if(i.cg&&bundled(n)){const po='Port-channel'+i.cg.id;if(!seen.has(po)){seen.add(po);L.push({n:po,m:n})}}else L.push({n,m:n})});return L}
const stpInst=v=>stpPorts(v);
function myPrio(v){return S.stpPrio[v]!=null?S.stpPrio[v]:32768}
function stpRoot(v){let best={prio:myPrio(v)+v,mac:BRIDGE,port:null};
  stpPorts(v).forEach(p=>{const d=R.ports[p.m].dev;if(d&&d.type==='switch'){const c={prio:32768+v,mac:d.bridge,port:p.n};if(c.prio<best.prio||c.prio===best.prio&&c.mac<best.mac)best=c}});return best}
const pcost=n=>kindOf(n)==='po'?3:cost(n);
const pnbr=n=>kindOf(n)==='po'?2080+numOf(n):pnum(n);
const proto=()=>S.stpMode==='pvst'?'ieee':S.stpMode==='mst'?'mstp':'rstp';
function showStpVlan(v,iface){const ports=stpPorts(v);if(!ports.length)return false;const rt=stpRoot(v),me=rt.port===null,p=myPrio(v);
  out('',S.stpMode==='mst'?'MST0':'VLAN'+String(v).padStart(4,'0'),'  Spanning tree enabled protocol '+proto(),'  Root ID    Priority    '+rt.prio,'             Address     '+rt.mac);
  if(me)out('             This bridge is the root');else out('             Cost        '+pcost(rt.port),'             Port        '+pnbr(rt.port)+' ('+rt.port+')');
  out('             Hello Time   2 sec  Max Age 20 sec  Forward Delay 15 sec','','  Bridge ID  Priority    '+(p+v)+'  (priority '+p+' sys-id-ext '+v+')','             Address     '+BRIDGE,'             Hello Time   2 sec  Max Age 20 sec  Forward Delay 15 sec','             Aging Time  '+S.aging+' sec','',
    'Interface           Role Sts Cost      Prio.Nbr Type','------------------- ---- --- --------- -------- --------------------------------');
  ports.filter(x=>!iface||x.n===iface||x.m===iface).forEach(x=>{const role=x.n===rt.port?'Root':'Desg';const edge=pfOper(x.m)&&R.ports[x.m].dev.type!=='switch';
    out(rp(sh(x.n),20)+rp(role,5)+rp(R.ports[x.m].stp,4)+rp(pcost(x.n),10)+rp((S.ifaces[x.n].pprio!=null?S.ifaces[x.n].pprio:128)+'.'+pnbr(x.n),9)+'P2p'+(edge?' Edge':''))});out('');return true}
function activeVlans(){const s=new Set();PORTS.forEach(n=>{if(isUp(n)&&!S.ifaces[n].l3)portVlans(n).forEach(v=>s.add(v))});return[...s].sort((a,b)=>a-b)}
function showStp(){const vs=activeVlans();if(!vs.length){out('No spanning tree instances exist.');out('');return}if(S.stpMode==='mst'){showStpVlan(vs[0]);return}vs.forEach(v=>showStpVlan(v))}
function showStpSummary(){const vs=activeVlans();const rootFor=vs.filter(v=>stpRoot(v).port===null).map(v=>'VLAN'+String(v).padStart(4,'0'));
  out('Switch is in '+S.stpMode+' mode','Root bridge for: '+(rootFor.join(', ')||'none'),'Extended system ID                      is enabled','Portfast Default                        is '+(S.pfDef?'enabled':'disabled'),'Portfast Edge BPDU Guard Default        is '+(S.bgDef?'enabled':'disabled'),'Portfast Edge BPDU Filter Default       is disabled','Loopguard Default                       is disabled','PVST Simulation Default                 is enabled but inactive in '+S.stpMode+' mode','Bridge Assurance                        is enabled','EtherChannel misconfig guard            is enabled','Configured Pathcost method used is short','UplinkFast                              is disabled','BackboneFast                            is disabled','',
    'Name                   Blocking Listening Learning Forwarding STP Active','---------------------- -------- --------- -------- ---------- ----------');
  let t=[0,0,0,0,0];vs.forEach(v=>{const p=stpPorts(v).map(x=>x.m);const c=[p.filter(n=>R.ports[n].stp==='BLK').length,p.filter(n=>R.ports[n].stp==='LIS').length,p.filter(n=>R.ports[n].stp==='LRN').length,p.filter(n=>R.ports[n].stp==='FWD').length,p.length];c.forEach((x,k)=>t[k]+=x);
    out(rp('VLAN'+String(v).padStart(4,'0'),22)+lp(c[0],9)+lp(c[1],10)+lp(c[2],9)+lp(c[3],11)+lp(c[4],11))});
  out('---------------------- -------- --------- -------- ---------- ----------',rp(vs.length+' vlan'+(vs.length!==1?'s':''),22)+lp(t[0],9)+lp(t[1],10)+lp(t[2],9)+lp(t[3],11)+lp(t[4],11))}
function nbrs(){return PORTS.filter(n=>isUp(n)&&R.ports[n].dev&&(R.ports[n].dev.type==='phone'||R.ports[n].dev.type==='switch'))}
function showCdp(detail){if(!S.cdp){out('% CDP is not enabled');return}const N=nbrs().filter(n=>S.ifaces[n].cdp);
  if(detail){N.forEach(n=>{const d=R.ports[n].dev;out('-------------------------','Device ID: '+d.name,'Entry address(es): ',hostIp(n)?'  IP address: '+hostIp(n):'','Platform: '+d.platform+',  Capabilities: '+(d.type==='switch'?'Switch IGMP':'Host Phone Two-port Mac Relay'),'Interface: '+n+',  Port ID (outgoing port): '+d.port,'Holdtime : '+(120+Math.floor(Math.random()*59))+' sec','','Version :',d.type==='switch'?'Cisco IOS Software [Cupertino], Catalyst L3 Switch Software (CAT9K_LITE_IOSXE), Version 17.9.4a':'sip88xx.14-2-1-0101-38','','advertisement version: 2','Duplex: full','')});out('','Total cdp entries displayed : '+N.length);return}
  out('Capability Codes: R - Router, T - Trans Bridge, B - Source Route Bridge','                  S - Switch, H - Host, I - IGMP, r - Repeater, P - Phone, ','                  D - Remote, C - CVTA, M - Two-port Mac Relay ','','Device ID        Local Intrfce     Holdtme    Capability  Platform  Port ID');
  N.forEach(n=>{const d=R.ports[n].dev;const li=(kindOf(n)==='te'?'Ten ':'Gig ')+n.replace(/^\D+/,'');const pid=d.port.replace('GigabitEthernet','Gig ');
    if(d.name.length>16){out(d.name);out(' '.repeat(17)+rp(li,18)+rp(lp(120+Math.floor(Math.random()*59),6),11)+rp(lp(d.cap,10),12)+rp(d.plat,10)+pid)}else out(rp(d.name,17)+rp(li,18)+rp(lp(120+Math.floor(Math.random()*59),6),11)+rp(lp(d.cap,10),12)+rp(d.plat,10)+pid)});
  out('','Total cdp entries displayed : '+N.length)}
function showLldp(){if(!S.lldp){out('% LLDP is not enabled');return}const N=nbrs();
  out('','Capability codes:','    (R) Router, (B) Bridge, (T) Telephone, (C) DOCSIS Cable Device','    (W) WLAN Access Point, (P) Repeater, (S) Station, (O) Other','','Device ID           Local Intf     Hold-time  Capability      Port ID');
  N.forEach(n=>{const d=R.ports[n].dev;out(rp(d.name.slice(0,20),20)+rp(sh(n),15)+rp(120,11)+rp(d.lcap,16)+(d.type==='phone'?d.macs[0]:'Gi1/0/24'))});out('','Total entries displayed: '+N.length,'')}
function showEtherSummary(){const ids=[...new Set(PORTS.filter(n=>S.ifaces[n].cg).map(n=>S.ifaces[n].cg.id))].sort((a,b)=>a-b);
  out('Flags:  D - down        P - bundled in port-channel','        I - stand-alone s - suspended','        H - Hot-standby (LACP only)','        R - Layer3      S - Layer2','        U - in use      f - failed to allocate aggregator','','        M - not in use, minimum links not met','        u - unsuitable for bundling','        w - waiting to be aggregated','        d - default port','','        A - formed by Auto LAG','','','Number of channel-groups in use: '+ids.length,'Number of aggregators:           '+ids.length,'','Group  Port-channel  Protocol    Ports','------+-------------+-----------+-----------------------------------------------');
  ids.forEach(id=>{const mem=poMembers(id);const md=S.ifaces[mem[0]].cg.mode;const pr=md==='on'?'-':md==='auto'||md==='desirable'?'PAgP':'LACP';const up=mem.some(bundled);
    const fl=n=>!isUp(n)?'D':bundled(n)?'P':md==='on'?'D':'I';const cells=mem.map(n=>rp(sh(n)+'('+fl(n)+')',16));
    out(rp(id,7)+rp('Po'+id+'(S'+(up?'U':'D')+')',14)+rp(lp(pr,6),12)+cells.slice(0,3).join(''));for(let k=3;k<cells.length;k+=3)out(' '.repeat(45)+cells.slice(k,k+3).join(''))})}
function showPsec(){out('Secure Port  MaxSecureAddr  CurrentAddr  SecurityViolation  Security Action','                (Count)       (Count)          (Count)','---------------------------------------------------------------------------');
  PORTS.filter(n=>S.ifaces[n].ps.on).forEach(n=>{const i=S.ifaces[n],r=R.ports[n];const cur=new Set([...i.ps.macs.map(m=>m.mac),...r.learned.filter(e=>e.secure).map(e=>e.mac)]).size;
    out(lp(sh(n),11)+lp(i.ps.max,15)+lp(cur,13)+lp(r.viol,19)+lp(i.ps.viol[0].toUpperCase()+i.ps.viol.slice(1),17))});
  out('---------------------------------------------------------------------------','Total Addresses in System (excluding one mac per port)     : 0','Max Addresses limit in System (excluding one mac per port) : 4096')}
function showPsecIf(n){const i=S.ifaces[n],r=R.ports[n];const st=!i.ps.on?'Secure-down':r.errdis==='psecure-violation'?'Secure-shutdown':isUp(n)?'Secure-up':'Secure-down';
  const cur=new Set([...i.ps.macs.map(m=>m.mac),...r.learned.filter(e=>e.secure).map(e=>e.mac)]).size;
  out('Port Security              : '+(i.ps.on?'Enabled':'Disabled'),'Port Status                : '+st,'Violation Mode             : '+i.ps.viol[0].toUpperCase()+i.ps.viol.slice(1),'Aging Time                 : 0 mins','Aging Type                 : Absolute','SecureStatic Address Aging : Disabled','Maximum MAC Addresses      : '+i.ps.max,'Total MAC Addresses        : '+cur,'Configured MAC Addresses   : '+i.ps.macs.filter(m=>!m.sticky).length,'Sticky MAC Addresses       : '+i.ps.macs.filter(m=>m.sticky).length,'Last Source Address:Vlan   : '+(r.last||'0000.0000.0000:0'),'Security Violation Count   : '+r.viol)}
function showPsecAddr(){out('               Secure Mac Address Table','-----------------------------------------------------------------------------','Vlan    Mac Address       Type                          Ports   Remaining Age','                                                                   (mins)    ','----    -----------       ----                          -----   -------------');let c=0;
  PORTS.filter(n=>S.ifaces[n].ps.on).forEach(n=>{const i=S.ifaces[n];const seen=new Set();i.ps.macs.forEach(m=>{seen.add(m.mac);c++;out(lp(m.vlan,4)+'    '+m.mac+'    '+rp(m.sticky?'SecureSticky':'SecureConfigured',30)+rp(sh(n),9)+'    -')});
    R.ports[n].learned.filter(e=>e.secure&&!seen.has(e.mac)).forEach(e=>{c++;out(lp(e.vlan,4)+'    '+e.mac+'    '+rp('SecureDynamic',30)+rp(sh(n),9)+'    -')})});
  out('-----------------------------------------------------------------------------','Total Addresses in System (excluding one mac per port)     : '+Math.max(0,c-1),'Max Addresses limit in System (excluding one mac per port) : 4096')}
function showPower(only){const used=poeUsed();if(!only){out('Module   Available     Used     Remaining','          (Watts)     (Watts)    (Watts) ','------   ---------   --------   ---------',rp('1',10)+lp(POE_BUDGET.toFixed(1),8)+lp(used.toFixed(1),11)+lp((POE_BUDGET-used).toFixed(1),12))}
  out('Interface Admin  Oper       Power   Device              Class Max','                           (Watts)                            ','--------- ------ ---------- ------- ------------------- ----- ----');
  PORTS.filter(n=>kindOf(n)==='gi'&&(!only||n===only)).forEach(n=>{const i=S.ifaces[n],r=R.ports[n];const on=r.powered;out(rp(sh(n),10)+rp(i.poe==='never'?'off':i.poe,7)+rp(on?'on':'off',11)+lp(on?'6.3':'0.0',7)+' '+rp(on?'IP Phone 8841':'n/a',20)+rp(on?'2':'n/a',6)+(i.poeMax?(i.poeMax/1000).toFixed(1):'30.0'))});
  if(!only){out('--------- ------ ---------- ------- ------------------- ----- ----','Totals:          '+lp(PORTS.filter(n=>R.ports[n].powered).length,2)+' on            '+used.toFixed(1))}}
function showVersion(){const up=Date.now()-R.boot;
  out('Cisco IOS XE Software, Version '+VER,'Cisco IOS Software [Cupertino], Catalyst L3 Switch Software (CAT9K_LITE_IOSXE), Version '+VERS+', RELEASE SOFTWARE (fc3)','Technical Support: http://www.cisco.com/techsupport','Copyright (c) 1986-2023 by Cisco Systems, Inc.','Compiled Fri 20-Oct-23 10:44 by mcpre','','',' (Legal notices omitted in this simulator.)','','','ROM: IOS-XE ROMMON','BOOTLDR: System Bootstrap, Version 17.9.1r, RELEASE SOFTWARE (P)','',
    S.hostname+' uptime is '+uptime(up),'Uptime for this control processor is '+uptime(up+60000),'System returned to ROM by '+(R.reason||'PowerOn'),'System image file is "flash:packages.conf"','Last reload reason: '+(R.reason||'PowerOn'),'','','Technology Package License Information: ','','------------------------------------------------------------------------------','Technology-package                                     Technology-package','Current                        Type                       Next reboot  ','------------------------------------------------------------------------------','network-essentials  \tSmart License                 \t network-essentials  ','dna-essentials      \tSubscription Smart License    \t dna-essentials                ','AIR License Level: AIR DNA Essentials','Next reload AIR license Level: AIR DNA Essentials','','','Smart Licensing Using Policy: Status: ENABLED','','',
    'cisco '+MODEL+' (ARM64) processor with 600060K/3071K bytes of memory.','Processor board ID '+SERIAL,'1 Virtual Ethernet interface','48 Gigabit Ethernet interfaces','4 Ten Gigabit Ethernet interfaces','2048K bytes of non-volatile configuration memory.','2097152K bytes of physical memory.','819200K bytes of Crash Files at crashinfo:.','1638400K bytes of Flash at flash:.','',
    'Base Ethernet MAC Address          : '+BRIDGE.replace(/\./g,'').replace(/(..)(?!$)/g,'$1:'),'Motherboard Assembly Number        : 73-18700-04','Motherboard Serial Number          : JAE25410QXA','Model Revision Number              : B0','Motherboard Revision Number        : A0','Model Number                       : '+MODEL,'System Serial Number               : '+SERIAL,'CLEI Code                          : CMM1Z00ARB','','',
    'Switch Ports Model              SW Version        SW Image              Mode   ','------ ----- -----              ----------        ----------            ----   ','*    1 52    '+rp(MODEL,19)+rp(VER,18)+rp('CAT9K_LITE_IOSXE',22)+'INSTALL','','','Configuration register is 0x102','')}
function showIpRoute(){if(!S.routing){out('Default gateway is '+(S.dg||'not set'),'','Host               Gateway           Last Use    Total Uses  Interface','ICMP redirect cache is empty');return}
  out('Codes: L - local, C - connected, S - static, R - RIP, M - mobile, B - BGP','       D - EIGRP, EX - EIGRP external, O - OSPF, IA - OSPF inter area ','       N1 - OSPF NSSA external type 1, N2 - OSPF NSSA external type 2','       E1 - OSPF external type 1, E2 - OSPF external type 2, m - OMP','       n - NAT, Ni - NAT inside, No - NAT outside, Nd - NAT DIA','       i - IS-IS, su - IS-IS summary, L1 - IS-IS level-1, L2 - IS-IS level-2','       ia - IS-IS inter area, * - candidate default, U - per-user static route','       H - NHRP, G - NHRP registered, g - NHRP registration summary','       o - ODR, P - periodic downloaded static route, l - LISP','       a - application route','       + - replicated route, % - next hop override, p - overrides from PfR','       & - replicated local route overrides by connected','');
  const C=connected(),E=[];C.forEach(c=>{E.push({code:'C',net:c.net,l:c.l,txt:'is directly connected, '+c.n});E.push({code:'L',net:ip2n(c.a),l:32,txt:'is directly connected, '+c.n})});
  let def=null;S.routes.forEach(r=>{const l=maskLen(r.mask),net=netOf(r.net,l);const nhOk=isIp(r.nh)?C.some(c=>inNet(r.nh,c.net,c.l)):R.st[r.nh]&&R.st[r.nh].proto==='up';if(!nhOk)return;
    const e={code:l===0?'S*':'S',net,l,txt:isIp(r.nh)?'['+r.ad+'/0] via '+r.nh:'is directly connected, '+r.nh};if(l===0)def=r.nh;E.push(e)});
  out('Gateway of last resort is '+(def?def+' to network 0.0.0.0':'not set'),'');
  const cl=n=>{const a=Math.floor(n/16777216);return a<128?8:a<192?16:24};
  const groups={};E.forEach(e=>{const L=e.l===0?0:cl(e.net);const key=e.l===0?'0':n2ip(netOf(n2ip(e.net),L))+'/'+L;(groups[key]=groups[key]||{L,list:[]}).list.push(e)});
  Object.keys(groups).sort((a,b)=>ip2n(a.split('/')[0])-ip2n(b.split('/')[0])).forEach(k=>{const g=groups[k];g.list.sort((a,b)=>a.net-b.net||a.l-b.l);
    const sub=g.list.some(e=>e.l!==g.L);if(sub&&g.L){const ms=new Set(g.list.map(e=>e.l));out('      '+k+' is '+(ms.size>1?'variably subnetted, '+g.list.length+' subnets, '+ms.size+' masks':'subnetted, '+g.list.length+' subnets'))}
    g.list.forEach(e=>out(rp(e.code,sub&&g.L?9:6)+n2ip(e.net)+'/'+e.l+' '+e.txt))})}
function showArp(){out('Protocol  Address          Age (min)  Hardware Addr   Type   Interface');
  const rows=[];connected().forEach(c=>rows.push({ip:c.a,age:'-',mac:kindOf(c.n)==='vl'?SVIMAC:bmac(pnum(c.n)),ifn:c.n}));
  Object.keys(R.arp).forEach(ip=>{const a=R.arp[ip];rows.push({ip,age:String(Math.floor((Date.now()-a.t)/60000)),mac:a.mac,ifn:a.ifn})});
  rows.sort((a,b)=>ip2n(a.ip)-ip2n(b.ip)).forEach(r=>out('Internet  '+rp(r.ip,17)+lp(r.age,9)+'   '+r.mac+'  ARPA   '+r.ifn))}
function showAcl(name){const L=name?[name]:Object.keys(S.acls);L.forEach(a=>{const x=S.acls[a];if(!x)return;out((x.type==='standard'?'Standard':'Extended')+' IP access list '+a);x.entries.forEach(e=>{if(e.remark)return;out('    '+e.seq+' '+e.disp+(e.hits?' ('+e.hits+' matches)':''))})})}
function showSsh(){const v=S.sshVer?S.sshVer+'.0':'1.99';if(!S.rsa){out('SSH Disabled - version '+v,'%Please create RSA keys to enable SSH (and of atleast 768 bits for SSH v2).');return}
  out('SSH Enabled - version '+v,'Authentication methods:publickey,keyboard-interactive,password','Authentication Publickey Algorithms:rsa-sha2-256,rsa-sha2-512','Hostkey Algorithms:rsa-sha2-256,rsa-sha2-512','Encryption Algorithms:aes128-gcm,aes256-gcm,aes128-ctr,aes192-ctr,aes256-ctr','MAC Algorithms:hmac-sha2-256-etm@openssh.com,hmac-sha2-512-etm@openssh.com,hmac-sha2-256,hmac-sha2-512','KEX Algorithms:ecdh-sha2-nistp256,ecdh-sha2-nistp384,ecdh-sha2-nistp521,diffie-hellman-group14-sha256,diffie-hellman-group16-sha512','Authentication timeout: '+(S.sshTmo||120)+' secs; Authentication retries: '+(S.sshRetry!=null?S.sshRetry:3),'Minimum expected Diffie Hellman key size : 2048 bits','IOS Keys in SECSH format(ssh-rsa, base64 encoded): '+S.rsa.label,'ssh-rsa AAAAB3NzaC1yc2EAAAADAQABAAABAQ'+S.rsa.blob)}
function showSnoop(){out('Switch DHCP snooping is '+(S.snoop?'enabled':'disabled'),'Switch DHCP gleaning is disabled','DHCP snooping is configured on following VLANs:',S.snoopVlans.length?vfmt(S.snoopVlans):'none','DHCP snooping is operational on following VLANs:',S.snoop&&S.snoopVlans.length?vfmt(S.snoopVlans.filter(v=>V[v])):'none','DHCP snooping is configured on the following L3 Interfaces:','','Insertion of option 82 is '+(S.opt82?'enabled':'disabled'),'   circuit-id default format: vlan-mod-port','   remote-id: '+BRIDGE+' (MAC)','Option 82 on untrusted port is not allowed','Verification of hwaddr field is enabled','Verification of giaddr field is enabled','DHCP snooping trust/rate is configured on the following Interfaces:','','Interface                  Trusted    Allow option    Rate limit (pps)','-----------------------    -------    ------------    ----------------   ');
  PORTS.filter(n=>S.ifaces[n].trust).forEach(n=>out(rp(n,27)+rp('yes',11)+rp('yes',16)+'unlimited','  Custom circuit-ids:'))}
function showErrRec(){const causes=['arp-inspection','bpduguard','channel-misconfig','dhcp-rate-limit','dtp-flap','gbic-invalid','inline-power','l2ptguard','link-flap','link-monitor-fail','loopback','mac-limit','pagp-flap','port-mode-failure','psecure-violation','security-violation','sfp-config-mismatch','storm-control','udld','vmps'];
  out('ErrDisable Reason            Timer Status','-----------------            --------------');causes.forEach(c=>out(rp(c,29)+(S.errCauses.includes(c)?'Enabled':'Disabled')));
  out('','Timer interval: '+S.errInt+' seconds','','Interfaces that will be enabled at the next timeout:','','Interface       Errdisable reason       Time left(sec)','---------       -----------------       --------------');
  PORTS.filter(n=>R.ports[n].errdis&&S.errCauses.includes(R.ports[n].errdis)).forEach(n=>out(rp(sh(n),16)+rp(R.ports[n].errdis,24)+lp(Math.max(0,Math.round(S.errInt-(Date.now()-R.ports[n].errAt)/1000)),14)));out('')}
function showVtp(){out('VTP Version capable             : 1 to 3','VTP version running             : '+S.vtpVer,'VTP Domain Name                 : '+S.vtpDomain,'VTP Pruning Mode                : Disabled','VTP Traps Generation            : Disabled','Device ID                       : '+BRIDGE,'Configuration last modified by 0.0.0.0 at 0-0-00 00:00:00','Local updater ID is 0.0.0.0 (no valid interface found)','','Feature VLAN:','--------------','VTP Operating Mode                : '+S.vtpMode[0].toUpperCase()+S.vtpMode.slice(1),'Maximum VLANs supported locally   : 1005','Number of existing VLANs          : '+Object.keys(V).length,'Configuration Revision            : '+(S.vtpMode==='transparent'||S.vtpMode==='off'?0:R.vtpRev),'MD5 digest                        : 0x'+strHash(JSON.stringify(V)).toString(16).toUpperCase().padStart(8,'0')+' 0x6F 0x1A 0x3C 0x0B 0xE2 0x91 0x47','')}
function showLogging(){const n=R.logbuf.length;out('Syslog logging: enabled (0 messages dropped, 0 messages rate-limited, 0 flushes, 0 overruns, xml disabled, filtering disabled)','','No Active Message Discriminator.','','','No Inactive Message Discriminator.','','','    Console logging: '+(S.logCon?'level debugging, '+n+' messages logged, xml disabled,':'disabled'),'                     filtering disabled','    Monitor logging: level debugging, 0 messages logged, xml disabled,','                     filtering disabled','    Buffer logging:  level debugging, '+n+' messages logged, xml disabled,','                    filtering disabled','    Exception Logging: size (4096 bytes)','    Count and timestamp logging messages: disabled','    File logging: disabled','    Persistent logging: disabled','','No active filter modules.','','    Trap logging: level informational, '+n+' message lines logged','        Logging Source-Interface:       VRF Name:');
  S.logHosts.forEach(h=>out('        Logging to '+h+'  (udp port 514, audit disabled,','              link up),','              '+n+' message lines logged, ','              0 message lines rate-limited, ','              0 message lines dropped-by-MD, ','              xml disabled, sequence number disabled','              filtering disabled'));
  out('        TLS Profiles: ','','Log Buffer ('+(S.logBuf||102400)+' bytes):','');R.logbuf.forEach(l=>out(l))}
function showFlash(){const d=new Date(Date.now()+R.clockOff),ds=MON[d.getUTCMonth()]+' '+d.getUTCDate()+' '+d.getUTCFullYear()+' '+hms(d)+' +00:00';
  const F=[['packages.conf',8473],['cat9k_lite-rpbase.17.09.04a.SPA.pkg',72557568],['cat9k_lite-rpboot.17.09.04a.SPA.pkg',41976832],['cat9k_lite-srdriver.17.09.04a.SPA.pkg',6517760],['cat9k_lite-webui.17.09.04a.SPA.pkg',24396800],['cat9k_lite-cc_srdriver.17.09.04a.SPA.pkg',2675712],['cat9k_lite-espbase.17.09.04a.SPA.pkg',224310272],['cat9k_lite-guestshell.17.09.04a.SPA.pkg',1],['pnp-tech-time',35],['pnp-info',0],['nvram_config',2097152],['tracelogs',4096,true]];
  if(store.get(K_VLAN))F.push(['vlan.dat',3436]);
  out('Directory of flash:/','');F.forEach((f,k)=>out(lp(16200+k*17,7)+'  '+(f[2]?'drwx':'-rw-')+' '+lp(f[1],16)+'  '+ds+'  '+f[0]));out('','1638400000 bytes total (1243172864 bytes free)')}
let OUT=[];
function out(...a){for(const s of a)OUT.push(...String(s).split('\n'))}
async function flush(){let L=OUT;OUT=[];if(PIPE)L=applyPipe(L,PIPE);if(L.length)await T.page(L)}
function applyPipe(L,p){if(p.op==='count'){let re;try{re=new RegExp(p.re)}catch(e){re=/$^/}return['Number of lines which match regexp = '+L.filter(l=>re.test(l)).length]}
  let re;try{re=new RegExp(p.re)}catch(e){return L}
  if(p.op==='include')return L.filter(l=>re.test(l));if(p.op==='exclude')return L.filter(l=>!re.test(l));
  if(p.op==='begin'){const k=L.findIndex(l=>re.test(l));return k<0?[]:L.slice(k)}
  if(p.op==='section'){const o=[];let inS=false;for(const l of L){if(!/^\s/.test(l))inS=re.test(l);else if(!inS&&re.test(l)){o.push(l);continue}if(inS)o.push(l)}return o}return L}
const INC={inc:1};
const N=(k,h,c,f,o)=>Object.assign({k,h,c:c||[],f:f||null},o||{});
const A=(t,n,h,c,f,o)=>Object.assign({t,n,h,c:c||[],f:f||null},o||{});
const AT={
  num:{lab:a=>'<'+a.r[0]+'-'+a.r[1]+'>',ok:(s,a)=>/^-?\d+$/.test(s)&&+s>=a.r[0]&&+s<=a.r[1],v:s=>+s},
  word:{lab:()=>'WORD',ok:()=>true},line:{lab:()=>'LINE',ok:()=>true},
  ip:{lab:()=>'A.B.C.D',ok:isIp},
  mac:{lab:()=>'H.H.H',ok:s=>/^[0-9a-f]{1,4}\.[0-9a-f]{1,4}\.[0-9a-f]{1,4}$/i.test(s),v:normMac},
  vlist:{lab:()=>'WORD',ok:s=>parseVlist(s)!==null,v:parseVlist},
  gi:{lab:()=>'<1-1>',ok:s=>{const m=/^1\/0\/(\d+)$/.exec(s);return!!m&&+m[1]>=1&&+m[1]<=48},v:s=>'GigabitEthernet'+s.replace(/\/0*(\d+)$/,'/$1')},
  te:{lab:()=>'<1-1>',ok:s=>/^1\/1\/[1-4]$/.test(s),v:s=>'TenGigabitEthernet'+s},
  vl:{lab:()=>'<1-4094>',ok:s=>/^\d+$/.test(s)&&+s>=1&&+s<=4094,v:s=>'Vlan'+(+s)},
  po:{lab:()=>'<1-128>',ok:s=>/^\d+$/.test(s)&&+s>=1&&+s<=128,v:s=>'Port-channel'+(+s)},
  lo:{lab:()=>'<0-2147483647>',ok:s=>/^\d+$/.test(s),v:s=>'Loopback'+(+s)},
  time:{lab:()=>'hh:mm:ss',ok:s=>{const m=/^(\d{1,2}):(\d{1,2}):(\d{1,2})$/.exec(s);return!!m&&+m[1]<24&&+m[2]<60&&+m[3]<60}},
  month:{lab:()=>'MONTH',ok:s=>s.length>=3&&MON.some(m=>m.toLowerCase().startsWith(s.toLowerCase())),v:s=>MON.findIndex(m=>m.toLowerCase().startsWith(s.toLowerCase()))},
};
const IFT=[['GigabitEthernet','GigabitEthernet IEEE 802.3z','gi','GigabitEthernet interface number'],['TenGigabitEthernet','Ten Gigabit Ethernet','te','TenGigabitEthernet interface number'],['Vlan','Catalyst Vlans','vl','Vlan interface number'],['Port-channel','Ethernet Channel of interfaces','po','Port-channel interface number'],['Loopback','Loopback interface','lo','Loopback interface number']];
function IFREF(name,cont,fn,only){return IFT.filter(t=>!only||only.includes(t[2])).map(([k,h,t,ah])=>N(k,h,[A(t,name,ah,cont,fn)],null,{ift:t}))}
const need=fn=>c=>{if(!S.ifaces[c.a.if])return{invAt:'if'};return fn(c)};
function tokenize(text){const T=[];const re=/\S+/g;let m;while((m=re.exec(text)))T.push({s:m[0],pos:m.index});return T}
function walk(tree,toks,text){const ctx={a:{},kw:[],no:false,path:[],text};let node=tree;
  for(let i=0;i<toks.length;i++){const tk=toks[i],tl=tk.s.toLowerCase();
    const kws=node.c.filter(c=>c.k!==undefined&&c.k.toLowerCase().startsWith(tl));let ch=kws.find(c=>c.k.toLowerCase()===tl)||null;
    if(!ch&&kws.length===1)ch=kws[0];
    if(!ch&&kws.length>1){const vis=kws.filter(c=>!c.hide);if(vis.length===1)ch=vis[0];else return{err:'amb',idx:i,ctx}}
    if(!ch){const args=node.c.filter(c=>c.t&&AT[c.t].ok(tk.s,c));if(args.length)ch=args[0];
      else{const m=/^([a-z][a-z-]*?)(\d[\d\/]*)$/i.exec(tk.s);if(m){const ik=node.c.filter(c=>c.ift&&c.k.toLowerCase().startsWith(m[1].toLowerCase()));if(ik.length===1){toks.splice(i,1,{s:m[1],pos:tk.pos},{s:m[2],pos:tk.pos+m[1].length});i--;continue}}
        return{err:'inv',idx:i,ctx}}}
    ctx.path.push({node:ch,ti:i});
    if(ch.t==='line'){ctx.a[ch.n]=text.slice(tk.pos).replace(/\s+$/,'');return{node:ch,ctx,toks}}
    if(ch.t)ctx.a[ch.n]=AT[ch.t].v?AT[ch.t].v(tk.s,ch):tk.s;
    else{ctx.kw.push(ch.k.toLowerCase());if(ch.n)ctx.a[ch.n]=ch.v!==undefined?ch.v:ch.k;if(ch.k==='no'&&i===0)ctx.no=true}
    node=ch}
  return{node,ctx,toks}}
const CFG=['cfg','if','ifr','vlan','line','acls','acle'];
const isCfg=()=>CFG.includes(MODE);
function prompt(){const h=S.hostname;return h+({user:'>',priv:'#',cfg:'(config)#',if:'(config-if)#',ifr:'(config-if-range)#',vlan:'(config-vlan)#',line:'(config-line)#',acls:'(config-std-nacl)#',acle:'(config-ext-nacl)#'}[MODE]||'>')}
function endCfg(){MODE='priv';CUR={};setTimeout(()=>log('SYS',5,'CONFIG_I','Configured from console by console'),900)}
const EXIT=N('exit','Exit from configure mode',[],()=>{if(MODE==='cfg')endCfg();else{MODE='cfg';CUR={}}});
const END=N('end','Exit from configure mode',[],()=>endCfg());
function treeFor(m){if(m==='if'||m==='ifr'){const k=kindOf(CUR.ifs[0]);return k==='vl'?TREES.ifSvi:k==='lo'?TREES.ifLo:k==='po'?TREES.ifPo:TREES.ifPhys}return TREES[m]}
function withNo(kids,noKids){return N('',null,[...kids,N('no','Negate a command or set its defaults',noKids||kids.filter(x=>!x.nono))])}
function EI(fn){for(const n of CUR.ifs)fn(S.ifaces[n],n);markDirty();sync()}
function showKids(priv){const P=(f)=>c=>{f(c)};
  const macF=N('mac','MAC configuration',[N('address-table','MAC forwarding table',[
    N('dynamic','dynamic entry type',[],()=>showMac(x=>x.type==='DYNAMIC')),N('static','static entry type',[],()=>showMac(x=>x.type==='STATIC')),
    N('interface','interface keyword',IFREF('if',[],need(c=>showMac(x=>x.ifn===c.a.if||x.port===sh(c.a.if))),['gi','te','po'])),
    N('vlan','VLAN keyword',[A('num','vid','Vlan interface number',[],c=>showMac(x=>x.vlan===c.a.vid),{r:[1,4094]})]),
    N('address','address keyword',[A('mac','mac','48 bit mac address',[],c=>showMac(x=>x.mac===c.a.mac))]),
    N('count','Count entries',[],()=>{const vs=[...new Set(PORTS.flatMap(n=>R.ports[n].learned.map(e=>e.vlan)))].sort((a,b)=>a-b);vs.forEach(v=>{const d=PORTS.reduce((s,n)=>s+R.ports[n].learned.filter(e=>e.vlan===v&&e.type==='DYNAMIC').length,0),st=PORTS.reduce((s,n)=>s+R.ports[n].learned.filter(e=>e.vlan===v&&e.type==='STATIC').length,0);out('','Mac Entries for Vlan '+v+':','---------------------------','Dynamic Address Count  : '+d,'Static  Address Count  : '+st,'Total Mac Addresses    : '+(d+st))});out('','Total Mac Address Space Available: 32766')}),
    N('aging-time','aging-time keyword',[],()=>{out('Global Aging Time:  '+S.aging,'Vlan    Aging Time','----    ----------')})],()=>showMac())]);
  const K=[
    N('access-lists','List access lists',[A('word','acl','ACL name or number',[],c=>{if(!S.acls[c.a.acl])return;showAcl(c.a.acl)})],()=>showAcl()),
    N('arp','ARP table',[],showArp),
    N('boot','show boot attributes',[],()=>out('---------------------------','Switch 1','---------------------------','Current Boot Variables:','BOOT variable = flash:packages.conf;','','Boot Variables on next reload:','BOOT variable = flash:packages.conf;','Manual Boot = no','Enable Break = yes','Boot Mode = DEVICE','iPXE Timeout = 0')),
    N('cdp','CDP information',[N('neighbors','CDP neighbor entries',[N('detail','Show detailed information',[],()=>showCdp(true))],()=>showCdp(false))],()=>{if(!S.cdp){out('% CDP is not enabled');return}out('Global CDP information:','\tSending CDP packets every 60 seconds','\tSending a holdtime value of 180 seconds','\tSending CDPv2 advertisements is  enabled')}),
    N('clock','Display the system clock',[N('detail','Display detailed information',[],()=>out(clockStr(),R.clockSet?'Time source is user configuration':'No time source'))],()=>out(clockStr())),
    N('environment','Environmental monitoring Status',[N('all','Show all environment status',[],showEnv)],showEnv),
    N('errdisable','Error disable',[N('recovery','Error disable recovery',[],showErrRec)]),
    N('etherchannel','EtherChannel information',[N('summary','One-line summary per channel-group',[],showEtherSummary)]),
    N('flash:','display information about flash: file system',[],showFlash),
    N('history','Display the session command history',[],()=>{(isCfg()?R.hist.cfg:R.hist.exec).slice(-20).forEach(h=>out('  '+h))}),
    N('interfaces','Interface status and configuration',[
      ...IFREF('if',[N('switchport','Show interface switchport information',[],need(c=>showSwitchport(c.a.if))),N('status','Show interface line status',[],need(c=>showIntStatus(n=>n===c.a.if))),N('description','Show interface description',[],need(c=>{out('Interface                      Status         Protocol Description');const s=ifState(c.a.if);out(rp(sh(c.a.if),31)+rp(s.link==='admin'?'admin down':s.link,15)+rp(s.proto,9)+S.ifaces[c.a.if].desc)})),N('trunk','Show interface trunk information',[],need(()=>showTrunk()))],need(c=>showIntDetail(c.a.if))),
      N('counters','Show interface counters',[],showCounters),N('description','Show interface description',[],showIntDesc),
      N('status','Show interface line status',[N('err-disabled','Show interfaces in error-disabled state',[],showErrStatus)],()=>showIntStatus()),
      N('switchport','Show interface switchport information',[],()=>PORTS.forEach(n=>{showSwitchport(n);out('')})),N('trunk','Show interface trunk information',[],showTrunk)],
      ()=>Object.keys(S.ifaces).sort(BRIEF_ORDER).forEach(n=>showIntDetail(n))),
    N('inventory','Show the physical inventory',[],()=>out('NAME: "c92xxL Stack", DESCR: "c92xxL Stack"','PID: '+rp(MODEL,18)+', VID: V01  , SN: '+SERIAL,'','NAME: "Switch 1", DESCR: "'+MODEL+'"','PID: '+rp(MODEL,18)+', VID: V01  , SN: '+SERIAL,'',...PORTS.filter(n=>kindOf(n)==='te'&&R.ports[n].dev).flatMap(n=>['NAME: "'+n+'", DESCR: "10GE SR"','PID: SFP-10G-SR        , VID: V03  , SN: AVD2'+String(1000+pnum(n)),'']))),
    N('ip','IP information',[
      N('access-lists','List IP access lists',[A('word','acl','Access list name or number',[],c=>showAcl(c.a.acl))],()=>showAcl()),
      N('arp','IP ARP table',[],showArp),
      N('dhcp','Show items in the DHCP database',[N('snooping','DHCP snooping',[N('binding','DHCP snooping binding table',[],()=>out('MacAddress          IpAddress        Lease(sec)  Type           VLAN  Interface','------------------  ---------------  ----------  -------------  ----  --------------------','Total number of bindings: 0',''))],showSnoop)]),
      N('interface','IP interface status and configuration',[N('brief','Brief summary of IP status and configuration',[],showIpBrief),...IFREF('if',[],need(c=>{const n=c.a.if,i=S.ifaces[n],s=ifState(n);out(n+' is '+(s.link==='admin'?'administratively down':s.link)+', line protocol is '+s.proto);if(!i.ip){out('  Internet protocol processing disabled');return}out('  Internet address is '+i.ip.a+'/'+i.ip.l,'  Broadcast address is 255.255.255.255','  Address determined by setup command','  MTU is 1500 bytes','  Helper address is '+((i.helper&&i.helper.length)?i.helper.join(' '):'not set'),'  Directed broadcast forwarding is disabled','  Outgoing Common access list is not set ','  Outgoing access list is '+(i.aclOut||'not set'),'  Inbound Common access list is not set ','  Inbound  access list is '+(i.aclIn||'not set'),'  Proxy ARP is enabled','  Local Proxy ARP is disabled','  Security level is default','  Split horizon is enabled','  ICMP redirects are always sent','  ICMP unreachables are always sent','  ICMP mask replies are never sent','  IP fast switching is enabled')}))],()=>Object.keys(S.ifaces).sort(BRIEF_ORDER).forEach(n=>{const s=ifState(n);out(n+' is '+(s.link==='admin'?'administratively down':s.link)+', line protocol is '+s.proto,S.ifaces[n].ip?'  Internet address is '+S.ifaces[n].ip.a+'/'+S.ifaces[n].ip.l:'  Internet protocol processing disabled')})),
      N('route','IP routing table',[],showIpRoute),
      N('ssh','Information on SSH',[],showSsh)]),
    N('license','Show license information',[N('summary','Show license summary',[],()=>out('Account Information:','  Smart Account: <none>','  Virtual Account: <none>','','License Usage:','  License                 Entitlement Tag               Count Status','  -----------------------------------------------------------------------------','  network-essentials      (C9200L-48 Network Essen...)      1 IN USE','  dna-essentials          (C9200L-48 DNA Essentials)        1 IN USE',''))]),
    N('lldp','LLDP information',[N('neighbors','LLDP neighbor entries',[],showLldp)],()=>{if(!S.lldp){out('% LLDP is not enabled');return}out('','Global LLDP Information:','    Status: ACTIVE','    LLDP advertisements are sent every 30 seconds','    LLDP hold time advertised is 120 seconds','    LLDP interface reinitialisation delay is 2 seconds')}),
    N('logging','Show the contents of logging buffers',[],showLogging),
    macF,
    N('ntp','Network time protocol',[N('associations','NTP associations',[],()=>{if(!S.ntp.length){out('%NTP is not enabled.');return}out('','  address         ref clock       st   when   poll reach  delay  offset   disp');S.ntp.forEach(x=>out(' ~'+rp(x.ip,16)+rp('.INIT.',16)+'16      -     64     0  0.000   0.000 15937.'));out(' * sys.peer, # selected, + candidate, - outlyer, x falseticker, ~ configured')}),N('status','NTP status',[],()=>{if(!S.ntp.length){out('%NTP is not enabled.');return}out('Clock is unsynchronized, stratum 16, no reference clock','nominal freq is 286.1023 Hz, actual freq is 286.1023 Hz, precision is 2**21','ntp uptime is '+Math.floor((Date.now()-R.boot)/10)+' (1/100 of seconds), resolution is 3496','reference time is 00000000.00000000 (00:00:00.000 UTC Mon Jan 1 1900)','clock offset is 0.0000 msec, root delay is 0.00 msec','root dispersion is 0.00 msec, peer dispersion is 0.00 msec','loopfilter state is \'FSET\' (Drift set from file), drift is 0.000000000 s/s','system poll interval is 64, never updated.')})]),
    N('port-security','Show secure port information',[N('address','Show secure address',[],showPsecAddr),N('interface','Show secure interface',IFREF('if',[],need(c=>showPsecIf(c.a.if)),['gi','te']))],showPsec),
    N('power','Switch Power',[N('inline','Inline power status',IFREF('if',[],need(c=>showPower(c.a.if)),['gi']),()=>showPower())]),
    N('privilege','Show current privilege level',[],()=>out('Current privilege level is '+(MODE==='user'?1:15))),
    N('processes','Active process statistics',[N('cpu','Show CPU usage information',[],()=>{const a=2+Math.floor(Math.random()*3);out('CPU utilization for five seconds: '+a+'%/0%; one minute: 3%; five minutes: 3%',' PID Runtime(ms)     Invoked      uSecs   5Sec   1Min   5Min TTY Process ','   1           4          23        173  0.00%  0.00%  0.00%   0 Chunk Manager    ','   2        3087       60851         50  0.07%  0.06%  0.06%   0 Load Meter       ','  82        8113      190281         42  0.15%  0.17%  0.17%   0 IOSXE-RP Punt Se ',' 129        1931       48911         39  0.00%  0.03%  0.04%   0 Spanning Tree    ',' 203         712       15120         47  0.00%  0.00%  0.00%   0 CDP Protocol     ')})]),
    N('spanning-tree','Spanning tree topology',[
      N('summary','Summary of port states',[],showStpSummary),
      N('vlan','VLAN Switch Spanning Trees',[A('num','vid','Spanning tree VLAN id(s)',[N('interface','Spanning Tree interface status and configuration',IFREF('if',[],c=>{if(!showStpVlan(c.a.vid,c.a.if))out('No spanning tree instance exists.')},['gi','te','po']))],c=>{if(!showStpVlan(c.a.vid)){out('No spanning tree instance exists.');out('')}},{r:[1,4094]})]),
      N('interface','Spanning Tree interface status and configuration',IFREF('if',[],need(c=>{const n=c.a.if;if(!isUp(n)){out('no spanning tree info available for '+n);return}out('Vlan                Role Sts Cost      Prio.Nbr Type','------------------- ---- --- --------- -------- --------------------------------');portVlans(n).forEach(v=>out(rp('VLAN'+String(v).padStart(4,'0'),20)+rp(stpRoot(v).port===n?'Root':'Desg',5)+rp(R.ports[n].stp,4)+rp(cost(n),10)+rp('128.'+pnum(n),9)+'P2p'+(pfOper(n)?' Edge':'')))}),['gi','te']))],showStp),
    N('switch','show switch information',[],()=>out('Switch/Stack Mac Address : '+BRIDGE+' - Local Mac Address','Mac persistency wait time: Indefinite','                                             H/W   Current','Switch#   Role    Mac Address     Priority Version  State ','-------------------------------------------------------------','*1       Active   '+BRIDGE+'     1      V01     Ready               ','')),
    N('terminal','Display terminal configuration parameters',[],()=>out('Line 0, Location: "", Type: ""','Length: '+R.termLen+' lines, Width: 80 columns','Baud rate (TX/RX) is 9600/9600, no parity, 1 stopbits, 8 databits','Status: PSI Enabled, Ready, Active, No Exit Banner','Capabilities: none','Modem state: Ready','Time since activation: 00:'+z2(Math.floor((Date.now()-R.boot)/60000)%60)+':00','Editing is enabled.','History is enabled, history size is 20.','DNS resolution in show commands is enabled','Full user help is disabled','Allowed input transports are none.','Allowed output transports are telnet ssh.','Preferred transport is none.')),
    N('users','Display information about terminal lines',[],()=>out('    Line       User       Host(s)              Idle       Location','*  0 con 0     '+rp(SES.user||'',11)+'idle                 00:00:00   ','','  Interface    User               Mode         Idle     Peer Address','')),
    N('version','System hardware and software status',[],showVersion),
    N('vlan','VTP VLAN status',[N('brief','VTP all VLAN status in brief',[],()=>vlanRows(vlanIds())),
      N('id','VTP VLAN status by VLAN id',[A('vlist','vid','VLAN id range',[],c=>{const L=c.a.vid.filter(v=>V[v]);if(!L.length){out('VLAN id '+vfmt(c.a.vid)+' not found in current VLAN database');return}vlanRows(L);vlanTypes(L)})]),
      N('name','VTP VLAN status by VLAN name',[A('word','nm','A VTP VLAN name',[],c=>{const L=vlanIds().filter(v=>V[v].name===c.a.nm);if(!L.length){out('VLAN '+c.a.nm+' not found in current VLAN database');return}vlanRows(L);vlanTypes(L)})]),
      N('summary','VLAN summary information',[],()=>{const n=Object.keys(V).length;out('Number of existing VLANs              : '+n,'Number of existing VTP VLANs          : '+Object.keys(V).filter(v=>+v<1006).length,'Number of existing extended VLANS     : '+Object.keys(V).filter(v=>+v>1005).length,'')})],()=>{vlanRows(vlanIds());vlanTypes(vlanIds())}),
    N('vtp','VTP information',[N('status','VTP domain status',[],showVtp)]),
  ];
  if(priv){K.push(N('running-config','Current operating configuration',[N('interface','Show interface configuration',IFREF('if',[],need(c=>{const L=ifCfg(c.a.if);const txt=L.join('\n');out('Building configuration...','','Current configuration : '+(txt.length+2)+' bytes','!',...L,'end','')}))),N('all','Configuration with defaults',[],showRun)],showRun),
    N('startup-config','Contents of startup configuration',[],()=>{const st=store.get(K_START);if(!st){out('startup-config is not present');return}out('Using '+st.text.length+' out of 2097152 bytes',...st.text.split('\n'))}));}
  return K}
function showRun(){const L=genRun(),t=L.join('\n');out('Building configuration...','','Current configuration : '+t.length+' bytes',...L)}
function showEnv(){out('Switch   FAN     Speed   State   Airflow direction','---------------------------------------------------','  1       1     5760     OK     Front to Back','  1       2     5760     OK     Front to Back','FAN PS-1 is OK','Switch 1: SYSTEM TEMPERATURE is OK','Inlet Temperature Value: 31 Degree Celsius','Temperature State: GREEN','Yellow Threshold : 46 Degree Celsius','Red Threshold    : 56 Degree Celsius','','Hotspot Temperature Value: 47 Degree Celsius','Temperature State: GREEN','','SW  PID                 Serial#     Status           Sys Pwr  PoE Pwr  Watts','--  ------------------  ----------  ---------------  -------  -------  -----',' 1  Built-in                                         Good     Good     600 ')}
function showCounters(){out('','Port            InOctets    InUcastPkts    InMcastPkts    InBcastPkts ');PORTS.forEach(n=>{const r=R.ports[n];out(rp(sh(n),13)+lp(r.bin,11)+lp(r.cin-r.bcast,15)+lp(Math.floor(r.bcast/2),15)+lp(Math.ceil(r.bcast/2),15)+' ')});
  out('','Port           OutOctets   OutUcastPkts   OutMcastPkts   OutBcastPkts ');PORTS.forEach(n=>{const r=R.ports[n];out(rp(sh(n),13)+lp(r.bout,11)+lp(Math.floor(r.cout*0.2),15)+lp(Math.floor(r.cout*0.7),15)+lp(r.cout-Math.floor(r.cout*0.2)-Math.floor(r.cout*0.7),15)+' ')})}
const PIPE_TREE=N('',null,['begin','count','exclude','include','section'].map(op=>N(op,{begin:'Begin with the line that matches',count:'Count number of lines which match regexp',exclude:'Exclude lines that match',include:'Include lines that match',section:'Filter a section of output'}[op],[A('line','re','Regular Expression',[],c=>c)],null,{n:'op'})));
async function askPw(){let ok=false;for(let k=0;k<3;k++){const p=await T.readLine('Password: ',{hidden:true});if(S.secret?checkSecret(S.secret,p):p===S.enpw.p){ok=true;break}}if(!ok)out('% Bad secrets');return ok}
async function doEnable(){if(S.secret||S.enpw){if(!(await askPw()))return}MODE='priv'}
async function confirm(q){await flush();const k=await T.waitKey(q);T.line(T.lastAsk);return k==='\r'||k==='y'||k==='Y'}
async function yesno(q){for(;;){if(SES.reboot)return false;await flush();const a=(await T.readLine(q)).trim().toLowerCase();if('yes'.startsWith(a)&&a)return true;if('no'.startsWith(a)&&a)return false;out("% Please answer 'yes' or 'no'.")}}
function saveStartup(){const text=genRun().join('\n');const st={S:JSON.parse(JSON.stringify(S)),text,vlans:(S.vtpMode==='transparent'||S.vtpMode==='off')?JSON.parse(JSON.stringify(V)):null};store.set(K_START,st);R.dirty=false}
async function wrMem(){out('Building configuration...');await flush();await sleep(700);saveStartup();out('[OK]')}
async function copyRS(){await flush();const a=await T.readLine('Destination filename [startup-config]? ');if(a.trim()&&a.trim()!=='startup-config'){out('%Error opening flash:'+a.trim()+' (Permission denied)');return}out('Building configuration...');await flush();await sleep(700);saveStartup();out('[OK]')}
async function copySR(){await flush();const a=await T.readLine('Destination filename [running-config]? ');const st=store.get(K_START);if(!st){out('%Error opening nvram:/startup-config (No such file or directory)');return}
  const old=S;S=restoreState(st.S);Object.keys(old.ifaces).forEach(n=>{if(!S.ifaces[n])S.ifaces[n]=old.ifaces[n]});out(st.text.length+' bytes copied in 0.'+(100+Math.floor(Math.random()*800))+' secs ('+Math.floor(st.text.length*4)+' bytes/sec)');PORTS.forEach(n=>relink(n));sync()}
async function eraseFn(){if(!(await confirm('Erasing the nvram filesystem will remove all configuration files! Continue? [confirm]')))return;store.del(K_START);out('[OK]','Erase of nvram: complete');setTimeout(()=>log('SYS',7,'NV_BLOCK_INIT','Initialized the geometry of nvram'),300)}
async function delFn(c){const f=c.a.file.replace(/^flash:\/?/,'');await flush();const a=await T.readLine('Delete filename ['+f+']? ');const fn=a.trim()||f;
  if(!(await confirm('Delete flash:/'+fn+'? [confirm]')))return;
  if(fn==='vlan.dat'&&store.get(K_VLAN)){store.del(K_VLAN);R.vlanDat=false;return}out('%Error deleting flash:/'+fn+' (No such file or directory)')}
async function reloadFn(){if(R.dirty){const s=await yesno('System configuration has been modified. Save? [yes/no]: ');if(s){out('Building configuration...');await flush();await sleep(600);saveStartup();out('[OK]')}}
  out('Reload command is being issued on Active unit, this will reload the whole stack');if(!(await confirm('Proceed with reload? [confirm]')))return;
  log('SYS',5,'RELOAD','Reload requested by console. Reload Reason: Reload Command.');await flush();await sleep(800);R.reason='Reload Command';SES.reboot=true}
function clockSet(c){const t=c.a.t.split(':').map(Number);const d=c.a.d1!=null?c.a.d1:c.a.d2;const tz=S.tz?S.tz.h*3600e3+Math.sign(S.tz.h||1)*S.tz.m*60e3:0;
  const before=clockStr();const target=Date.UTC(c.a.y,c.a.mo,d,t[0],t[1],t[2]);R.clockOff=target-Date.now()-tz;R.clockSet=true;
  log('SYS',6,'CLOCKUPDATE','System clock has been updated from '+before.replace('*','')+' to '+clockStr()+', configured from console by console.')}
function hostsList(){const H=[];PORTS.forEach(n=>{if(!isFwd(n))return;const ip=hostIp(n);if(ip)H.push({ip,n,mac:R.ports[n].dev.macs[0]})});return H}
async function ping(c){const tgt=c.a.host,cnt=c.a.rep||5;
  if(!isIp(tgt)){out('Translating "'+tgt+'"'+(S.lookup?'...domain server (255.255.255.255)':''));await flush();if(S.lookup){T.state='busy';await sleep(2500)}out('% Unrecognized host or address, or protocol not running.','');return}
  out('Type escape sequence to abort.','Sending '+cnt+', 100-byte ICMP Echos to '+tgt+', timeout is 2 seconds:');await flush();T.state='busy';
  const C=connected();const own=C.find(x=>x.a===tgt);let host=null,net=C.find(x=>inNet(tgt,x.net,x.l));
  if(net&&!own)host=hostsList().find(h=>h.ip===tgt);
  let ok=0,res='';for(let k=0;k<cnt;k++){let ch;if(own)ch='!';else if(host){if(!R.arp[tgt]&&k===0){ch='.';R.arp[tgt]={mac:host.mac,ifn:S.ifaces[host.n].l3?host.n:'Vlan'+macVlan(host.n,host.mac),t:Date.now()}}else ch='!'}else ch='.';
    await sleep(ch==='!'?120:1500);T.partial(ch);if(ch==='!')ok++}
  T.endPartial();out('Success rate is '+Math.floor(ok*100/cnt)+' percent ('+ok+'/'+cnt+')'+(ok?', round-trip min/avg/max = 1/1/'+(1+Math.floor(Math.random()*3))+' ms':''))}
async function telnet(c){const h=c.a.host;if(!isIp(h)&&!S.ifaces[h]){out('Translating "'+h+'"'+(S.lookup?'...domain server (255.255.255.255)':''));await flush();if(S.lookup){T.state='busy';await sleep(2500)}out('% Unknown command or computer name, or unable to find computer address');return}
  out('Trying '+h+' ... ');await flush();T.state='busy';await sleep(3000);const C=connected();out(C.some(x=>x.a===h)?'% Connection refused by remote host':'% Connection timed out; remote host not responding')}
function execKids(priv){const K=[
  N('enable','Turn on privileged commands',[],doEnable),
  N('exit','Exit from the EXEC',[],()=>{SES.out=true}),
  N('logout','Exit from the EXEC',[],()=>{SES.out=true}),
  N('ping','Send echo messages',[A('word','host','Ping destination address or hostname',[N('repeat','specify repeat count',[A('num','rep','Repeat count',[],ping,{r:[1,2147483647]})])],ping)]),
  N('show','Show running system information',showKids(priv)),
  N('ssh','Open a secure shell client connection',[N('-l','Log in using this user name',[A('word','u','User name',[A('word','host','IP address or hostname of a remote system',[],telnet)])])]),
  N('telnet','Open a telnet connection',[A('word','host','IP address or hostname of a remote system',[],telnet)]),
  N('terminal','Set terminal line parameters',[N('length','Set number of lines on a screen',[A('num','len','Number of lines on screen (0 for no pausing)',[],c=>{R.termLen=c.a.len},{r:[0,512]})]),N('monitor','Copy debug output to the current terminal line',[],()=>{}),N('width','Set width of the display terminal',[A('num','w','Number of characters on a screen line',[],()=>{},{r:[0,512]})]),N('no','Negate a command or set its defaults',[N('length','Set number of lines on a screen',[],()=>{R.termLen=24}),N('monitor','Copy debug output to the current terminal line',[],()=>{})])]),
  N('traceroute','Trace route to destination',[A('word','host','Trace route to destination address or hostname',[],async c=>{const h=c.a.host;if(!isIp(h)){out('% Unrecognized host or address, or protocol not running.');return}out('Type escape sequence to abort.','Tracing the route to '+h,'VRF info: (vrf in name/id, vrf out name/id)');await flush();T.state='busy';const C=connected();const ok=C.some(x=>x.a===h)||hostsList().some(x=>x.ip===h);
    if(ok){await sleep(600);out('  1 '+h+' 1 msec *  1 msec');return}for(let k=1;k<=4;k++){await flush();await sleep(1200);out(lp(k,3)+'  *  *  * ')}})]),
];
  if(priv){K.push(
    N('clear','Reset functions',[N('arp-cache','Clear the entire ARP cache',[],()=>{R.arp={}}),
      N('counters','Clear counters on one or all interfaces',IFREF('if',[],need(async c=>{if(!(await confirm('Clear "show interface" counters on this interface [confirm]')))return;const r=R.ports[c.a.if];if(r)Object.assign(r,{cin:0,cout:0,bin:0,bout:0,bcast:0});log('CLEAR',5,'COUNTERS','Clear counter on interface '+c.a.if+' by console')}),['gi','te']),async()=>{if(!(await confirm('Clear "show interface" counters on all interfaces [confirm]')))return;PORTS.forEach(n=>Object.assign(R.ports[n],{cin:0,cout:0,bin:0,bout:0,bcast:0}));log('CLEAR',5,'COUNTERS','Clear counter on all interfaces by console')}),
      N('errdisable','Clear errdisable state of the interface',[N('interface','Clear errdisable state of the interface',IFREF('if',[],need(c=>{const r=R.ports[c.a.if];if(r&&r.errdis){r.errdis=null;relink(c.a.if)}}),['gi','te']))]),
      N('logging','Clear logging buffer',[],async()=>{if(await confirm('Clear logging buffer [confirm]'))R.logbuf=[]}),
      N('mac','MAC forwarding table',[N('address-table','MAC forwarding table',[N('dynamic','dynamic entry type',[N('interface','interface keyword',IFREF('if',[],need(c=>{R.ports[c.a.if].learned=R.ports[c.a.if].learned.filter(e=>e.type!=='DYNAMIC');setTimeout(()=>{if(isFwd(c.a.if))learn(c.a.if)},2000)}),['gi','te'])),N('vlan','vlan keyword',[A('num','vid','Vlan interface number',[],c=>PORTS.forEach(n=>{R.ports[n].learned=R.ports[n].learned.filter(e=>e.type!=='DYNAMIC'||e.vlan!==c.a.vid)}),{r:[1,4094]})])],()=>{PORTS.forEach(n=>{R.ports[n].learned=R.ports[n].learned.filter(e=>e.type!=='DYNAMIC')});setTimeout(()=>PORTS.forEach(n=>{if(isFwd(n))learn(n)}),2500)})])]),
      N('port-security','Clear secure addresses',[N('all','Clear all secure addresses',[],()=>PORTS.forEach(n=>{S.ifaces[n].ps.macs=[];relearn(n)})),N('sticky','Clear sticky secure addresses',[],()=>PORTS.forEach(n=>{S.ifaces[n].ps.macs=S.ifaces[n].ps.macs.filter(m=>!m.sticky);relearn(n)})),N('dynamic','Clear dynamic secure addresses',[],()=>PORTS.forEach(n=>relearn(n)))])]),
    N('clock','Manage the system clock',[N('set','Set the time and date',[A('time','t','Current Time',[A('num','d1','Day of the month',[A('month','mo','Month of the year',[A('num','y','Year',[],clockSet,{r:[1993,2035]})])],null,{r:[1,31]}),A('month','mo','Month of the year',[A('num','d2','Day of the month',[A('num','y','Year',[],clockSet,{r:[1993,2035]})],null,{r:[1,31]})])])])]),
    N('configure','Enter configuration mode',[N('terminal','Configure from the terminal',[],cfgT),N('memory','Configure from NV memory',[],copySR)],async()=>{await flush();const a=(await T.readLine('Configuring from terminal, memory, or network [terminal]? ')).trim();if(!a||'terminal'.startsWith(a))return cfgT();if('memory'.startsWith(a))return copySR();out('?Must be "terminal", "memory" or "network"')}),
    N('copy','Copy from one file to another',[N('running-config','Copy from current system configuration',[N('startup-config','Copy to startup configuration',[],copyRS)]),N('system:running-config','Copy from current system configuration',[N('nvram:startup-config','Copy to startup configuration',[],copyRS)],null,{hide:true}),N('startup-config','Copy from startup configuration',[N('running-config','Update (merge with) current system configuration',[],copySR)])]),
    N('delete','Delete a file',[A('word','file','Filename',[],delFn)]),
    N('dir','List files on a filesystem',[N('flash:','Directory or file name',[],showFlash)],showFlash),
    N('disable','Turn off privileged commands',[],()=>{MODE='user'}),
    N('erase','Erase a filesystem',[N('startup-config','Erase contents of configuration memory',[],eraseFn),N('nvram:','nvram: filesystem',[],eraseFn)]),
    N('reload','Halt and perform a cold restart',[],reloadFn),
    N('write','Write running configuration to memory, network, or terminal',[N('erase','Erase NV memory',[],eraseFn),N('memory','Write to NV memory',[],wrMem),N('terminal','Write to terminal',[],showRun)],wrMem));}
  else K.push();
  return K}
function cfgT(){out('Enter configuration commands, one per line.  End with CNTL/Z.');MODE='cfg';CUR={}}
const PRIO_MSG=['% Bridge Priority must be in increments of 4096.','% Allowed values are:','  0     4096  8192  12288 16384 20480 24576 28672','  32768 36864 40960 45056 49152 53248 57344 61440'];
function mkVlan(v){if(!V[v]){V[v]={name:'VLAN'+String(v).padStart(4,'0'),state:'active',shut:false};return true}return false}
function vtpClient(){if(S.vtpMode==='client'){out('VTP VLAN configuration not allowed when device is in CLIENT mode.');return true}return false}
function vlanChanged(){saveVlans();markDirty();PORTS.forEach(n=>{if(isFwd(n)){const r=R.ports[n];const before=r.learned.length;r.learned=r.learned.filter(e=>vlanOk(e.vlan));learn(n)}});sync()}
function enterIf(c){const n=c.a.if,k=kindOf(n);
  if(c.no){if(isPhys(n)){out('% Removal of physical interfaces is not permitted');return}if(!S.ifaces[n])return;if(n==='Vlan1'){out('% Cannot remove Vlan1');return}
    if(k==='po')PORTS.forEach(p=>{if(S.ifaces[p].cg&&S.ifaces[p].cg.id===numOf(n))S.ifaces[p].cg=null});delete S.ifaces[n];markDirty();sync();return}
  if(!S.ifaces[n]){S.ifaces[n]=k==='po'?mkPort(n):mkSvi(n);R.st[n]={link:'down',proto:'down'};markDirty();sync()}
  CUR={ifs:[n]};MODE='if'}
function parseRange(str){const s=str.replace(/\s*-\s*/g,'-').replace(/\s*,\s*/g,',').trim();const res=[];let lastType=null;
  for(const part of s.split(',')){let m=/^([a-z-]*)\s*(\S+)$/i.exec(part.trim());if(!m)return null;let ty=m[1].toLowerCase(),num=m[2];
    let t=ty?IFT.find(x=>x[0].toLowerCase().startsWith(ty)):lastType;if(!t||!['gi','te','vl'].includes(t[2]))return null;lastType=t;
    if(t[2]==='vl'){const x=/^(\d+)(?:-(\d+))?$/.exec(num);if(!x)return null;const a=+x[1],b=x[2]?+x[2]:a;if(a<1||b>4094||b<a)return null;for(let v=a;v<=b;v++)res.push('Vlan'+v);continue}
    const re=t[2]==='gi'?/^1\/0\/(\d+)(?:-(\d+))?$/:/^1\/1\/(\d+)(?:-(\d+))?$/,mx=t[2]==='gi'?48:4;const x=re.exec(num);if(!x)return null;const a=+x[1],b=x[2]?+x[2]:a;if(a<1||b>mx||b<a)return null;
    for(let p=a;p<=b;p++)res.push(t[0]+(t[2]==='gi'?'1/0/':'1/1/')+p)}
  return[...new Set(res)]}
function seqNext(acl){return acl.entries.length?Math.max(...acl.entries.map(e=>e.seq))+10:10}
function stdEntry(c){const act=c.a.act,log=c.kw.includes('log')?' log':'';let text,disp;
  if(c.kw.includes('any')){text=act+' any';disp=text}
  else{const ip=c.a.h||c.a.src,wc=c.a.wc;if(!wc||wc==='0.0.0.0'){text=act+' '+ip;disp=text}else{const net=ip.split('.').map((o,k)=>(+o)&~(+wc.split('.')[k])&255).join('.');text=act+' '+net+' '+wc;disp=act+' '+net+', wildcard bits '+wc}}
  return{text:text+log,disp:disp+log}}
const PORTN={www:80,telnet:23,ftp:21,'ftp-data':20,smtp:25,domain:53,pop3:110,tftp:69,snmp:161,bootps:67,bootpc:68,ntp:123,syslog:514,bgp:179,ssh:22,https:443};
const PORTNAME={80:'www',23:'telnet',21:'ftp',20:'ftp-data',25:'smtp',53:'domain',110:'pop3',69:'tftp',161:'snmp',67:'bootps',68:'bootpc',123:'ntp',514:'syslog',179:'bgp'};
const PROTOS=['ahp','eigrp','esp','gre','icmp','igmp','ip','ipinip','nos','ospf','pcp','pim','tcp','udp'];
function extEntry(act,rest){const t=tokenize(rest);let i=0;const o=[act],d=[act];const fail=()=>({err:t[i]?t[i].pos:rest.length});
  const pr=t[i]&&t[i].s.toLowerCase();if(!pr||!(PROTOS.includes(pr)||/^\d+$/.test(pr)&&+pr<256))return fail();o.push(pr);d.push(pr);i++;
  const addr=()=>{const s=t[i]&&t[i].s.toLowerCase();if(!s)return false;if(s==='any'){o.push('any');d.push('any');i++;return true}
    if(s==='host'){i++;if(!t[i]||!isIp(t[i].s))return false;o.push('host '+t[i].s);d.push('host '+t[i].s);i++;return true}
    if(isIp(t[i].s)){const a=t[i].s;i++;if(!t[i]||!isIp(t[i].s))return false;o.push(a+' '+t[i].s);d.push(a+' '+t[i].s);i++;return true}return false};
  const port=()=>{const s=t[i]&&t[i].s.toLowerCase();if(!['eq','neq','gt','lt','range'].includes(s))return true;if(pr!=='tcp'&&pr!=='udp')return false;i++;const n=s==='range'?2:1;const ps=[];
    for(let k=0;k<n;k++){const v=t[i]&&t[i].s.toLowerCase();if(!v)return false;let num=/^\d+$/.test(v)?+v:PORTN[v];if(num==null||num>65535)return false;ps.push(num);i++}
    o.push(s+' '+ps.map(p=>PORTNAME[p]||p).join(' '));d.push(s+' '+ps.map(p=>PORTNAME[p]||p).join(' '));return true};
  if(!addr())return fail();if(!port())return fail();if(!addr())return fail();if(!port())return fail();
  while(i<t.length){const s=t[i].s.toLowerCase();if(['established','log','log-input','echo','echo-reply','unreachable'].includes(s)){o.push(s);d.push(s);i++}else return fail()}
  return{text:o.join(' '),disp:d.join(' ')}}
function addAcl(name,type,numbered,ent,seq){const a=S.acls[name]||(S.acls[name]={type,numbered,entries:[]});if(a.type!==type){out('% Access list '+name+' is a '+a.type+' access list');return}
  ent.seq=seq||seqNext(a);if(a.entries.some(e=>e.seq===ent.seq)){out('% Duplicate sequence number');return}if(a.entries.some(e=>e.text===ent.text&&!ent.remark))return;a.entries.push(ent);a.entries.sort((x,y)=>x.seq-y.seq);markDirty()}
function stdNodes(fn){const LOG=N('log','Log matches against this entry',[],fn);return['deny','permit'].map(act=>N(act,act==='deny'?'Specify packets to reject':'Specify packets to forward',[N('any','Any source host',[LOG],fn),N('host','A single host address',[A('ip','h','Host address',[LOG],fn)]),A('ip','src','Address to match',[A('ip','wc','Wildcard bits',[LOG],fn),LOG],fn)],null,{n:'act'}))}
function extNodes(fn){return['deny','permit'].map(act=>N(act,act==='deny'?'Specify packets to reject':'Specify packets to forward',[A('line','rest','<0-255> An IP protocol number, or ahp|eigrp|esp|gre|icmp|igmp|ip|ospf|pim|tcp|udp ...',[],fn)],null,{n:'act'}))}
const extCaret=(c,e)=>{R.promptLen2=c.text.indexOf(c.a.rest)+e.err;return{caretCol:R.promptLen2}};
function cryptoGen(c){return(async()=>{if(S.hostname==='Switch'){out('% Please define a hostname other than Switch.');return}if(!S.domain){out('% Please define a domain-name first.');return}
  let bits=c.a.mod;if(S.rsa){const r=await yesno('% You already have RSA keys defined named '+S.hostname+'.'+S.domain+'.\n% Do you really want to replace them? [yes/no]: ');if(!r)return}
  if(!bits){out('The name for the keys will be: '+S.hostname+'.'+S.domain,'Choose the size of the key modulus in the range of 512 to 4096 for your','  General Purpose Keys. Choosing a key modulus greater than 512 may take','  a few minutes.','');await flush();const a=(await T.readLine('How many bits in the modulus [2048]: ')).trim();bits=a?+a:2048;if(!(bits>=512&&bits<=4096)){out('% Invalid modulus');return}}
  else out('The name for the keys will be: '+S.hostname+'.'+S.domain,'');
  out('% Generating '+bits+' bit RSA keys, keys will be non-exportable...');await flush();T.state='busy';await sleep(bits>2048?2500:1200);
  let blob='';for(let k=0;k<60;k++)blob+=B64[(strHash(S.hostname+k+bits)%62)+2];S.rsa={bits,label:'TP-self-signed-'+strHash(SERIAL),blob};markDirty();
  out('[OK] (elapsed time was '+(bits>2048?3:1)+' seconds)');setTimeout(()=>log('SSH',5,'ENABLED','SSH '+(S.sshVer===2?'2.0':'1.99')+' has been enabled'),500)})()}
function userFn(c){const u=c.a.user;if(c.no){delete S.users[u];markDirty();return}const o={priv:c.a.priv!=null?c.a.priv:(S.users[u]?S.users[u].priv:null)};
  if(c.kw.includes('secret')){if(c.a.hash){if(!/^\$\d\$/.test(c.a.hash)&&!c.a.hash.startsWith('$')){out('ERROR: The secret you entered is not a valid encrypted secret.','To enter an UNENCRYPTED secret, do not specify type 9 encryption.','When you properly enter an UNENCRYPTED secret, it will be encrypted.');return}o.secret=c.a.hash}else o.secret=hash9(c.a.pw)}
  else{if(c.a.p7){const p=dec7(c.a.p7);if(p==null){out('Invalid encrypted password: '+c.a.p7);return}o.pw={p,e:true}}else o.pw={p:c.a.pw,e:S.spe}}
  S.users[u]=o;markDirty()}
function setPrio(v,p){if(p%4096){out(...PRIO_MSG);return false}S.stpPrio[v]=p;return true}
function restartStp(){PORTS.forEach(n=>{if(isUp(n)){clearT(n);const r=R.ports[n];r.stp='BLK';r.learned=[];afterUp(n)}});sync()}
const ERRC=['all','arp-inspection','bpduguard','channel-misconfig','dhcp-rate-limit','link-flap','loopback','psecure-violation','security-violation','storm-control','udld'];
const LVL=['alerts','critical','debugging','emergencies','errors','informational','notifications','warnings'];
function cfgKids(){
  const ipKids=[
    N('access-list','Named access list',[N('extended','Extended Access List',[A('word','nm','Access-list name',[],c=>{if(c.no){delete S.acls[c.a.nm];markDirty();return}const a=S.acls[c.a.nm];if(a&&a.type!=='extended'){out('% A named standard IP access list with this name already exists');return}if(!a){S.acls[c.a.nm]={type:'extended',numbered:false,entries:[]};markDirty()}CUR={acl:c.a.nm};MODE='acle'})]),
      N('standard','Standard Access List',[A('word','nm','Access-list name',[],c=>{if(c.no){delete S.acls[c.a.nm];markDirty();return}const a=S.acls[c.a.nm];if(a&&a.type!=='standard'){out('% A named extended IP access list with this name already exists');return}if(!a){S.acls[c.a.nm]={type:'standard',numbered:false,entries:[]};markDirty()}CUR={acl:c.a.nm};MODE='acls'})])]),
    N('default-gateway','Specify default gateway (if not routing IP)',[A('ip','gw','IP address of default gateway',[],c=>{S.dg=c.no?null:c.a.gw;markDirty()})],c=>{if(!c.no)return INC;S.dg=null;markDirty()}),
    N('dhcp','Configure DHCP server and relay parameters',[N('snooping','DHCP Snooping',[N('vlan','DHCP Snooping vlan',[A('vlist','vl','DHCP Snooping vlan first number or vlan range,example: 1,3-5,7,9-11',[],c=>{const s=new Set(S.snoopVlans);c.a.vl.forEach(v=>c.no?s.delete(v):s.add(v));S.snoopVlans=[...s].sort((a,b)=>a-b);markDirty()})]),N('information','DHCP Snooping information',[N('option','DHCP Snooping information option',[],c=>{S.opt82=!c.no;markDirty()})])],c=>{S.snoop=!c.no;markDirty()})]),
    N('domain','IP DNS Resolver',[N('lookup','Enable IP Domain Name System hostname translation',[],c=>{S.lookup=!c.no;markDirty()}),N('name','Define the default domain name',[A('word','dn','Default domain name',[],c=>{S.domain=c.no?null:c.a.dn;markDirty()})],c=>{if(!c.no)return INC;S.domain=null;markDirty()})]),
    N('domain-name','Define the default domain name',[A('word','dn','Default domain name',[],c=>{S.domain=c.no?null:c.a.dn;markDirty()})],c=>{if(!c.no)return INC;S.domain=null;markDirty()},{hide:true}),
    N('domain-lookup','Enable IP Domain Name System hostname translation',[],c=>{S.lookup=!c.no;markDirty()},{hide:true}),
    N('http','HTTP server configuration',[N('server','Enable HTTP server',[],c=>{S.http=!c.no;markDirty()}),N('secure-server','Enable HTTP secure server',[],c=>{S.https=!c.no;markDirty()}),N('authentication','Set http server authentication method',[N('local','Local username database',[],()=>{})])]),
    N('name-server','Specify address of name server to use',[A('ip','ns','Domain server IP address (maximum of 6)',[],c=>{if(c.no)S.ns=S.ns.filter(x=>x!==c.a.ns);else if(!S.ns.includes(c.a.ns))S.ns.push(c.a.ns);markDirty()})]),
    N('route','Establish static routes',[A('ip','net','Destination prefix',[A('ip','mask','Destination prefix mask',[...IFREF('nhif',[A('num','ad','Distance metric for this route',[],routeFn,{r:[1,255]})],routeFn,['vl','po','lo']),A('ip','nh','Forwarding router\'s address',[A('num','ad','Distance metric for this route',[],routeFn,{r:[1,255]})],routeFn)],c=>{if(!c.no)return INC;routeFn(c)})])]),
    N('routing','Enable IP routing',[],c=>{S.routing=!c.no;markDirty()}),
    N('ssh','Configure ssh options',[N('version','Specify protocol version supported',[A('num','v','Protocol version',[],c=>{S.sshVer=c.no?null:c.a.v;markDirty();if(!S.rsa&&!c.no)out('Please create RSA keys to enable SSH (and of atleast 768 bits for SSH v2).')},{r:[1,2]})],c=>{if(!c.no)return INC;S.sshVer=null;markDirty()}),
      N('time-out','Specify SSH time-out interval',[A('num','t','SSH time-out interval (secs)',[],c=>{S.sshTmo=c.no?null:c.a.t;markDirty()},{r:[1,120]})],c=>{if(!c.no)return INC;S.sshTmo=null}),
      N('authentication-retries','Specify number of SSH authentication retries',[A('num','r','Number of authentication retries',[],c=>{S.sshRetry=c.no?null:c.a.r;markDirty()},{r:[0,5]})],c=>{if(!c.no)return INC;S.sshRetry=null})]),
  ];
  const lineK=[N('console','Primary terminal line',[A('num','l0','First Line number',[],c=>{CUR={lines:[S.lines.con]};MODE='line'},{r:[0,0]})]),
    N('vty','Virtual terminal',[A('num','l0','First Line number',[A('num','l1','Last Line number',[],c=>{if(c.a.l1<c.a.l0){out('%Invalid line range');return}CUR={lines:S.lines.vty.slice(c.a.l0,c.a.l1+1)};MODE='line'},{r:[1,15]})],c=>{CUR={lines:[S.lines.vty[c.a.l0]]};MODE='line'},{r:[0,15]})])];
  const enSecret=N('secret','Assign the privileged level secret (MAX of 25 characters)',[N('0','Specifies an UNENCRYPTED password will follow',[A('word','pw','The UNENCRYPTED (cleartext) \'enable\' secret',[],enSec)]),N('5','Specifies a MD5 HASHED secret will follow',[A('word','hash','The HASHED \'enable\' secret string',[],enSec)]),N('8','Specifies a PBKDF2 HASHED secret will follow',[A('word','hash','The HASHED \'enable\' secret string',[],enSec)]),N('9','Specifies a SCRYPT HASHED secret will follow',[A('word','hash','The HASHED \'enable\' secret string',[],enSec)]),A('word','pw','The UNENCRYPTED (cleartext) \'enable\' secret',[],enSec)],c=>{if(!c.no)return INC;S.secret=null;markDirty()});
  const enPw=N('password','Assign the privileged level password (MAX of 25 characters)',[N('0','Specifies an UNENCRYPTED password will follow',[A('line','pw','The UNENCRYPTED (cleartext) \'enable\' password',[],enPwFn)]),N('7','Specifies a HIDDEN password will follow',[A('word','p7','The HIDDEN \'enable\' password string',[],enPwFn)]),A('line','pw','The UNENCRYPTED (cleartext) \'enable\' password',[],enPwFn)],c=>{if(!c.no)return INC;S.enpw=null;markDirty()});
  const SECRET=N('secret','Specify the secret for the user',[N('0','Specifies an UNENCRYPTED secret will follow',[A('word','pw','The UNENCRYPTED (cleartext) user secret',[],userFn)]),N('5','Specifies a MD5 HASHED secret will follow',[A('word','hash','The HASHED user secret string',[],userFn)]),N('9','Specifies a SCRYPT HASHED secret will follow',[A('word','hash','The HASHED user secret string',[],userFn)]),A('word','pw','The UNENCRYPTED (cleartext) user secret',[],userFn)]);
  const PASSWORD=N('password','Specify the password for the user',[N('0','Specifies an UNENCRYPTED password will follow',[A('line','pw','The UNENCRYPTED (cleartext) user password',[],userFn)]),N('7','Specifies a HIDDEN password will follow',[A('word','p7','The HIDDEN user password string',[],userFn)]),A('line','pw','The UNENCRYPTED (cleartext) user password',[],userFn)]);
  const bannerFn=kind=>async c=>{const key={motd:'motd',login:'bLogin',exec:'bExec'}[kind];if(c.no){S[key]=null;markDirty();return}const raw=c.a.txt;const dl=raw[0];let rest=raw.slice(1);const k=rest.indexOf(dl);let text;
    if(k>=0)text=rest.slice(0,k);else{out("Enter TEXT message.  End with the character '"+dl+"'.");await flush();const L=[rest];for(;;){const l=await T.readLine('');const j=l.indexOf(dl);if(j>=0){L.push(l.slice(0,j));break}L.push(l)}text=L.join('\n')}
    S[key]=text;markDirty()};
  const K=[
    N('access-list','Add an access list entry',[A('num','num','IP standard access list',[...stdNodes(c=>{const e=stdEntry(c);addAcl(String(c.a.num),'standard',true,e)}),N('remark','Access list entry comment',[A('line','rm','Comment up to 100 characters',[],c=>addAcl(String(c.a.num),'standard',true,{text:'remark '+c.a.rm,remark:true}))])],c=>{if(!c.no)return INC;delete S.acls[String(c.a.num)];markDirty()},{r:[1,99]}),
      A('num','num','IP extended access list',[...extNodes(c=>{const e=extEntry(c.a.act,c.a.rest);if(e.err!=null)return{caretCol:c.text.indexOf(c.a.rest)+e.err};addAcl(String(c.a.num),'extended',true,e)}),N('remark','Access list entry comment',[A('line','rm','Comment up to 100 characters',[],c=>addAcl(String(c.a.num),'extended',true,{text:'remark '+c.a.rm,remark:true}))])],c=>{if(!c.no)return INC;delete S.acls[String(c.a.num)];markDirty()},{r:[100,199]})]),
    N('banner','Define a login banner',[N('exec','Set EXEC process creation banner',[A('line','txt','c  banner-text c, where \'c\' is a delimiting character',[],bannerFn('exec'))],c=>c.no?bannerFn('exec')(c):INC),N('login','Set login banner',[A('line','txt','c  banner-text c, where \'c\' is a delimiting character',[],bannerFn('login'))],c=>c.no?bannerFn('login')(c):INC),N('motd','Set Message of the Day banner',[A('line','txt','c  banner-text c, where \'c\' is a delimiting character',[],bannerFn('motd'))],c=>c.no?bannerFn('motd')(c):INC)]),
    N('cdp','Global CDP configuration subcommands',[N('run','Enable CDP',[],c=>{S.cdp=!c.no;markDirty()})]),
    N('clock','Configure time-of-day clock',[N('timezone','Configure time zone',[A('word','tz','name of time zone',[A('num','h','Hours offset from UTC',[A('num','m','Minutes offset from UTC',[],tzFn,{r:[0,59]})],tzFn,{r:[-23,23]})])],c=>{if(!c.no)return INC;S.tz=null;markDirty()})]),
    N('crypto','Encryption module',[N('key','Long term key operations',[N('generate','Generate new keys',[N('rsa','Generate RSA keys',[N('general-keys','Generate a general purpose RSA key pair for signing and encryption',[N('modulus','Provide number of modulus bits on the command line',[A('num','mod','size of the key modulus [512-4096]',[],cryptoGen,{r:[512,4096]})])],cryptoGen),N('modulus','Provide number of modulus bits on the command line',[A('num','mod','size of the key modulus [512-4096]',[],cryptoGen,{r:[512,4096]})])],cryptoGen)]),
      N('zeroize','Remove keys',[N('rsa','Remove RSA keys',[],async()=>{if(!S.rsa){out('% No Signature RSA Keys found in configuration.');return}out('% All keys will be removed.','% All router certs issued using these keys will also be removed.');if(await yesno('Do you really want to remove these keys? [yes/no]: ')){S.rsa=null;markDirty();setTimeout(()=>log('SSH',5,'DISABLED','SSH 1.99 has been disabled'),300)}})])])]),
    N('default','Set a command to its defaults',[N('interface','Select an interface to configure',IFREF('if',[],c=>{const n=c.a.if;if(!S.ifaces[n])return{invAt:'if'};const k=kindOf(n);const keep=S.ifaces[n].cg;S.ifaces[n]=isPhys(n)||k==='po'?mkPort(n):mkSvi(n);if(isPhys(n)){R.ports[n].errdis=null;relink(n)}markDirty();sync();out('Interface '+n+' set to default configuration')}))]),
    N('do','To run exec commands in config mode',[A('line','x','Exec Command',[],()=>{})]),
    N('enable','Modify enable password parameters',[enPw,enSecret]),
    END,
    N('errdisable','Error disable',[N('recovery','Error disable recovery',[N('cause','Enable error disable recovery for application',ERRC.map(cs=>N(cs,'Enable timer to recover from '+cs+' error disable state',[],c=>{const L=cs==='all'?ERRC.slice(1):[cs];const s=new Set(S.errCauses);L.forEach(x=>c.no?s.delete(x):s.add(x));S.errCauses=[...s].sort();markDirty();PORTS.forEach(scheduleRecovery)}))),N('interval','Error disable recovery timer value',[A('num','sec','timer-interval(sec)',[],c=>{S.errInt=c.no?300:c.a.sec;markDirty()},{r:[30,86400]})],c=>{if(!c.no)return INC;S.errInt=300})])]),
    EXIT,
    N('hostname','Set system\'s network name',[A('word','h','This system\'s network name',[],c=>{if(!/^[A-Za-z][A-Za-z0-9_-]{0,62}$/.test(c.a.h)&&!/^[A-Za-z0-9]/.test(c.a.h)){out('% Hostname contains one or more illegal characters.');return}S.hostname=c.a.h;markDirty()})],c=>{if(!c.no)return INC;S.hostname='Switch';markDirty()}),
    N('interface','Select an interface to configure',[...IFREF('if',[],enterIf),N('range','interface range command',[A('line','rng','',[],c=>{const L=parseRange(c.a.rng);if(!L||!L.length){return{caretCol:c.text.indexOf(c.a.rng)}}
      L.forEach(n=>{if(!S.ifaces[n]){S.ifaces[n]=mkSvi(n);R.st[n]={link:'down',proto:'down'}}});markDirty();sync();CUR={ifs:L};MODE='ifr'})])]),
    N('ip','Global IP configuration subcommands',ipKids),
    N('line','Configure a terminal line',lineK),
    N('lldp','LLDP',[N('run','Enable LLDP',[],c=>{S.lldp=!c.no;markDirty()})]),
    N('logging','Modify message logging facilities',[A('ip','lh','IP address of the logging host',[],logHost),N('host','Set syslog server IP address and parameters',[A('ip','lh','IP address of the syslog server',[],logHost)]),
      N('buffered','Set buffered logging parameters',[A('num','sz','Logging buffer size',[],c=>{S.logBuf=c.no?null:c.a.sz;markDirty()},{r:[4096,2147483647]}),...LVL.map(l=>N(l,'Logging severity level',[],()=>{}))],c=>{S.logBuf=null;markDirty()}),
      N('console','Set console logging parameters',LVL.map(l=>N(l,'Logging severity level',[],c=>{S.logCon=!c.no;markDirty()})),c=>{S.logCon=!c.no;markDirty()})]),
    N('mac','MAC configuration',[N('address-table','Configure the MAC address table',[N('aging-time','Set MAC address table entry maximum age',[A('num','age','Aging time in seconds',[],c=>{if(c.a.age>0&&c.a.age<10){out('% Invalid aging time');return}S.aging=c.no?300:c.a.age;markDirty()},{r:[0,1000000]})],c=>{if(!c.no)return INC;S.aging=300;markDirty()}),
      N('static','static keyword',[A('mac','mac','48 bit mac address',[N('vlan','VLAN keyword',[A('num','vid','VLAN id of mac address',[N('interface','interface',IFREF('if',[],c=>{S.macStatic=S.macStatic.filter(m=>!(m.mac===c.a.mac&&m.vlan===c.a.vid));if(!c.no)S.macStatic.push({mac:c.a.mac,vlan:c.a.vid,ifn:c.a.if});markDirty()},['gi','te','po']))],c=>{if(!c.no)return INC;S.macStatic=S.macStatic.filter(m=>!(m.mac===c.a.mac&&m.vlan===c.a.vid));markDirty()},{r:[1,4094]})])])])])]),
    N('ntp','Configure NTP',[N('server','Configure NTP server',[A('ip','srv','IP address of peer',[N('prefer','Prefer this peer when possible',[],ntpFn)],ntpFn)])]),
    N('service','Modify use of network based services',[N('password-encryption','Encrypt system passwords',[],c=>{S.spe=!c.no;if(S.spe){[S.enpw,S.lines.con.pw,...S.lines.vty.map(l=>l.pw),...Object.values(S.users).map(u=>u.pw)].forEach(p=>{if(p)p.e=true})}markDirty()}),N('timestamps','Timestamp debug/log messages',[A('line','x','',[],()=>{})],()=>{}),N('call-home','Enable call-home service',[],()=>{},{hide:true})]),
    N('snmp-server','Modify SNMP engine parameters',[N('community','Enable SNMP; set community string and access privs',[A('word','cm','SNMP community string',[N('RO','Read-only access with this community string',[A('word','acl','Std IP accesslist allowing access with this community string',[],snmpFn)],snmpFn,{n:'mode'}),N('RW','Read-write access with this community string',[A('word','acl','Std IP accesslist allowing access with this community string',[],snmpFn)],snmpFn,{n:'mode'})],snmpFn)]),
      N('contact','Text for mib object sysContact',[A('line','t','identification of the contact person for this managed node',[],c=>{S.snmpCon=c.no?null:c.a.t;markDirty()})],c=>{if(!c.no)return INC;S.snmpCon=null}),N('location','Text for mib object sysLocation',[A('line','t','The physical location of this node',[],c=>{S.snmpLoc=c.no?null:c.a.t;markDirty()})],c=>{if(!c.no)return INC;S.snmpLoc=null})]),
    N('spanning-tree','Spanning Tree Subsystem',[N('mode','Spanning tree operating mode',['mst','pvst','rapid-pvst'].map(m=>N(m,{mst:'Multiple spanning tree mode',pvst:'Per-Vlan spanning tree mode','rapid-pvst':'Per-Vlan rapid spanning tree mode'}[m],[],c=>{const nm=c.no?'rapid-pvst':m;if(nm!==S.stpMode){S.stpMode=nm;markDirty();restartStp()}})),c=>{if(!c.no)return INC;if(S.stpMode!=='rapid-pvst'){S.stpMode='rapid-pvst';markDirty();restartStp()}}),
      N('portfast','Spanning tree portfast options',[N('bpduguard','Enable portfast bpdu guard on this switch',[N('default','Enable bdpu guard by default on all portfast edge ports',[],c=>{S.bgDef=!c.no;markDirty()})]),N('default','Enable portfast by default on all access ports',[],c=>{S.pfDef=!c.no;markDirty();if(!c.no)out('%Warning: this command enables portfast by default on all interfaces. You','should now disable portfast explicitly on switched ports leading to hubs,','switches and bridges as they may create temporary bridging loops.')}),
        N('edge','Spanning tree portfast edge options',[N('default','Enable portfast edge by default on all access ports',[],c=>{S.pfDef=!c.no;markDirty()}),N('bpduguard','Enable portfast edge bpdu guard on this switch',[N('default','Enable bdpu guard by default on all portfast edge ports',[],c=>{S.bgDef=!c.no;markDirty()})])])]),
      N('extend','Spanning Tree 802.1t extensions',[N('system-id','Extend system-id into priority portion of the bridge id (PVST & Rapid PVST only)',[],()=>{})]),
      N('vlan','VLAN Switch Spanning Tree',[A('vlist','vl','Spanning tree VLAN id(s)',[N('priority','Set the bridge priority for the spanning tree',[A('num','p','bridge priority in increments of 4096',[],c=>{c.a.vl.forEach(v=>{if(c.no)delete S.stpPrio[v];else setPrio(v,c.a.p)});markDirty();sync()},{r:[0,61440]})],c=>{if(!c.no)return INC;c.a.vl.forEach(v=>delete S.stpPrio[v]);markDirty()}),
        N('root','Configure switch as root',[N('primary','Configure this switch as primary root for this spanning tree',[],c=>{c.a.vl.forEach(v=>{if(c.no){delete S.stpPrio[v];return}const rt=stpRoot(v);S.stpPrio[v]=rt.port===null?24576:Math.max(0,Math.min(24576,rt.prio-v-4096))});markDirty()}),N('secondary','Configure switch as secondary root',[],c=>{c.a.vl.forEach(v=>{if(c.no)delete S.stpPrio[v];else S.stpPrio[v]=28672});markDirty()})])],c=>{if(!c.no)return INC;c.a.vl.forEach(v=>delete S.stpPrio[v]);markDirty()})])]),
    N('username','Establish User Name Authentication',[A('word','user','User name',[N('privilege','Set user privilege level',[A('num','priv','User privilege level',[SECRET,PASSWORD],null,{r:[0,15]})]),SECRET,PASSWORD],c=>{if(!c.no)return INC;userFn(c)})]),
    N('vlan','Vlan commands',[A('vlist','vl','ISL VLAN IDs 1-4094',[],c=>{if(vtpClient())return;
      if(c.no){for(const v of c.a.vl){if(v===1||RESV(v)){out('% Default VLAN '+v+' may not be deleted.');continue}delete V[v]}vlanChanged();return}
      c.a.vl.forEach(mkVlan);vlanChanged();CUR={vlans:c.a.vl};MODE='vlan'})]),
    N('vtp','Configure VLAN database',[N('domain','Set the name of the VTP administrative domain.',[A('word','d','The ascii name for the VTP administrative domain.',[],c=>{out('Changing VTP domain name from '+(S.vtpDomain||'NULL')+' to '+c.a.d);S.vtpDomain=c.a.d;markDirty()})]),
      N('mode','Configure VTP device mode',['client','off','server','transparent'].map(m=>N(m,{client:'Set the device to client mode.',off:'Set the device to off mode.',server:'Set the device to server mode.',transparent:'Set the device to transparent mode.'}[m],[],c=>{const nm=c.no?'server':m;if(S.vtpMode===nm){out('Device mode already VTP '+nm.toUpperCase()+' for VLANS.');return}S.vtpMode=nm;out('Setting device to VTP '+nm[0].toUpperCase()+nm.slice(1)+' mode for VLANS.');markDirty()})),c=>{if(!c.no)return INC;S.vtpMode='server';out('Setting device to VTP Server mode for VLANS.')}),
      N('password','Set the password for the VTP administrative domain',[A('word','p','The ascii password for the VTP administrative domain.',[],c=>{S.vtpPw=c.a.p;out('Setting device VTP password to '+c.a.p)})],c=>{if(!c.no)return INC;S.vtpPw=null;out('Clearing device VTP password.')}),
      N('version','Set the administrative domain to VTP version',[A('num','v','Set the adminstrative domain VTP version number',[],c=>{S.vtpVer=c.no?1:c.a.v;markDirty()},{r:[1,3]})])]),
  ];
  return K}
function enSec(c){if(c.a.hash){if(!c.a.hash.startsWith('$')){out('ERROR: The secret you entered is not a valid encrypted secret.','To enter an UNENCRYPTED secret, do not specify type 9 encryption.','When you properly enter an UNENCRYPTED secret, it will be encrypted.');return}S.secret=c.a.hash}else{if(c.a.pw.length>25&&false)return;S.secret=hash9(c.a.pw)}if(S.enpw&&S.enpw.p===c.a.pw)out('The enable secret you have chosen is the same as your enable password.','This is not recommended.  Re-enter the enable secret.');markDirty()}
function enPwFn(c){if(c.a.p7){const p=dec7(c.a.p7);if(p==null){out('Invalid encrypted password: '+c.a.p7);return}S.enpw={p,e:true}}else{if(S.secret&&checkSecret(S.secret,c.a.pw)){out('The enable password you have chosen is the same as your enable secret.','This is not recommended.  Re-enter the enable password.');return}S.enpw={p:c.a.pw,e:S.spe}}markDirty()}
function tzFn(c){if(c.no){S.tz=null}else S.tz={name:c.a.tz,h:c.a.h,m:c.a.m||0};markDirty();onPanel()}
function ntpFn(c){S.ntp=S.ntp.filter(x=>x.ip!==c.a.srv);if(!c.no)S.ntp.push({ip:c.a.srv,prefer:c.kw.includes('prefer')});markDirty()}
function logHost(c){S.logHosts=S.logHosts.filter(x=>x!==c.a.lh);if(!c.no)S.logHosts.push(c.a.lh);markDirty()}
function snmpFn(c){S.snmp=S.snmp.filter(x=>x.name!==c.a.cm);if(!c.no)S.snmp.push({name:c.a.cm,mode:c.a.mode||'RO',acl:c.a.acl||null});markDirty()}
function routeFn(c){const l=maskLen(c.a.mask);if(l<0){out('%Inconsistent address and mask');return}const net=n2ip(netOf(c.a.net,l));if(net!==c.a.net&&!c.no){out('%Inconsistent address and mask');return}
  const nh=c.a.nh||c.a.nhif;S.routes=S.routes.filter(r=>!(r.net===net&&r.mask===c.a.mask&&(!nh||r.nh===nh)));if(!c.no)S.routes.push({net,mask:c.a.mask,nh,ad:c.a.ad||1});markDirty()}
const dyn=(i,n)=>{if(i.mode.startsWith('dynamic')){out('Command rejected: '+n+' is a dynamic port.');return true}return false};
function setIp(c,i,n){if(c.no){if(c.kw.includes('secondary')&&c.a.addr){i.sec=(i.sec||[]).filter(x=>x.a!==c.a.addr)}else{i.ip=null;i.sec=[]}return}
  const a=c.a.addr,l=maskLen(c.a.mask);if(l<0){out('Bad mask 0x'+ip2n(c.a.mask).toString(16).toUpperCase()+' for address '+a);return}
  if(l<31){const net=netOf(a,l);if(ip2n(a)===net||ip2n(a)===net+2**(32-l)-1){out('Bad mask /'+l+' for address '+a);return}}
  for(const o of Object.keys(S.ifaces)){if(o===n)continue;const x=S.ifaces[o];if(!x.ip)continue;if(inNet(a,netOf(x.ip.a,x.ip.l),x.ip.l)||inNet(x.ip.a,netOf(a,l),l)){out('% '+n2ip(netOf(a,l))+' overlaps with '+o);return}}
  if(c.kw.includes('secondary')){if(!i.ip){out('% Need primary address before secondary');return}i.sec=i.sec||[];i.sec.push({a,l})}else i.ip={a,l}}
function mkIpAddr(l3check){const f=c=>{let bad=false;EI((i,n)=>{if(bad)return;if(l3check&&!i.l3){bad=true;return}if(c.kw.includes('dhcp')){out('% DHCP client not simulated');return}setIp(c,i,n)});if(bad)return{invAt:'address'}};
  const sec=N('secondary','Make this IP address a secondary address',[],f);
  return N('address','Set the IP address of an interface',[A('ip','addr','IP address',[A('ip','mask','IP subnet mask',[sec],f)],c=>c.no?f(c):INC),N('dhcp','IP Address negotiated via DHCP',[],f)],c=>c.no?f(c):INC)}
const ACLGRP=N('access-group','Specify access control for packets',[A('word','acl','IP access list name',[N('in','inbound packets',[],aclGrp,{n:'dir'}),N('out','outbound packets',[],aclGrp,{n:'dir'})])]);
function aclGrp(c){EI(i=>{if(c.a.dir==='in')i.aclIn=c.no?null:c.a.acl;else i.aclOut=c.no?null:c.a.acl})}
function shutFn(c){for(const n of CUR.ifs){const i=S.ifaces[n];if(c.no){if(!i.shut){continue}i.shut=false;if(isPhys(n)){R.ports[n].errdis=null;sync();relink(n)}}else{if(i.shut)continue;i.shut=true;if(isPhys(n)){R.ports[n].errdis=null;relink(n)}}}markDirty();sync()}
function setCg(c){if(c.no){EI(i=>{i.cg=null});return}const id=c.a.id;const po='Port-channel'+id;
  const ex=PORTS.find(n=>S.ifaces[n].cg&&S.ifaces[n].cg.id===id);if(ex){const em=S.ifaces[ex].cg.mode;const fam=m=>m==='on'?'on':m==='active'||m==='passive'?'lacp':'pagp';if(fam(em)!==fam(c.a.cgm)){out('Command rejected (Port-channel'+id+', '+CUR.ifs[0]+'): Invalid etherchnl mode of the interface');return}}
  if(!S.ifaces[po]){out('Creating a port-channel interface Port-channel '+id);S.ifaces[po]=mkPort(po);R.st[po]={link:'down',proto:'down'}}
  EI((i,n)=>{i.cg={id,mode:c.a.cgm};relink(n)})}
function swFn(f){return c=>{let bad=null;for(const n of CUR.ifs){if(S.ifaces[n].l3){bad=n;break}}if(bad){out('% Command rejected: '+bad+' is not a switchport.');return}return f(c)}}
function ifPhysKids(po){const K=[
  N('cdp','CDP interface subcommands',[N('enable','Enable CDP on interface',[],c=>EI(i=>{i.cdp=!c.no}))]),
  N('channel-group','Etherchannel/port bundling configuration',[A('num','id','Channel group number',[N('mode','Etherchannel Mode of the interface',[['active','Enable LACP unconditionally'],['auto','Enable PAgP only if a PAgP device is detected'],['desirable','Enable PAgP unconditionally'],['on','Enable Etherchannel only'],['passive','Enable LACP only if a LACP device is detected']].map(([m,h])=>N(m,h,[],setCg,{n:'cgm'})))],c=>c.no?setCg(c):INC,{r:[1,128]})],c=>c.no?setCg(c):INC),
  N('description','Interface specific description',[A('line','txt','Up to 200 characters describing this interface',[],c=>EI(i=>{i.desc=c.no?'':c.a.txt.slice(0,200)}))],c=>{if(!c.no)return INC;EI(i=>{i.desc=''})}),
  N('duplex','Configure duplex operation.',['auto','full','half'].map(d=>N(d,{auto:'Enable AUTO duplex configuration',full:'Force full duplex operation',half:'Force half-duplex operation'}[d],[],c=>EI((i,n)=>{i.duplex=c.no?'auto':d;if(isUp(n))relink(n)}))),c=>{if(!c.no)return INC;EI(i=>{i.duplex='auto'})}),
  END,EXIT,
  N('ip','Interface Internet Protocol config commands',[ACLGRP,mkIpAddr(true),N('dhcp','Configure DHCP parameters for this interface',[N('snooping','DHCP Snooping',[N('trust','DHCP Snooping trust config',[],c=>EI(i=>{i.trust=!c.no}))])])]),
  N('power','Power configuration',[N('inline','Inline power configuration',[N('auto','Automatically detect and power inline devices',[N('max','Maximum power for the PoE port',[A('num','mw','milli-watts',[],poeFn('auto'),{r:[4000,30000]})])],poeFn('auto')),N('never','Never apply inline power',[],poeFn('never')),N('static','High priority inline power interface',[N('max','Maximum power for the PoE port',[A('num','mw','milli-watts',[],poeFn('static'),{r:[4000,30000]})])],poeFn('static'))])]),
  N('shutdown','Shutdown the selected interface',[],shutFn),
  N('spanning-tree','Spanning Tree Subsystem',[N('bpduguard','Don\'t accept BPDUs on this interface',[N('disable','Disable BPDU guard for this interface',[],c=>EI(i=>{i.bg=c.no?null:'disable'})),N('enable','Enable BPDU guard for this interface',[],c=>EI(i=>{i.bg=c.no?null:'enable'}))],c=>{if(!c.no)return INC;EI(i=>{i.bg=null})}),
    N('cost','Change an interface\'s spanning tree port path cost',[A('num','cost','port path cost',[],c=>EI(i=>{i.cost=c.no?null:c.a.cost}),{r:[1,200000000]})],c=>{if(!c.no)return INC;EI(i=>{i.cost=null})}),
    N('port-priority','Change an interface\'s spanning tree port priority',[A('num','pp','port priority in increments of 16',[],c=>{if(c.a.pp%16){out('% Port Priority in increments of 16 is required','% Allowed values are:','  0   16  32  48  64  80  96  112 128 144 160 176 192 208 224 240');return}EI(i=>{i.pprio=c.no?null:c.a.pp})},{r:[0,240]})],c=>{if(!c.no)return INC;EI(i=>{i.pprio=null})}),
    N('portfast','Portfast options for the interface',[N('disable','Disable portfast for this interface',[],c=>EI(i=>{i.pf=c.no?null:'disable'})),N('trunk','Enable portfast on the interface even in trunk mode',[],c=>{EI(i=>{i.pf=c.no?null:'trunk'});if(!c.no)pfWarn(true)}),N('edge','Enable portfast edge on the interface',[N('trunk','Enable portfast edge on the interface even in trunk mode',[],c=>{EI(i=>{i.pf=c.no?null:'trunk'});if(!c.no)pfWarn(true)})],c=>{EI(i=>{i.pf=c.no?null:'on'});if(!c.no)pfWarn(false)})],c=>{EI(i=>{i.pf=c.no?null:'on'});if(!c.no)pfWarn(false)})]),
  N('speed','Configure speed operation.',['10','100','1000','auto'].map(s=>N(s,{10:'Force 10 Mbps operation',100:'Force 100 Mbps operation',1000:'Force 1000 Mbps operation',auto:'Enable AUTO speed configuration'}[s],[],c=>EI((i,n)=>{i.speed=c.no?'auto':s;if(isUp(n))relink(n)}))),c=>{if(!c.no)return INC;EI(i=>{i.speed='auto'})}),
  N('storm-control','storm configuration',[N('broadcast','Broadcast address storm control',[N('level','Set storm suppression level on this interface',[A('word','lv','Enter rising threshold <0.00 - 100.00>',[],c=>{if(!c.no&&!/^\d{1,3}(\.\d{1,2})?$/.test(c.a.lv)||+c.a.lv>100)return{invAt:'lv'};EI(i=>{i.storm=c.no?null:c.a.lv})})],c=>{if(!c.no)return INC;EI(i=>{i.storm=null})})])]),
  N('switchport','Set switching mode characteristics',[
    N('access','Set access mode characteristics of the interface',[N('vlan','Set VLAN when interface is in access mode',[A('num','v','VLAN ID of the VLAN when this port is in access mode',[],swFn(c=>{const v=c.no?1:c.a.v;if(!c.no&&!V[v]&&S.vtpMode!=='client'){out('% Access VLAN does not exist. Creating vlan '+v);mkVlan(v);saveVlans()}EI((i,n)=>{i.access=v;relearn(n)})}),{r:[1,4094]})],c=>{if(!c.no)return INC;EI((i,n)=>{i.access=1;relearn(n)})})]),
    N('mode','Set trunking mode of the interface',[N('access','Set trunking mode to ACCESS unconditionally',[],swFn(c=>setMode(c,'access')),{n:'m'}),N('dynamic','Set trunking mode to dynamically negotiate access or trunk mode',[N('auto','Set trunking mode dynamic negotiation parameter to AUTO',[],swFn(c=>setMode(c,'dynamic auto'))),N('desirable','Set trunking mode dynamic negotiation parameter to DESIRABLE',[],swFn(c=>setMode(c,'dynamic desirable')))]),N('trunk','Set trunking mode to TRUNK unconditionally',[],swFn(c=>setMode(c,'trunk')))],c=>{if(!c.no)return INC;setMode(c,'dynamic auto')}),
    N('nonegotiate','Device will not engage in negotiation protocol on this interface',[],swFn(c=>{for(const n of CUR.ifs){if(!c.no&&S.ifaces[n].mode.startsWith('dynamic')){out("Command rejected: Conflict between 'nonegotiate' and 'dynamic' status.");return}}EI(i=>{i.nonego=!c.no})})),
    N('port-security','Security related command',[
      N('mac-address','Secure mac address',[N('sticky','Configure dynamic secure addresses as sticky',[A('mac','mac','48 bit mac address',[],swFn(c=>psMac(c,true)))],swFn(c=>{for(const n of CUR.ifs)if(!c.no&&dyn(S.ifaces[n],n))return;EI((i,n)=>{if(c.no){i.ps.sticky=false;i.ps.macs=i.ps.macs.filter(m=>!m.sticky)}else{i.ps.sticky=true;R.ports[n].learned.filter(e=>e.secure&&!e.conf).forEach(e=>{e.conf=true;i.ps.macs.push({mac:e.mac,vlan:e.vlan,sticky:true})})}})})),A('mac','mac','48 bit mac address',[],swFn(c=>psMac(c,false)))]),
      N('maximum','Max secure addresses',[A('num','max','Maximum addresses',[],swFn(c=>{for(const n of CUR.ifs)if(!c.no&&dyn(S.ifaces[n],n))return;EI((i,n)=>{i.ps.max=c.no?1:c.a.max;if(i.ps.on)relearn(n)})}),{r:[1,4097]})],c=>{if(!c.no)return INC;EI(i=>{i.ps.max=1})}),
      N('violation','Security violation mode',['protect','restrict','shutdown'].map(v=>N(v,{protect:'Security violation protect mode',restrict:'Security violation restrict mode',shutdown:'Security violation shutdown mode'}[v],[],swFn(c=>{for(const n of CUR.ifs)if(!c.no&&dyn(S.ifaces[n],n))return;EI(i=>{i.ps.viol=c.no?'shutdown':v})}))),c=>{if(!c.no)return INC;EI(i=>{i.ps.viol='shutdown'})}),
      N('aging','Port-security aging commands',[N('time','Port-security aging time',[A('num','t','Aging time in minutes. Enter a value between 1 and 1440',[],()=>{},{r:[1,1440]})])])],
      swFn(c=>{for(const n of CUR.ifs)if(!c.no&&dyn(S.ifaces[n],n))return;EI((i,n)=>{i.ps.on=!c.no;relearn(n)})})),
    N('trunk','Set trunking characteristics of the interface',[
      N('allowed','Set allowed VLAN characteristics when interface is in trunking mode',[N('vlan','Set allowed VLANs when interface is in trunking mode',[A('vlist','vl','VLAN IDs of the allowed VLANs when this port is in trunking mode',[],trunkAllowed('set')),N('add','add VLANs to the current list',[A('vlist','vl','VLAN IDs of the allowed VLANs when this port is in trunking mode',[],trunkAllowed('add'))]),N('all','all VLANs',[],trunkAllowed('all')),N('except','all VLANs except the following',[A('vlist','vl','VLAN IDs of the VLANs that will not be allowed',[],trunkAllowed('except'))]),N('none','no VLANs',[],trunkAllowed('none')),N('remove','remove VLANs from the current list',[A('vlist','vl','VLAN IDs of disallowed VLANS when this port is in trunking mode',[],trunkAllowed('remove'))])],c=>{if(!c.no)return INC;trunkAllowed('all')(c)})]),
      N('native','Set trunking native characteristics when interface is in trunking mode',[N('vlan','Set native VLAN when interface is in trunking mode',[A('num','v','VLAN ID of the native VLAN when this port is in trunking mode',[],swFn(c=>EI((i,n)=>{i.native=c.no?1:c.a.v;relearn(n)})),{r:[1,4094]})],c=>{if(!c.no)return INC;EI(i=>{i.native=1})})]),
      N('encapsulation','Set trunking encapsulation when interface is in trunking mode',[N('dot1q','Interface uses only 802.1q trunking encapsulation when trunking',[],()=>{})],null,{hide:true})]),
    N('voice','Voice appliance attributes',[N('vlan','Vlan for voice traffic',[A('num','v','Vlan for voice traffic',[],swFn(c=>{const v=c.a.v;if(!c.no&&!V[v]&&S.vtpMode!=='client'){out('% Voice VLAN does not exist. Creating vlan '+v);mkVlan(v);saveVlans()}EI((i,n)=>{i.voice=c.no?null:v;relearn(n)})}),{r:[1,4094]}),N('none','Don\'t tell telephone about voice vlan',[],c=>EI(i=>{i.voice=null}))],c=>{if(!c.no)return INC;EI(i=>{i.voice=null})})])],
    c=>{EI((i,n)=>{const was=i.l3;i.l3=!!c.no;if(was!==i.l3){if(i.l3){i.ip=null}relink(n)}})}),
];
  if(po)return K.filter(x=>!['power','speed','duplex','channel-group','storm-control'].includes(x.k));return K}
function pfWarn(trunk){out('%Warning: portfast should only be enabled on ports connected to a single','    host. Connecting hubs, concentrators, switches, bridges, etc... to this','    interface  when portfast is enabled, can cause temporary bridging loops.','    Use with CAUTION','');
  for(const n of CUR.ifs)if(!trunk&&S.ifaces[n].mode!=='access')out('%Portfast has been configured on '+n+' but will only','    have effect when the interface is in a non-trunking mode.')}
function poeFn(m){return c=>{for(const n of CUR.ifs)if(kindOf(n)!=='gi')return{invAt:'power'};EI((i,n)=>{const before=i.poe;i.poe=c.no?'auto':m;i.poeMax=c.no?null:(c.a.mw||null);const r=R.ports[n];if(r.dev&&r.dev.type==='phone'&&(before==='never')!==(i.poe==='never'))relink(n)})}}
function psMac(c,sticky){for(const n of CUR.ifs)if(!c.no&&dyn(S.ifaces[n],n))return;EI((i,n)=>{i.ps.macs=i.ps.macs.filter(m=>m.mac!==c.a.mac);if(!c.no){if(i.ps.macs.length>=i.ps.max){out('Total secure mac-addresses on interface '+n+' has reached maximum limit.');return}i.ps.macs.push({mac:c.a.mac,vlan:i.access,sticky})}relearn(n)})}
function setMode(c,m){EI((i,n)=>{if(c.no)m='dynamic auto';if(i.ps.on&&m.startsWith('dynamic')){out('Command rejected: '+n+' is a dynamic port.');return}if(i.nonego&&m.startsWith('dynamic'))i.nonego=false;const before=operMode(n);i.mode=m;if(isUp(n)&&before!==operMode(n))relink(n,1800);else relearn(n)})}
function trunkAllowed(op){return swFn(c=>{EI((i,n)=>{let cur=allowedList(i);const all=Array.from({length:4094},(_,k)=>k+1);
  if(op==='all'||c.no&&op!=='add')i.allowed=null;else if(op==='none')i.allowed=[];else if(op==='set')i.allowed=c.a.vl;
  else if(op==='add'){cur=i.allowed===null?null:[...new Set([...i.allowed,...c.a.vl])].sort((a,b)=>a-b);i.allowed=cur}
  else if(op==='remove'){const base=i.allowed===null?all:i.allowed;i.allowed=base.filter(v=>!c.a.vl.includes(v))}
  else if(op==='except')i.allowed=all.filter(v=>!c.a.vl.includes(v));
  if(i.allowed&&i.allowed.length===4094)i.allowed=null;relearn(n)})})}
function sviKids(){return[N('description','Interface specific description',[A('line','txt','Up to 200 characters describing this interface',[],c=>EI(i=>{i.desc=c.no?'':c.a.txt.slice(0,200)}))],c=>{if(!c.no)return INC;EI(i=>{i.desc=''})}),END,EXIT,
  N('ip','Interface Internet Protocol config commands',[ACLGRP,mkIpAddr(false),N('helper-address','Specify a destination address for UDP broadcasts',[A('ip','h','IP destination address',[],c=>EI(i=>{i.helper=(i.helper||[]).filter(x=>x!==c.a.h);if(!c.no)i.helper.push(c.a.h)}))])]),
  N('shutdown','Shutdown the selected interface',[],shutFn)]}
function lineKids(){const L=fn=>c=>{CUR.lines.forEach(l=>fn(l,c));markDirty()};const TR=[];const tr=['all','none','ssh','telnet'].map(t=>N(t,{all:'All protocols',none:'No protocols',ssh:'TCP/IP SSH protocol',telnet:'TCP/IP Telnet protocol'}[t],TR,c=>{CUR.lines.forEach(l=>{l.transport=c.no?null:c.kw.filter(k=>['all','none','ssh','telnet'].includes(k))});markDirty()}));TR.push(...tr);
  return[N('access-class','Filter connections based on an IP access list',[A('word','acl','IP access list',[N('in','Filter incoming connections',[],L((l,c)=>{l.acl=c.no?null:c.a.acl})),N('out','Filter outgoing connections',[],()=>{})])]),END,
    N('exec-timeout','Set the EXEC timeout',[A('num','m','Timeout in minutes',[A('num','s','Timeout in seconds',[],L((l,c)=>{l.tmo=c.no?[10,0]:[c.a.m,c.a.s]}),{r:[0,2147483]})],L((l,c)=>{l.tmo=c.no?[10,0]:[c.a.m,0]}),{r:[0,35791]})],c=>{if(!c.no)return INC;CUR.lines.forEach(l=>l.tmo=[10,0])}),EXIT,
    N('logging','Modify message logging facilities',[N('synchronous','Synchronized message output',[],L((l,c)=>{l.sync=!c.no}))]),
    N('login','Enable password checking',[N('local','Local password checking',[],L((l,c)=>{l.login=c.no?null:'local'}))],L((l,c)=>{l.login=c.no?null:'login'})),
    N('password','Set a password',[N('0','Specifies an UNENCRYPTED password will follow',[A('line','pw','The UNENCRYPTED (cleartext) line password',[],L((l,c)=>{l.pw={p:c.a.pw,e:S.spe}}))]),N('7','Specifies a HIDDEN password will follow',[A('word','p7','The HIDDEN line password string',[],c=>{const p=dec7(c.a.p7);if(p==null){out('Invalid encrypted password: '+c.a.p7);return}CUR.lines.forEach(l=>l.pw={p,e:true});markDirty()})]),A('line','pw','The UNENCRYPTED (cleartext) line password',[],L((l,c)=>{l.pw=c.no?null:{p:c.a.pw,e:S.spe}}))],c=>{if(!c.no)return INC;CUR.lines.forEach(l=>l.pw=null);markDirty()}),
    N('privilege','Change privilege level for line',[N('level','Assign default privilege level for line',[A('num','lv','Default privilege level for line',[],L((l,c)=>{l.priv=c.no?null:c.a.lv}),{r:[0,15]})])]),
    N('stopbits','Set async line stop bits',[A('word','sb','Stop bits',[],()=>{})],null,{hide:true}),
    N('transport','Define transport protocols for line',[N('input','Define which protocols to use when connecting to the terminal server',tr,c=>{if(!c.no)return INC;CUR.lines.forEach(l=>l.transport=null);markDirty()}),N('output','Define which protocols to use for outgoing connections',tr.map(x=>N(x.k,x.h,[],()=>{})))])]}
function vlanKids(){const F=fn=>c=>{for(const v of CUR.vlans){if(fn(V[v],v,c)===false)return}vlanChanged()};
  return[END,EXIT,N('name','Ascii name of the VLAN',[A('word','nm','The ascii name for the VLAN',[],F((x,v,c)=>{if(v===1||RESV(v)){out('Default VLAN '+v+' may not have its name changed.');return false}x.name=c.no?'VLAN'+String(v).padStart(4,'0'):c.a.nm.slice(0,32)}))],c=>{if(!c.no)return INC;F((x,v)=>{if(v!==1&&!RESV(v))x.name='VLAN'+String(v).padStart(4,'0')})(c)}),
    N('shutdown','Shutdown VLAN switching',[],F((x,v,c)=>{if(v===1||RESV(v)){out('Default VLAN '+v+' may not be shutdown.');return false}x.shut=!c.no})),
    N('state','Operational state of the VLAN',[N('active','VLAN Active State',[],F((x)=>{x.state='active'})),N('suspend','VLAN Suspended State',[],F((x,v,c)=>{if(v===1||RESV(v)){out('Default VLAN '+v+' may not be suspended.');return false}x.state=c.no?'active':'suspend'}))])]}
function aclKids(ext){const name=()=>CUR.acl;const ent=e=>{if(e.err!=null)return e;addAcl(name(),ext?'extended':'standard',false,e)};
  const fn=ext?c=>{const e=extEntry(c.a.act,c.a.rest);if(e.err!=null)return{caretCol:c.text.indexOf(c.a.rest)+e.err};addAcl(name(),'extended',false,e,c.a.seq)}:c=>addAcl(name(),'standard',false,stdEntry(c),c.a.seq);
  const acts=ext?extNodes(fn):stdNodes(fn);
  return[A('num','seq','Sequence Number',acts,c=>{if(!c.no)return INC;const a=S.acls[name()];a.entries=a.entries.filter(e=>e.seq!==c.a.seq);markDirty()},{r:[1,2147483647]}),...acts,END,EXIT,
    N('remark','Access list entry comment',[A('line','rm','Comment up to 100 characters',[],c=>addAcl(name(),ext?'extended':'standard',false,{text:'remark '+c.a.rm,disp:'',remark:true}))])]}
let TREES={};
function buildTrees(){const cfg=cfgKids().sort((a,b)=>a.k.localeCompare(b.k));
  TREES.user=N('',null,execKids(false).sort((a,b)=>a.k.localeCompare(b.k)));
  TREES.priv=N('',null,execKids(true).sort((a,b)=>a.k.localeCompare(b.k)));
  TREES.cfg=withNo(cfg,cfg.filter(x=>!['do','end','exit','default'].includes(x.k)));
  const mk=K=>{K.sort((a,b)=>(a.k||'~').localeCompare(b.k||'~'));return withNo(K,K.filter(x=>!['end','exit'].includes(x.k)))};
  TREES.ifPhys=mk(ifPhysKids(false));TREES.ifPo=mk(ifPhysKids(true));TREES.ifSvi=mk(sviKids());TREES.ifLo=mk(sviKids());
  TREES.line=mk(lineKids());TREES.vlan=mk(vlanKids());TREES.acls=mk(aclKids(false));TREES.acle=mk(aclKids(true));
  ['ifPhys','ifPo','ifSvi','ifLo','line','vlan','acls','acle'].forEach(t=>TREES[t].c.unshift(N('do','To run exec commands in config mode',[A('line','x','Exec Command',[],()=>{})])))}
function caret(col){out(' '.repeat(Math.max(0,col))+'^',"% Invalid input detected at '^' marker.",'')}
function splitPipe(text,tree){const toks=tokenize(text);if(!toks.length)return{text,pipe:null};const w=walk(tree,toks.slice(0,1),text);if(w.err||!['show','dir','write'].includes(w.node.k))return{text,pipe:null};
  const k=text.indexOf('|');if(k<0)return{text,pipe:null};return{text:text.slice(0,k),pipe:text.slice(k+1),pipeOff:k+1}}
async function runLine(raw){
  if(!raw.trim()||/^\s*!/.test(raw))return;
  let off=0,text=raw,tree=treeFor(MODE),isDo=false;const exec=MODE==='user'||MODE==='priv';
  if(isCfg()){const m=/^(\s*do)(\s+|$)/i.exec(text);if(m){if(!m[2]&&!text.slice(m[0].length).trim()){out('% Incomplete command.','');return flush()}off=m[0].length;text=text.slice(off);tree=TREES.priv;isDo=true}}
  const sp=splitPipe(text,tree);let pipe=null;
  if(sp.pipe!=null){const pt=tokenize(sp.pipe);const pw=walk(PIPE_TREE,pt,sp.pipe);if(pw.err==='inv'){caret(R.promptLen+off+sp.pipeOff+pt[pw.idx].pos);return flush()}if(pw.err||!pw.node.f){out('% Incomplete command.','');return flush()}pipe={op:pw.ctx.a.op,re:pw.ctx.a.re}}
  text=sp.text;
  const toks=tokenize(text);let w=walk(tree,toks,text);
  if(w.err&&!exec&&!isDo&&MODE!=='cfg'){const t2=tokenize(text);const w2=walk(TREES.cfg,t2,text);if(!w2.err&&w2.node.f){MODE='cfg';CUR={};w=w2;}}
  if(w.err){if(w.err==='amb'){out('% Ambiguous command:  "'+raw.trim()+'"');return flush()}
    if(exec&&w.idx===0&&toks.length===1&&!isDo)return translate(toks[0].s);
    caret(R.promptLen+off+toks[w.idx].pos);return flush()}
  if(!w.node.f){out('% Incomplete command.','');return flush()}
  PIPE=pipe;let r;
  try{r=await w.node.f(w.ctx)}catch(e){console.error(e);out('% Simulator error: '+e.message)}
  if(r===INC)out('% Incomplete command.','');
  else if(r&&r.invAt){const p=w.ctx.path.find(x=>x.node.k===r.invAt||x.node.n===r.invAt);caret(R.promptLen+off+(p?w.toks[p.ti].pos:0))}
  else if(r&&r.caretCol!=null)caret(R.promptLen+off+r.caretCol);
  await flush();PIPE=null}
async function translate(word){if(isIp(word))return telnet({a:{host:word}});out('Translating "'+word+'"'+(S.lookup?'...domain server (255.255.255.255)':''));await flush();
  if(S.lookup){T.state='busy';await sleep(2800);out('')}out('% Unknown command or computer name, or unable to find computer address');await flush()}
function fmtCols(words){const L=[];let cur='';for(const w of words){const cell=rp(w,Math.max(w.length+2,0));if(cur.length+cell.length>78){L.push(cur.trimEnd());cur=''}cur+=cell}if(cur)L.push(cur.trimEnd());return L}
function helpFor(buf){let text=buf,tree=treeFor(MODE),off=0;
  if(isCfg()){const m=/^(\s*do)\s+/i.exec(text);if(m){off=m[0].length;text=text.slice(off);tree=TREES.priv}}
  const sp=splitPipe(text,tree);if(sp.pipe!=null){tree=PIPE_TREE;off+=sp.pipeOff;text=sp.pipe}
  const ends=text===''||/\s$/.test(text);const toks=tokenize(text);const partial=ends?null:toks.pop();
  const w=walk(tree,toks,text);
  if(w.err==='amb')return['% Ambiguous command:  "'+buf.trim()+'"'];
  if(w.err)return[' '.repeat(R.promptLen+off+toks[w.idx].pos)+'^',"% Invalid input detected at '^' marker.",''];
  const node=w.node;
  if(node.t==='line'&&toks.length)return['  <cr>  <cr>',''];
  if(partial){const pl=partial.s.toLowerCase();let ks=node.c.filter(c=>c.k!==undefined&&!c.hide&&c.k.toLowerCase().startsWith(pl)).map(c=>c.k);
    if(!ks.length){const ar=node.c.filter(c=>c.t&&AT[c.t].ok(partial.s,c));if(ar.length)return[...ar.map(a=>AT[a.t].lab(a)),''];return['% Unrecognized command']}
    return[...fmtCols(ks.sort()),'']}
  const rows=[];node.c.filter(c=>c.t).forEach(c=>rows.push([AT[c.t].lab(c),c.h]));
  node.c.filter(c=>c.k!==undefined&&!c.hide&&c.k!=='').sort((a,b)=>a.k.localeCompare(b.k)).forEach(c=>rows.push([c.k,c.h]));
  const noOnly=node.f&&/^\(?c\)?=>\s*\{?\s*if\(!c\.no\)return INC|^\(?c\)?=>\s*c\.no\?/.test(node.f.toString());
  if(node.f&&toks.length&&(!noOnly||w.ctx.no))rows.push(['<cr>','<cr>']);
  const isShow=tree!==PIPE_TREE&&w.ctx.kw[0]==='show';if(isShow&&node.f&&toks.length>1)rows.push(['|','Output modifiers']);
  if(!rows.length)return['% Unrecognized command'];const wd=Math.max(...rows.map(r=>r[0].length));
  return[...rows.map(r=>'  '+rp(r[0],wd)+'  '+r[1]),'']}
function completeFor(buf){if(!buf||/\s$/.test(buf))return null;let text=buf,tree=treeFor(MODE),pre='';
  if(isCfg()){const m=/^(\s*do\s+)/i.exec(text);if(m){pre=m[0];text=text.slice(pre.length);tree=TREES.priv}}
  const sp=splitPipe(text,tree);if(sp.pipe!=null){pre+=text.slice(0,sp.pipeOff);text=sp.pipe;tree=PIPE_TREE}
  const toks=tokenize(text);const last=toks.pop();const w=walk(tree,toks,text);if(w.err)return null;
  const ks=w.node.c.filter(c=>c.k!==undefined&&!c.hide&&c.k.toLowerCase().startsWith(last.s.toLowerCase()));
  const ex=ks.find(c=>c.k.toLowerCase()===last.s.toLowerCase());const pick=ex||(ks.length===1?ks[0]:null);
  if(!pick){const m=/^([a-z][a-z-]*?)(\d[\d\/]*)$/i.exec(last.s);if(m){const ik=w.node.c.filter(c=>c.ift&&c.k.toLowerCase().startsWith(m[1].toLowerCase()));if(ik.length===1)return pre+text.slice(0,last.pos)+ik[0].k+m[2]}return null}
  return pre+text.slice(0,last.pos)+pick.k+' '}
const SES={out:false,reboot:false,user:null};
async function bootSeq(first){MODE='boot';T.state='busy';
  const L=['','Initializing Hardware...','','System Bootstrap, Version 17.9.1r, RELEASE SOFTWARE (P)','Compiled Thu 12/01/2022 11:01:37.52 by rel','','Current image running: Primary Rommon Image','','Last reset cause: '+(first?'PowerOn':'SoftwareReload'),MODEL+' platform with 2097152 Kbytes of main memory','','boot: attempting to boot from [flash:packages.conf]','boot: reading file packages.conf'];
  for(const l of L){T.line(l);await sleep(70)}
  T.partial('');for(let k=0;k<44;k++){T.partial('#');await sleep(35)}T.endPartial();
  for(const l of ['','','              Restricted Rights Legend','',' (Legal notices omitted in this simulator.)','','Cisco IOS XE Software, Version '+VER,'Cisco IOS Software [Cupertino], Catalyst L3 Switch Software (CAT9K_LITE_IOSXE), Version '+VERS+', RELEASE SOFTWARE (fc3)','Technical Support: http://www.cisco.com/techsupport','Copyright (c) 1986-2023 by Cisco Systems, Inc.','Compiled Fri 20-Oct-23 10:44 by mcpre','','cisco '+MODEL+' (ARM64) processor with 600060K/3071K bytes of memory.','Processor board ID '+SERIAL,'48 Gigabit Ethernet interfaces','4 Ten Gigabit Ethernet interfaces','2048K bytes of non-volatile configuration memory.','2097152K bytes of physical memory.','1638400K bytes of Flash at flash:.','','Base Ethernet MAC Address          : '+BRIDGE,'Model Number                       : '+MODEL,'System Serial Number               : '+SERIAL,''])
  {T.line(l);await sleep(40)}
  const st=store.get(K_START),vd=store.get(K_VLAN);
  S=st&&st.S?restoreState(st.S):defaultState();
  const vr=restoreVlans(vd);V=vr||defaultVlans();if(!vr)store.set(K_VLAN,V);R.vlanDat=!!vr;const sv=st&&restoreVlans(st.vlans);if(sv)Object.assign(V,sv);
  R.boot=Date.now();R.st={};R.arp={};R.dirty=false;R.termLen=24;R.logbuf=[];if(!R.clockSet)R.clockOff=0;
  PORTS.forEach(n=>{const d=R.ports[n].dev;clearT(n);R.ports[n]=mkRun();R.ports[n].dev=d});
  sync(true);
  await sleep(300);T.line('');T.line('Press RETURN to get started!');T.line('');
  setTimeout(()=>{log('SYS',5,'RESTART','System restarted --');log('SYS',6,'BOOTTIME','Time taken to reboot after reload =  '+(first?194:183)+' seconds');PORTS.forEach(n=>{if(R.ports[n].dev)relink(n)})},600);
  return!st}
async function consoleLogin(){const c=S.lines.con;SES.user=null;
  if(S.bLogin)out(S.bLogin);
  if(c.login==='local'&&Object.keys(S.users).length){out('','User Access Verification','');await flush();
    for(let k=0;k<3;k++){const u=await T.readLine('Username: ');const p=await T.readLine('Password: ',{hidden:true});const x=S.users[u];
      if(x&&(x.secret?checkSecret(x.secret,p):x.pw&&x.pw.p===p)){SES.user=u;return x.priv!=null&&x.priv>=15?'priv':(c.priv!=null&&c.priv>=15?'priv':'user')}out('% Login invalid','');await flush()}
    return null}
  if(c.login==='login'&&c.pw){out('','User Access Verification','');await flush();
    for(let k=0;k<3;k++){const p=await T.readLine('Password: ',{hidden:true});if(p===c.pw.p)return c.priv!=null&&c.priv>=15?'priv':'user'}out('% Bad passwords');await flush();return null}
  return c.priv!=null&&c.priv>=15?'priv':'user'}
async function session(){
  await T.waitKey('',{enterOnly:true});if(SES.reboot)return;
  if(S.motd)out(S.motd);await flush();
  const m=await consoleLogin();if(!m){out('');await flush();return}
  if(S.bExec)out(S.bExec);await flush();
  MODE=m;SES.out=false;T.lastKey=Date.now();
  while(!SES.out&&!SES.reboot){const pr=prompt();R.promptLen=pr.length;const line=await T.readLine(pr,{cli:true});
    if(line==='\x00TMO'){out('');break}
    if(line==='\x1a'){if(isCfg()){endCfg()}continue}
    if(line.trim()){const h=isCfg()?R.hist.cfg:R.hist.exec;if(h[h.length-1]!==line)h.push(line);if(h.length>20)h.shift()}
    await runLine(line);T.state='idle'}
  if(SES.reboot)return;
  MODE='user';out('',S.hostname+' con0 is now available','','','','','','Press RETURN to get started.','');await flush()}
async function main(){let first=true;for(;;){SES.reboot=false;const noStart=await bootSeq(first);first=false;
    if(noStart){T.line('');T.line('         --- System Configuration Dialog ---');T.line('');
      const yn=await yesno('Would you like to enter the initial configuration dialog? [yes/no]: ');
      if(yn){out('','% Setup dialog is not simulated. Continuing to the CLI.')}out('','Press RETURN to get started!','');await flush()}
    while(!SES.reboot)await session()}}
setInterval(()=>{PORTS.forEach(n=>{if(isUp(n)){const r=R.ports[n];const i=Math.floor(Math.random()*3),o=1+Math.floor(Math.random()*4);r.cin+=i;r.cout+=o;r.bin+=i*84;r.bout+=o*92;if(Math.random()<0.2)r.bcast++}})},1000);
const $=s=>document.querySelector(s);
const T={queue:[],tail:'',state:'idle',buf:'',pos:0,prompt:'',opts:{},resolve:null,hi:-1,saved:'',pel:null,lastKey:Date.now(),lastAsk:'',
  init(){this.scr=$('#screen');this.lines=$('#lines');this.cur=$('#cur');this.kbd=$('#kbd');this.kbd.value='_';
    $('#term').addEventListener('mouseup',()=>{if(!window.getSelection().toString())this.focus()});
    this.kbd.addEventListener('keydown',e=>this.key(e));
    this.kbd.addEventListener('input',e=>this.input(e));
    this.kbd.addEventListener('paste',e=>{e.preventDefault();this.paste((e.clipboardData||window.clipboardData).getData('text'))});
    document.addEventListener('keydown',e=>{if(document.activeElement!==this.kbd&&!e.target.closest('button,input')&&!e.ctrlKey&&!e.metaKey&&e.key.length===1){this.focus()}});
    setInterval(()=>{if(this.state==='line'&&this.opts.cli&&MODE!=='boot'){const t=S.lines.con.tmo;const ms=(t[0]*60+t[1])*1000;if(ms>0&&Date.now()-this.lastKey>ms)this.finish('\x00TMO',this.prompt+this.buf)}},1000)},
  focus(){this.kbd.focus({preventScroll:true})},
  scroll(){this.scr.scrollTop=this.scr.scrollHeight},
  line(s){this.pel=null;const d=document.createElement('div');d.textContent=s;this.lines.appendChild(d);while(this.lines.childNodes.length>5000)this.lines.removeChild(this.lines.firstChild);this.scroll()},
  partial(s){if(!this.pel){this.pel=document.createElement('div');this.lines.appendChild(this.pel)}this.pel.textContent+=s;this.scroll()},
  endPartial(){this.pel=null},
  async page(L){if(R.termLen===0||L.length<=R.termLen-1||this.queue.length){L.forEach(l=>this.line(l));return}
    let i=0,n=R.termLen-1;while(i<L.length){L.slice(i,i+n).forEach(l=>this.line(l));i+=n;if(i>=L.length)break;const k=await this.waitKey(' --More-- ');if(k===' ')n=R.termLen-1;else if(k==='\r')n=1;else break}},
  readLine(prompt,opts={}){return new Promise(res=>{if(this.queue.length){const l=this.queue.shift();this.line(prompt+(opts.hidden?'':l));return res(l)}
    this.prompt=prompt;this.opts=opts;this.buf=this.tail;this.tail='';this.pos=this.buf.length;this.hi=-1;this.state='line';this.resolve=res;this.render()})},
  waitKey(text,opts={}){return new Promise(res=>{this.lastAsk=text;if(this.queue.length){const l=this.queue.shift();return res(opts.enterOnly?'\r':(l[0]||'\r'))}
    this.prompt=text;this.opts=opts;this.buf='';this.pos=0;this.state='key';this.resolve=res;this.render()})},
  finish(v,echo){const r=this.resolve;if(!r)return;this.resolve=null;this.state='idle';this.cur.textContent='';if(echo!==undefined)this.line(echo);r(v)},
  render(){const c=this.cur;c.textContent='';if(this.state!=='line'&&this.state!=='key'){this.scroll();return}
    const vis=this.state==='line'&&!this.opts.hidden?this.buf:'';const p=this.state==='line'&&!this.opts.hidden?this.pos:0;
    c.appendChild(document.createTextNode(this.prompt+vis.slice(0,p)));const k=document.createElement('span');k.className='cursor';k.textContent=vis[p]||' ';c.appendChild(k);c.appendChild(document.createTextNode(vis.slice(p+1)));this.scroll()},
  hist(){return isCfg()?R.hist.cfg:R.hist.exec},
  submit(){const v=this.buf;this.finish(v,this.prompt+(this.opts.hidden?'':v))},
  insert(s){if(this.state==='key'){if(this.opts.enterOnly)return;this.finish(s[0]);return}
    if(this.state!=='line'){return}
    for(const ch of s){if(ch==='?'&&this.opts.cli){this.line(this.prompt+this.buf+'?');helpFor(this.buf).forEach(l=>this.line(l));continue}
      this.buf=this.buf.slice(0,this.pos)+ch+this.buf.slice(this.pos);this.pos++}this.render()},
  input(e){const v=this.kbd.value;this.kbd.value='_';this.lastKey=Date.now();
    if(e.inputType==='deleteContentBackward'){this.back();return}if(e.inputType==='insertLineBreak'){this.enter();return}
    const t=v.replace(/^_/,'').replace(/_$/,'');if(t)this.insert(t.replace(/\n/g,''))},
  back(){if(this.state==='line'&&this.pos>0){this.buf=this.buf.slice(0,this.pos-1)+this.buf.slice(this.pos);this.pos--;this.render()}},
  enter(){if(this.state==='line')this.submit();else if(this.state==='key')this.finish('\r')},
  paste(text){text=text.replace(/\r\n?/g,'\n');const parts=text.split('\n');
    if(this.state==='line'&&parts.length===1){this.insert(parts[0].replace(/\?/g,'?'));return}
    if(this.state==='line'){this.buf=this.buf.slice(0,this.pos)+parts[0]+this.buf.slice(this.pos);const last=parts.pop();this.queue.push(...parts.slice(1));this.tail=last;this.submit();return}
    const last=parts.pop();this.queue.push(...parts);this.tail=last},
  key(e){this.lastKey=Date.now();const k=e.key;
    if(e.metaKey)return;
    if(e.ctrlKey){const c=k.toLowerCase();if(c==='v')return;if(c==='c'&&window.getSelection().toString())return;e.preventDefault();
      if(this.state==='key'){if(c==='c'||c==='z')this.finish('q');return}
      if(this.state==='busy'&&(c==='c'||(e.shiftKey&&k==='^')))return;
      if(this.state!=='line')return;
      const H={a:()=>this.pos=0,e:()=>this.pos=this.buf.length,b:()=>this.pos=Math.max(0,this.pos-1),f:()=>this.pos=Math.min(this.buf.length,this.pos+1),
        u:()=>{this.buf=this.buf.slice(this.pos);this.pos=0},k:()=>{this.buf=this.buf.slice(0,this.pos)},d:()=>{this.buf=this.buf.slice(0,this.pos)+this.buf.slice(this.pos+1)},
        w:()=>{const l=this.buf.slice(0,this.pos).replace(/\S+\s*$/,'');this.buf=l+this.buf.slice(this.pos);this.pos=l.length},p:()=>this.histMove(-1),n:()=>this.histMove(1),
        z:()=>{if(this.opts.cli){this.finish('\x1a',this.prompt+this.buf+'^Z')}},c:()=>{if(this.opts.cli){if(isCfg())this.finish('\x1a',this.prompt+this.buf+'^C');else this.finish('',this.prompt+this.buf+'^C')}else this.finish('',this.prompt)},
        l:()=>{this.lines.textContent=''}};
      if(H[c]){H[c]();this.render()}return}
    switch(k){
      case'Enter':e.preventDefault();this.enter();return;
      case'Backspace':e.preventDefault();this.back();return;
      case'Delete':e.preventDefault();if(this.state==='line'){this.buf=this.buf.slice(0,this.pos)+this.buf.slice(this.pos+1);this.render()}return;
      case'ArrowLeft':e.preventDefault();if(this.state==='line'){this.pos=Math.max(0,this.pos-1);this.render()}return;
      case'ArrowRight':e.preventDefault();if(this.state==='line'){this.pos=Math.min(this.buf.length,this.pos+1);this.render()}return;
      case'Home':e.preventDefault();this.pos=0;this.render();return;case'End':e.preventDefault();this.pos=this.buf.length;this.render();return;
      case'ArrowUp':e.preventDefault();this.histMove(-1);return;case'ArrowDown':e.preventDefault();this.histMove(1);return;
      case'Tab':e.preventDefault();if(this.state==='line'&&this.opts.cli){const r=completeFor(this.buf);if(r!==null){this.buf=r;this.pos=r.length;this.render()}}return;
      case' ':if(this.state==='key'){e.preventDefault();this.finish(' ')}return;
      case'Escape':if(this.state==='key'){e.preventDefault();this.finish('q')}return}},
  histMove(d){if(this.state!=='line'||!this.opts.cli)return;const h=this.hist();if(!h.length)return;
    if(this.hi===-1){if(d>0)return;this.saved=this.buf;this.hi=h.length-1}else{this.hi+=d;if(this.hi<0)this.hi=0;if(this.hi>=h.length){this.hi=-1;this.buf=this.saved;this.pos=this.buf.length;this.render();return}}
    this.buf=h[this.hi];this.pos=this.buf.length;this.render()}
};
onLog=l=>{T.line(l)};
const APP_VERSION='1.0.0';
const I18N={
  en:{tabConsole:'Console',tabPorts:'Ports',tabSettings:'Settings',tabAbout:'About',model:'Model',hostname:'Hostname',software:'Software',uptime:'Uptime',portsUp:'Ports up',config:'Config',saved:'Saved',unsaved:'Unsaved changes',booting:'Booting',reset:'Reset',
    resetTitle:'Reset the switch?',resetBody:'The saved config and VLANs are erased and the switch restarts.',cancel:'Cancel',lgFwd:'Forwarding',lgLrn:'Listening or learning',lgErr:'Err-disabled',plugAll:'Connect PCs to 1-24',unplugAll:'Unplug all',portsHint:'Click a port to plug or unplug a device.',
    language:'Language',languageSub:'Interface language',theme:'Theme',themeSub:'Follows Windows by default',light:'Light',system:'System',dark:'Dark',textSize:'Console text size',textSizeSub:'Size of the console font',aboutLine:'Cisco Catalyst C9200L-48P-4X simulator',
    offline:"Couldn't reach Catalab. Restart it to keep your changes.",status:'Status',mode:'Mode',stp:'STP',device:'Device',mac:'MAC',macs:'MACs',hostIp:'Host IP',poe:'PoE',routed:'routed',trunk:'trunk',access:'access',voice:'voice',
    fwd:'forwarding',lrn:'learning',blk:'blocking',lis:'listening',phone:'IP phone',sw:'switch',powered:'6.3 W granted',nopower:'no power',cPc:'PC',cPhone:'IP phone',cSwitch:'Switch',cServer:'Server',addHost:'Add host behind hub',unplug:'Unplug'},
  fr:{tabConsole:'Console',tabPorts:'Ports',tabSettings:'Paramètres',tabAbout:'À propos',model:'Modèle',hostname:"Nom d'hôte",software:'Logiciel',uptime:'Allumé depuis',portsUp:'Ports actifs',config:'Config',saved:'Enregistrée',unsaved:'Non enregistrée',booting:'Démarrage',reset:'Réinitialiser',
    resetTitle:'Réinitialiser le switch ?',resetBody:'La config enregistrée et les VLAN sont effacés, puis le switch redémarre.',cancel:'Annuler',lgFwd:'Transmet',lgLrn:'Écoute ou apprentissage',lgErr:'Err-disabled',plugAll:'Brancher des PC sur 1 à 24',unplugAll:'Tout débrancher',portsHint:'Clique sur un port pour brancher ou débrancher un appareil.',
    language:'Langue',languageSub:"Langue de l'interface",theme:'Thème',themeSub:'Suit Windows par défaut',light:'Clair',system:'Système',dark:'Sombre',textSize:'Taille du texte de la console',textSizeSub:'Taille de la police de la console',aboutLine:'Simulateur de Cisco Catalyst C9200L-48P-4X',
    offline:'Catalab injoignable. Relance-le pour garder tes changements.',status:'État',mode:'Mode',stp:'STP',device:'Appareil',mac:'MAC',macs:'MAC',hostIp:"IP de l'hôte",poe:'PoE',routed:'routé',trunk:'trunk',access:'accès',voice:'voix',
    fwd:'transmet',lrn:'apprentissage',blk:'bloqué',lis:'écoute',phone:'téléphone IP',sw:'switch',powered:'6,3 W fournis',nopower:'pas alimenté',cPc:'PC',cPhone:'Téléphone IP',cSwitch:'Switch',cServer:'Serveur',addHost:'Ajouter un hôte (hub)',unplug:'Débrancher'}};
const SET={lang:'en',theme:'system',size:'14'};
const tr=k=>(I18N[SET.lang]||I18N.en)[k]||I18N.en[k]||k;
const API={on:false,
  async load(){try{if(location.hostname!=='localhost')throw 0;const r=await fetch('/api/state',{cache:'no-store'});if(!r.ok)throw 0;const j=await r.json();this.on=true;return j}catch(e){try{return JSON.parse(localStorage.getItem('catalab.state')||'null')}catch(x){return null}}},
  post(path,body,type){if(!this.on)return;fetch(path,{method:'POST',headers:{'Content-Type':type||'application/json'},body}).then(r=>{if(!r.ok)throw 0}).catch(()=>toast(tr('offline')))},
  local(){try{localStorage.setItem('catalab.state',JSON.stringify({settings:SET,nvram:NV}))}catch(e){}}};
saveNv=()=>{if(API.on)API.post('/api/nvram',JSON.stringify(NV));else API.local()};
function saveSettings(){try{localStorage.setItem('catalab.theme',JSON.stringify(SET.theme))}catch(e){}if(API.on)API.post('/api/settings',JSON.stringify(SET));else API.local()}
const LOGQ=[];
function appLog(l){LOGQ.push(l)}
setInterval(()=>{if(!LOGQ.length||!API.on)return;API.post('/api/log',LOGQ.splice(0).join('\n'),'text/plain; charset=utf-8')},2000);
setInterval(()=>{if(API.on)API.post('/api/ping','{}')},15000);
document.addEventListener('visibilitychange',()=>{if(API.on&&!document.hidden)API.post('/api/ping','{}')});
window.addEventListener('pagehide',()=>{if(!API.on)return;if(LOGQ.length)navigator.sendBeacon('/api/log',new Blob([LOGQ.splice(0).join('\n')],{type:'text/plain'}));navigator.sendBeacon('/api/bye','{}')});
window.addEventListener('error',e=>appLog('App: '+(e.message||'error')));
onLog=l=>{T.line(l);appLog(l)};
let toastT=null;
function toast(msg){const t=$('#toast');$('#toast-t').textContent=msg;t.hidden=false;clearTimeout(toastT);toastT=setTimeout(()=>{t.hidden=true},4000)}
function applyLang(){document.documentElement.lang=SET.lang;document.querySelectorAll('[data-t]').forEach(e=>{e.textContent=tr(e.dataset.t)});refreshInfo();if(POP)fillPop()}
function applyTheme(){if(SET.theme==='system')delete document.documentElement.dataset.theme;else document.documentElement.dataset.theme=SET.theme}
function applySize(){document.documentElement.style.setProperty('--term-size',SET.size+'px')}
function segs(){[['#seg-lang','lang'],['#seg-theme','theme'],['#seg-size','size']].forEach(([id,k])=>document.querySelectorAll(id+' button').forEach(b=>b.classList.toggle('on',b.dataset.v===SET[k])))}
function upStr(ms){const m=Math.floor(ms/60000),h=Math.floor(m/60),d=Math.floor(h/24);if(d)return d+(SET.lang==='fr'?' j ':' d ')+(h%24)+' h';if(h)return h+' h '+z2(m%60);return m+' min'}
function refreshInfo(){const boot=MODE==='boot';$('#i-host').textContent=S.hostname;$('#i-up').textContent=boot?tr('booting'):upStr(Date.now()-R.boot);
  $('#i-ports').textContent=PORTS.filter(n=>isUp(n)).length+' / '+PORTS.length;
  const dirty=R.dirty||!NV.startup;$('#i-cfg-t').textContent=dirty?tr('unsaved'):tr('saved');$('#i-cfg .dot').classList.toggle('warn',dirty)}
setInterval(refreshInfo,1000);
function showTab(name){document.querySelectorAll('.tab').forEach(t=>{const on=t.dataset.tab===name;t.classList.toggle('active',on);t.setAttribute('aria-selected',on)});document.querySelectorAll('.view').forEach(v=>v.classList.toggle('active',v.id==='view-'+name));closePop();if(name==='console')setTimeout(()=>{T.scroll();T.focus()},0)}
let POP=null;
function buildPanel(){const g=$('#ports');g.textContent='';
  for(let b=0;b<4;b++){const blk=document.createElement('div');blk.className='blk';for(let row=0;row<2;row++)for(let col=0;col<6;col++){const num=b*12+col*2+row+1;blk.appendChild(portEl('GigabitEthernet1/0/'+num,num,row===0))}g.appendChild(blk)}
  const u=$('#uplinks');u.textContent='';for(let row=0;row<2;row++)for(let col=0;col<2;col++){const num=col*2+row+1;u.appendChild(portEl('TenGigabitEthernet1/1/'+num,num,row===0,true))}
  document.addEventListener('click',e=>{if(POP&&!e.target.closest('.pop')&&!e.target.closest('.port'))closePop()});
  window.addEventListener('resize',closePop);const wrap=$('.chassis-wrap'),ch=$('.chassis');const fit=()=>{ch.style.zoom='';const w=wrap.clientWidth-4,cw=ch.offsetWidth;ch.style.zoom=cw>w&&w>0?String(w/cw):''};new ResizeObserver(fit).observe(wrap)}
function portEl(n,num,top,sfp){const p=document.createElement('button');p.className='port'+(top?' top':' bot')+(sfp?' sfp':'');p.dataset.n=n;p.setAttribute('aria-label',n);
  const led=document.createElement('i');led.className='led';const j=document.createElement('span');j.className='jack';const l=document.createElement('b');l.className='num';l.textContent=num;
  if(top)p.append(l,led,j);else p.append(j,led,l);p.addEventListener('click',e=>{e.stopPropagation();openPop(n,p)});return p}
function ledState(n){const i=S.ifaces[n],r=R.ports[n];if(!i)return'off';if(r.errdis&&!i.shut)return'err';if(i.shut||!r.linked)return'off';return r.stp!=='FWD'?'amber':'green'}
onPanel=()=>{document.querySelectorAll('.port').forEach(p=>{const n=p.dataset.n,r=R.ports[n];p.dataset.led=ledState(n);p.classList.toggle('plugged',!!r.dev);p.classList.toggle('poe',!!r.powered);p.title=sh(n)+'  '+(S.ifaces[n]?statusStr(n):'')+(r.dev?'  '+r.dev.name:'')});refreshInfo();if(POP)fillPop()};
function openPop(n,el){closePop();const d=document.createElement('div');d.className='pop';document.body.appendChild(d);POP={n,el,d};fillPop();
  const r=el.getBoundingClientRect(),w=d.offsetWidth,h=d.offsetHeight;let x=r.left+r.width/2-w/2;x=Math.max(12,Math.min(x,window.innerWidth-w-12));let y=r.bottom+8;if(y+h>window.innerHeight-12)y=Math.max(12,r.top-h-8);d.style.left=(x+window.scrollX)+'px';d.style.top=(y+window.scrollY)+'px'}
function closePop(){if(POP){POP.d.remove();POP=null}}
function fillPop(){const{n,d}=POP;const r=R.ports[n],i=S.ifaces[n];d.textContent='';
  const h=document.createElement('div');h.className='ph';h.textContent=n;d.appendChild(h);
  const row=(k,v)=>{const x=document.createElement('div');x.className='pr';const a=document.createElement('span');a.textContent=k;const b=document.createElement('span');b.textContent=v;x.append(a,b);d.appendChild(x)};
  row(tr('status'),statusStr(n)+(r.errdis&&!i.shut?' ('+r.errdis+')':''));
  row(tr('mode'),i.l3?tr('routed'):operMode(n)==='trunk'&&isUp(n)?tr('trunk'):tr('access')+' · VLAN '+i.access+(i.voice?' · '+tr('voice')+' '+i.voice:''));
  if(isUp(n))row(tr('stp'),tr({FWD:'fwd',LRN:'lrn',BLK:'blk',LIS:'lis'}[r.stp]));
  if(r.dev){row(tr('device'),r.dev.name+(r.dev.type==='phone'?' ('+tr('phone')+')':r.dev.type==='switch'?' ('+tr('sw')+')':''));row(r.dev.macs.length>1?tr('macs'):tr('mac'),r.dev.macs.join('\n'));const ip=hostIp(n);if(ip)row(tr('hostIp'),ip);if(r.dev.type==='phone')row(tr('poe'),r.powered?tr('powered'):tr('nopower'))}
  const acts=document.createElement('div');acts.className='pa';
  const btn=(t,f,cls)=>{const b=document.createElement('button');b.className='btn'+(cls?' '+cls:'');b.textContent=t;b.addEventListener('click',e=>{e.stopPropagation();f();fillPop()});acts.appendChild(b)};
  if(!r.dev){if(kindOf(n)==='te'){btn(tr('cSwitch'),()=>plug(n,'switch'));btn(tr('cServer'),()=>plug(n,'server'))}else{btn(tr('cPc'),()=>plug(n,'pc'));btn(tr('cPhone'),()=>plug(n,'phone'));btn(tr('cSwitch'),()=>plug(n,'switch'))}}
  else{if(r.dev.type==='pc'||r.dev.type==='server')btn(tr('addHost'),()=>addHost(n));btn(tr('unplug'),()=>unplug(n),'danger')}
  d.appendChild(acts)}
function openDlg(){$('#dlg').hidden=false;$('#dlg-no').focus()}
function closeDlg(){$('#dlg').hidden=true;T.focus()}
function factoryReset(){closeDlg();appLog('App: factory reset');NV.startup=null;NV.vlandat=null;saveNv();R.clockSet=false;R.clockOff=0;R.hist={exec:[],cfg:[]};T.lines.textContent='';T.queue=[];T.tail='';SES.reboot=true;if(T.resolve)T.finish('\x00TMO');showTab('console')}
window.addEventListener('DOMContentLoaded',async()=>{
  const st=clean(await API.load());if(st&&typeof st==='object'){const g=st.settings||{};if(['en','fr'].includes(g.lang))SET.lang=g.lang;if(['light','system','dark'].includes(g.theme))SET.theme=g.theme;if(['13','14','16'].includes(g.size))SET.size=g.size;const nv=st.nvram;if(nv&&typeof nv==='object'){NV.startup=nv.startup&&typeof nv.startup==='object'&&typeof nv.startup.text==='string'?nv.startup:null;NV.vlandat=nv.vlandat&&typeof nv.vlandat==='object'?nv.vlandat:null}}
  applyTheme();applySize();buildTrees();T.init();buildPanel();applyLang();segs();onPanel();
  document.querySelectorAll('.tab').forEach(t=>t.addEventListener('click',()=>showTab(t.dataset.tab)));
  [['#seg-lang','lang',applyLang],['#seg-theme','theme',applyTheme],['#seg-size','size',applySize]].forEach(([id,k,fn])=>document.querySelectorAll(id+' button').forEach(b=>b.addEventListener('click',()=>{SET[k]=b.dataset.v;fn();segs();saveSettings()})));
  $('#reset').addEventListener('click',openDlg);$('#dlg-no').addEventListener('click',closeDlg);$('#dlg-yes').addEventListener('click',factoryReset);
  $('#dlg').addEventListener('click',e=>{if(e.target.id==='dlg')closeDlg()});
  document.addEventListener('keydown',e=>{if(e.key==='Escape'&&!$('#dlg').hidden){e.preventDefault();closeDlg()}},true);
  $('#plugall').addEventListener('click',()=>PORTS.slice(0,24).forEach(n=>{if(!R.ports[n].dev)plug(n,'pc')}));
  $('#unplugall').addEventListener('click',()=>PORTS.forEach(unplug));
  appLog('App: window opened, version '+APP_VERSION);if(API.on)API.post('/api/ping','{}');
  T.focus();main()});
