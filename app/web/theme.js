try{const t=JSON.parse(localStorage.getItem('catalab.theme')||'null');if(t==='light'||t==='dark')document.documentElement.dataset.theme=t}catch(e){}
