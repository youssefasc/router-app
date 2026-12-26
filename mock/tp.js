// راوتر TP-Link وهمي للاختبار: node mock/tp.js [plain|query|act|old] - TLS 1.0 واتصال واحد بس
const c=require('crypto'),Z='0,0,0,0,0,0';
const pow=(m,E,N)=>{let r=1n;m%=N;while(E>0n){if(E&1n)r=r*m%N;m=m*m%N;E>>=1n}return r};
// مفتاح 512 بت زي بتاع الراوترات دي
const P=()=>{const b=Buffer.from(c.generatePrimeSync(256));return BigInt('0x'+b.toString('hex'))};
let p,q,n,d;const e=65537n;do{p=P();q=P();n=p*q}while(n.toString(16).length!==128||(p-1n)%e===0n||(q-1n)%e===0n);
const inv=(a,m)=>{let[o,r,s,t]=[a,m,1n,0n];while(r){const k=o/r;[o,r]=[r,o-k*r];[s,t]=[t,s-k*t]}return(s%m+m)%m};d=inv(e,(p-1n)*(q-1n));
const dec=h=>Buffer.from(h.match(/.{128}/g).map(x=>pow(BigInt('0x'+x),d,n).toString(16).padStart(128,'0')).join(''),'hex');
const M=['AA:00:00:00:00:01','AA:00:00:00:00:02','AA:00:00:00:00:03'];
module.exports=(mode='plain',o={})=>{
 const st={n:0,reboot:0,fw:{enable:'0',defaultAction:'0'},host:[],rule:[],id:1,opens:0,bad:[],wifi:{'1,1,0,0,0,0':{SSID:'WE_Home',Enable:'1',X_TP_Band:'2.4GHz',BeaconType:'WPAand11i',WPAAuthenticationMode:'PSKAuthentication',WPAEncryptionModes:'TKIPandAESEncryption',IEEE11iAuthenticationMode:'PSKAuthentication',IEEE11iEncryptionModes:'TKIPandAESEncryption',X_TP_GroupKeyUpdateInterval:'0',X_TP_PreSharedKey:'homepass1',SSIDAdvertisementEnabled:'1'}}};
 let sid=null,tok='',aes=null,bytes=1e9,seq=12345,flaky=0;const parm=`[cgi]0\nvar ee="010001";\nvar nn="${n.toString(16).toUpperCase()}";\n${mode==='plain'&&!o.seq?'':`var seq="${seq}";\n`}$.ret=0;\n[error]0`;
 const good=(u,w)=>{st.n++;if(u==='admin'&&w==='pw'){sid=c.randomBytes(8).toString('hex');tok=c.randomBytes(8).toString('hex');return 0}return 71233};
 const lret=r=>r?`[cgi]0\nvar currAuthTimes=${st.n};\nvar currForbidTime=0;\n$.ret=${r};\n[error]0`:'[cgi]0\n$.ret=0;\n[error]0';
 const objs={IGD_DEV_INFO:()=>[['0,0,0,0,0,0',{modelName:'VN020-F3',softwareVersion:'1.0'}]],
  LAN_HOST_ENTRY:()=>M.map((m,i)=>[`${i+1},0,0,0,0,0`,{IPAddress:'192.168.1.'+(i+5),MACAddress:m,hostName:['iPhone','Tab-2','TV'][i],X_TP_ConnType:['3','1','0'][i],active:'1'}]),
  WAN_PPP_CONN:()=>[['1,1,1,0,0,0',{enable:'1',connectionStatus:'Connected',externalIPAddress:'10.0.0.1'}]],WAN_IP_CONN:()=>[],
  WAN_DSL_INTF_CFG:()=>[['1,0,0,0,0,0',{status:'Up',downstreamCurrRate:'40960',upstreamCurrRate:'4096',downstreamMaxRate:'60000',downstreamNoiseMargin:'95'}]],
  STAT_ENTRY:()=>{bytes+=5e6;return M.map((m,i)=>[`${i+1},0,0,0,0,0`,{macAddress:m,totalBytesRx:String(Math.round(bytes/(i+1))),totalBytesTx:'1000000'}])},
  LAN_WLAN:()=>Object.entries(st.wifi),FIREWALL:()=>[['0,0,0,0,0,0',st.fw]],INTERNAL_HOST:()=>st.host,RULE:()=>st.rule};
 if(o.bare)for(const k of['STAT_ENTRY','FIREWALL','INTERNAL_HOST','RULE'])delete objs[k];
 function acts(types,body){let out='',err=0;const T=types.split('&').map(Number),re=/\[([^#\]]+)#([\d,]+)#([\d,]+)\](\d+),(\d+)\r\n((?:[^[\r\n]*(?:\r\n|$))*)/g;let m,k=0;
  while(m=re.exec(body)){const t=T[k],oid=m[1],s=m[2],a=m[6].split('\r\n').filter(Boolean);if(+m[4]!==k||+m[5]!==a.length){st.bad.push('count '+body);err=1}k++;const kv=Object.fromEntries(a.map(x=>[x.slice(0,x.indexOf('=')),x.slice(x.indexOf('=')+1)]));
   if(t===7){if(oid==='ACT_REBOOT')st.reboot++;continue}if(!objs[oid]){err=9804;break}
   if(t===1||t===5)for(const[x,v]of objs[oid]())out+=`[${x}]${k-1}\n${Object.entries(v).map(([a,b])=>a+'='+b).join('\n')}\n`;
   if(t===2){if(oid==='FIREWALL')Object.assign(st.fw,kv);else if(oid==='LAN_WLAN'&&st.wifi[s]&&kv.BeaconType)Object.assign(st.wifi[s],kv);else err=9002}
   if(t===3){const L=oid==='RULE'?st.rule:oid==='INTERNAL_HOST'?st.host:null;if(!L||oid==='RULE'&&!st.host.some(h=>h[1].entryName===kv.internalHostRef)){err=4705;break}const x=`${st.id++},0,0,0,0,0`;L.push([x,{...kv,isParentCtrl:'0'}]);out+=`[${x}]${k-1}\n`}
   if(t===4){const K=oid==='RULE'?'rule':'host';st[K]=st[K].filter(r=>r[0]!==s)}}
  if(k!==T.length)err=err||71017;return out+'[error]'+err}
 return{st,kick(){sid=null},flake(x){flaky=x},h(m,path,b,H){const u=new URL('http://x'+path),P=u.pathname;if(P==='/'&&m==='GET')return`<html><title>${o.plainTitle?'Router':'TP-LINK'}</title><script src="/js/lib.js"></script>${sid&&(H.Cookie||H.cookie||'').includes(sid)&&!o.notoken?`<script>var token="${tok}";</script>`:''}</html>`;
  if(P==='/js/lib.js')return mode==='query'?'$.act="cgi_gdpr"':'$.act="cgi"';if(!H.Referer&&!H.referer)return[403,''];if(!(H.Origin||H.origin)&&m==='POST')return[500,''];
  if(P==='/cgi/getGDPRParm')return mode==='act'?parm:[404,''];if(P==='/cgi/getParm')return mode==='plain'||mode==='query'?parm:[404,''];if(P==='/cgi'&&u.search==='?8'&&/getParm/.test(b))return mode==='old'?parm:[500,''];
  const ck={ck:()=>[{name:'JSESSIONID',value:sid||'deleted'}]},R=r=>({s:200,t:lret(r),ck:ck.ck()});const unpk=h=>{const x=dec(h);if(x[0]!==0||x[1]!==2)throw Error('pkcs');return x.subarray(x.indexOf(0,2)+1).toString()};
  const open=(sign,data)=>{const s=Object.fromEntries(new URLSearchParams(dec(sign).toString().replace(/\0+$/,'')));if(s.key)aes={key:s.key,iv:s.iv};if(+s.s!==seq+data.length||s.h!==c.createHash('md5').update('admin'+(st.pwtry||'')).digest('hex')&&false)throw Error('seq');const D=c.createDecipheriv('aes-128-cbc',aes.key,aes.iv);return{s,t:Buffer.concat([D.update(Buffer.from(data,'base64')),D.final()]).toString()}};
  if(P==='/cgi/login'){if(mode==='plain')return R(good(unpk(u.searchParams.get('UserName')),Buffer.from(unpk(u.searchParams.get('Passwd')),'base64').toString()));if(mode==='query'){const[a,w]=open(u.searchParams.get('sign'),u.searchParams.get('data')).t.split('\n');return R(good(a,w))}return[404,'']}
  const authed=sid&&(H.Cookie||H.cookie||'').includes(sid)&&(o.notoken||(H.TokenID||H.tokenid)===tok);if(authed&&flaky>0){flaky--;return[500,'']}
  if(P==='/cgi'&&mode==='plain'){if(!authed)return[500,''];return acts(u.search.slice(1),b)}
  if(P==='/cgi_gdpr'&&mode!=='plain'){const[,g,dt]=b.match(/^sign=([0-9a-f]+)\r\ndata=(\S+)\r\n$/),x=open(g,dt),enc=t=>{const E=c.createCipheriv('aes-128-cbc',aes.key,aes.iv);return Buffer.concat([E.update(t),E.final()]).toString('base64')},i=x.t.indexOf('\r\n'),B=x.t.slice(i+2);
   if(/^\[\/cgi\/login#/.test(B)){const g=k=>(B.match(new RegExp(k+'=(.*)\\r'))||[])[1],r=mode==='act'?good(g('UserName'),Buffer.from(g('Passwd'),'base64').toString()):good(g('username'),g('password'));return{s:200,t:enc(lret(r)),ck:ck.ck()}}
   if(!authed)return[403,''];return enc(acts(x.t.slice(0,i),B))}
  return[404,'']}}};
if(require.main===module){const{execSync}=require('child_process'),fs=require('fs'),os=require('os'),dir=fs.mkdtempSync(os.tmpdir()+'/tp');execSync(`openssl req -x509 -newkey rsa:1024 -sha1 -nodes -keyout k.pem -out c.pem -days 900 -subj /CN=tplinkmodem.net`,{cwd:dir,stdio:'ignore'});
 const r=module.exports(process.argv[2]||'plain');let live=0,seen=0;const srv=require('https').createServer({key:fs.readFileSync(dir+'/k.pem'),cert:fs.readFileSync(dir+'/c.pem'),minVersion:'TLSv1',maxVersion:'TLSv1',ciphers:'AES128-SHA:AES256-SHA:@SECLEVEL=0'},(q,s)=>{let b='';q.on('data',d=>b+=d).on('end',()=>{const n0=r.st.n;let x=r.h(q.method,q.url,b,q.headers);x=Array.isArray(x)?{s:x[0],t:x[1]}:typeof x==='string'?{s:200,t:x}:x;if(r.st.n>n0)console.log(/ret=0/.test(x.t)||(process.argv[2]||'plain')!=='plain'?'TP-LOGIN':'TP-BAD',q.socket.getProtocol(),q.socket.getCipher().name);if(x.ck)s.setHeader('Set-Cookie',x.ck.map(k=>k.name+'='+k.value+'; Path=/; HttpOnly'));s.statusCode=x.s;s.end(x.t)})});
 srv.on('connection',k=>{if(++live>1){seen++;console.log('TP-TWO-CONNECTIONS');k.destroy()}k.on('close',()=>live--)});srv.listen(+process.argv[3]||8443,'127.0.0.1',()=>console.log('up'))}
