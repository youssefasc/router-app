// راوتر وهمي للاختبار بس
const c=require('crypto'),http=require('http');
const sha=s=>c.createHash('sha256').update(s).digest('hex').toUpperCase();
// ---- راوتر وهمي ----
const rsa=c.generateKeyPairSync('rsa',{modulusLength:2048});let key=null,sid=null,logins=0;const log=[];let mode={};
const enc=s=>{const iv=c.randomBytes(12),e=c.createCipheriv('aes-256-gcm',key,iv),o=Buffer.concat([e.update(s,'utf8'),e.final()]);return Buffer.concat([iv,e.getAuthTag(),o]).toString('base64')};
const dec=s=>{const b=Buffer.from(s,'base64'),d=c.createDecipheriv('aes-256-gcm',key,b.subarray(0,12));d.setAuthTag(b.subarray(12,28));return Buffer.concat([d.update(b.subarray(28)),d.final()]).toString()};
const h16=s=>[...Buffer.from(s,'utf16le').swap16()].map(x=>x.toString(16).padStart(2,'0')).join('').toUpperCase();
const G=1073741824,aps={};for(const[n,s,k,d]of[['main_2g','Home WiFi','home-pass-1','0'],['main_5g','Home WiFi','home-pass-1','0'],['guest_2g','Guests','guest-pass','1'],['guest_5g','Guests','guest-pass','1']])aps[n]={ssid:s,key:k,disabled:d,encryption:'sae-mixed',hidden:'0',isolate:'0',pmf:'1',macfilter:'deny',acl_list:[],guest_active_time:'0'};
const st={on:1,tx:'100',sites:{},hosts:{},rules:{},n:1,names:{},sms:[{id:3,number:'Vodafone',content:'باقتك هتتجدد بكرة. استهلكت 210 جيجا.',tag:'1',date:'26,12,25,14,05,00,+8'},{id:2,number:'+201000000001',content:'<b>تمام</b> 😀',tag:'0',date:'26,12,24,10,00,00,+8'}],net:'NETWORK_auto',re:{reboot_schedule_enable:'0',reboot_schedule_mode:'1',reboot_dow:'5',reboot_hour1:'4',reboot_min1:'30'},led:{switch:'0',starttime:'23:00',endtime:'07:00'},clear:1,data:1};
const M=['AA:00:00:00:00:01','AA:00:00:00:00:02','AA:00:00:00:00:03','AA:00:00:00:00:04','AA:00:00:00:00:05'];
const dv=(i,n,t)=>({mac_address:M[i],hostname:st.names[M[i]]??n,ip_address:'192.168.0.'+(10+i),interface_type:t,access_time:'2026-12-26 12:00:00',duration_time:5000});let extra=false;
function router(s,m,p,id){if(m==='web_login_info')return{zte_web_sault:'SALT',login_fail_num:5};
 if(m==='web_login'){logins++;return p.password===sha(sha('router-pw')+'SALT')?{result:0,ubus_rpc_session:(sid='S'+logins)}:{result:1}}
 if(id!==sid)return'DENY';log.push(s+'.'+m+' '+JSON.stringify(p));
 switch(m){case'web_crt_get':return{result:rsa.publicKey.export({type:'spki',format:'pem'}).replace(/\n/g,'')};
 case'web_http_enstr_set':{const r=c.privateDecrypt({key:rsa.privateKey,padding:c.constants.RSA_NO_PADDING},Buffer.from(p.web_enstr,'base64'));key=Buffer.from(r.subarray(-64).toString(),'hex');return{}}
 case'nwinfo_get_netinfo':return{network_provider_fullname:'Orange EG',network_type:mode.sa?'SA':'ENDC',nr5g_action_channel:'431070',lock_nr_cell:st.cell||'',signalbar:'4',nr5g_rsrp:-88,nr5g_rsrq:-11,nr5g_snr:'16.5',nr5g_action_band:'n78',nr5g_pci:897,lte_rsrp:'-97',lte_snr:'8.0',wan_active_band:'LTE BAND 3',lte_pci:300,net_select:st.net,lte_band:'1,3,7,8,20,28',nr5g_sa_band_lock:'1,3,41,78'};
 case'get_wwandst':return p.type===2?{month_rx_bytes:200*G,month_tx_bytes:'10737418240'}:{real_rx_speed:Math.round(8e6+4e6*Math.sin(Date.now()/3e3)),real_tx_speed:9e5};
 case'router_get_user_list_num':return{access_total_num:4};case'get_cpu_temp':return{cpuss_temp:'52'};case'get_wwaniface':return{enable:st.data,connect_mode:0,connect_status:st.data&&!(mode.nonet&&(st.net==='Only_5G'||st.cell))?'ipv4_ipv6_connected':'disconnected'};
 case'set_wwaniface':st.data=p.enable;return;case'zwrt_wms_get_wms_capacity':return{sms_dev_unread_num:st.sms.filter(x=>x.tag==='1').length};case'get_wwandst_clearday':return{enable:1,clearday:st.clear};case'set_wwandst_clearday':st.clear=p.clearday;return;
 case'router_wireless_access_list':return{wireless_access_list_info:[dv(0,'iPhone','5G'),dv(1,'iPad','2.4G'),dv(2,'','5G'),...(extra?[dv(4,'Unknown-Phone','5G')]:[])].filter(d=>!aps.main_2g.acl_list.includes(d.mac_address))};
 case'router_lan_access_list':return{lan_access_list_info:[dv(3,'Samsung TV','Ethernet')]};case'router_offline_list':return{offline_list_info:[]};
 case'router_get_macs_setted_pctrl':return{macs:Object.values(st.rules).map(r=>r.src_mac)};case'router_modify_lan_hostname':st.names[p.mac]=p.hostname;return;
 case'router_get_pctrl_by_mac':return Object.fromEntries(Object.entries(st.rules).filter(([,r])=>r.src_mac===p.src_mac));
 case'router_set_pctrl':if(p.action==='add')st.rules['cfg'+st.n++]={...p};else p.section_id.forEach(i=>delete st.rules[i]);return;
 case'router_set_mac_ip_bind':if(p.action==='add')st.hosts['h'+st.n++]=p;else p.section_id.forEach(i=>delete st.hosts[i]);return;
 case'router_set_domain_filter':if(p.action==='add')st.sites['cfg'+st.n++]={...p};else p.section_id.forEach(i=>delete st.sites[i]);return;case'nwinfo_lock_nr_cell':st.cell=[p.lock_nr_pci,p.lock_nr_earfcn,p.lock_nr_cell_band].join();return;
 case'get':if(s==='uci')return{values:p.type==='domain_filter'?{...st.sites,z:{fqdn:'x.com',target:'DROP',mac:'AA'}}:p.type==='host'?st.hosts:p.section==='reboot_schedule'?st.re:{wa_inner_version:'TEST_G5TSV1.0.0B05'}};break;
 case'report':return{load_status:'idle',wifi_onoff:'1',lbd_enable:'1'};case'iface_report':return{ifaces:[...Object.entries(aps).map(([k,a])=>({section_name:k,ssid:a.ssid,encryption:a.encryption,disabled:a.disabled,hidden:'0'})),{section_name:'backhaul_sta',ssid:'BH'}]};
 case'wlan_get_key':return{wlan_keys:Object.entries(aps).map(([k,a])=>({section_name:k,key_encode:enc(Buffer.from(a.key).toString('base64'))}))};
 case'wlan_uci_get_section':{if(/^radio/.test(p.section))return{txpowerpercent:st.tx};const{key:_,...r}=aps[p.section];return r}
 case'set':if(s!=='zwrt_wlan')break;for(const k in p)if(/^radio[25]$/.test(k))st.tx=p[k].txpowerpercent;else if(aps[k]){const x={...p[k]};if(x.denymaclist){x.acl_list=x.denymaclist;delete x.denymaclist}if(x.key)x.key=Buffer.from(dec(x.key),'base64').toString();Object.assign(aps[k],x)}else if(k!=='source_module')console.log('bad ap');return;
 case'zte_libwms_get_sms_data':return{messages:st.sms.map(x=>({...x,number:enc(h16(x.number)),content:enc(h16(x.content))}))};
 case'zwrt_wms_modify_tag':st.sms.forEach(x=>{if(p.id.split(';').includes(String(x.id)))x.tag='0'});return;case'zwrt_wms_delete_sms':st.sms=st.sms.filter(x=>!p.id.split(';').includes(String(x.id)));return;
 case'zte_libwms_send_sms':{const u=dec(p.message_body).match(/.{4}/g).map(x=>String.fromCharCode(parseInt(x,16))).join('');st.sms.unshift({id:9,number:dec(p.number),content:u,tag:'2',date:'26,12,26,16,00,00,+8'});return}
 case'zwrt_wms_get_cmd_status':return{sms_cmd_status_result:3};case'nwinfo_reset_band_cell_setting':st.cell='';st.resets=(st.resets||0)+1;return;case'nwinfo_set_netselect':st.net=p.net_select;return;case'get_nightmode_state':return st.led;case'set_nightmode_state':Object.assign(st.led,p);return;
 case'set_device_info':Object.assign(st.re,p.deviceInfoList);return;case'nwinfo_set_lte_ext_band':case'nwinfo_set_sa_bandlock':case'device_reboot':case'web_logout':return;}
 return'NOMETHOD '+s+'.'+m}

const srv=http.createServer((q,s)=>{let b='';q.on('data',d=>b+=d).on('end',()=>{if(q.method!=='POST'){s.end('<html>ZTE</html>');return}
 if(!q.headers.referer){s.statusCode=307;s.end();return}const[x]=JSON.parse(b),r=router(x.params[1],x.params[2],x.params[3],x.params[0]);if(x.params[2]==='web_login')console.log(r.result===0?'LOGIN-OK':'LOGIN-BAD');
 if(typeof r==='string'&&r!=='DENY')console.log(r);s.setHeader('Set-Cookie','webtoken=abc; Path=/; HttpOnly');s.end(JSON.stringify([r==='DENY'?{error:{code:-32002}}:{result:r===undefined?[0]:[0,r]}]))})});
srv.listen(8099,'127.0.0.1');module.exports={st,mode,log,srv,logins:()=>logins,expire:()=>{sid='x'}};
