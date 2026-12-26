
const Timer = { schedule: (ms, _, f) => Native.timer(ms, f) };
const UUID = { string: () => Native.uuid() };
const Phone = { ip: () => Native.ip() };
const Safari = { open: u => Native.browse(u) };
const Pasteboard = { copyString: s => Native.copy(s) };
const Keychain = { contains: k => Native.kcGet(k) != null, get: k => Native.kcGet(k), set: (k, v) => Native.kcSet(k, v), remove: k => Native.kcSet(k, null) };
const FileManager = { local: () => ({ joinPath: (a, b) => b, documentsDirectory: () => "", fileExists: f => Native.load(f) != null, readString: f => Native.load(f), writeString: (f, s) => Native.store(f, s) }) };
class Request {
  constructor(u) { this.url = u; this.method = "GET"; this.headers = {}; this.timeoutInterval = 15; }
  loadString() { return new Promise((ok, no) => Native.http(JSON.stringify({ url: this.url, method: this.method, headers: this.headers, body: this.body || "", timeout: this.timeoutInterval, single: !!this.single }), (err, status, cookies, text) => { if (err) return no(new Error(err)); this.response = { statusCode: status, cookies: JSON.parse(cookies) }; ok(text); })); }
}
// برنامج الراوتر - ZTE G5TS وراوترات وي
// بيكلم الراوتر مباشرة على شبكة البيت. مفيش أي بيانات بتطلع برة موبايلك.

const HOSTS = [...new Set([...(typeof TEST_HOST === "string" ? [TEST_HOST] : []), ...(Phone.ip() ? [Phone.ip().replace(/\.\d+$/, ".1")] : []), "192.168.0.1", "192.168.1.1", "192.168.100.1"])];
const ZERO = "0".repeat(32);
const KEY_PW = "router-app-password";
const DAYS = ["Sun", "Mon", "Tue", "Wed", "Thu", "Fri", "Sat"];

// ===== أدوات =====
const sleep = ms => new Promise(r => Timer.schedule(ms, false, r));
const hex = b => b.map(x => x.toString(16).padStart(2, "0")).join("");
const unhex = s => { const o = []; for (let i = 0; i < s.length; i += 2) o.push(parseInt(s.substr(i, 2), 16)); return o; };
function utf8(s) { const e = unescape(encodeURIComponent(s)), o = []; for (let i = 0; i < e.length; i++) o.push(e.charCodeAt(i)); return o; }
function text(b) { let s = ""; for (const x of b) s += String.fromCharCode(x); try { return decodeURIComponent(escape(s)); } catch (e) { return s; } }
const B64 = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
function b64(b) {
  let o = "";
  for (let i = 0; i < b.length; i += 3) {
    const n = (b[i] << 16) | ((b[i + 1] || 0) << 8) | (b[i + 2] || 0);
    o += B64[n >> 18] + B64[(n >> 12) & 63] + (i + 1 < b.length ? B64[(n >> 6) & 63] : "=") + (i + 2 < b.length ? B64[n & 63] : "=");
  }
  return o;
}
function unb64(s) {
  s = String(s).replace(/\s|=+$/g, "");
  if (/[^A-Za-z0-9+/]/.test(s)) throw new Error("base64");
  const o = []; let n = 0, c = 0;
  for (const ch of s) { n = ((n << 6) | B64.indexOf(ch)) & 0xffffff; c += 6; if (c >= 8) { c -= 8; o.push((n >> c) & 255); } }
  return o;
}
const num = v => { const n = parseFloat(v); return isFinite(n) ? n : null; };
const on = v => v === true || v === 1 || v === "1";
const list = v => Array.isArray(v) ? v : [];
const MAC = m => String(m || "").trim().toUpperCase().replace(/-/g, ":");

// ===== SHA-256 =====
const SHA = (() => {
  const K = [], H = [], f = x => ((x - Math.floor(x)) * 4294967296) | 0;
  for (let n = 2; K.length < 64; n++) {
    let p = true; for (let d = 2; d * d <= n; d++) if (n % d === 0) { p = false; break; }
    if (p) { if (H.length < 8) H.push(f(Math.sqrt(n))); K.push(f(Math.cbrt(n))); }
  }
  return { K, H };
})();
function sha256(bytes) {
  const { K } = SHA, H = SHA.H.slice(), b = bytes.slice(), bits = b.length * 8, r = (x, n) => (x >>> n) | (x << (32 - n));
  b.push(0x80); while (b.length % 64 !== 56) b.push(0);
  b.push(0, 0, 0, 0, (bits >>> 24) & 255, (bits >>> 16) & 255, (bits >>> 8) & 255, bits & 255);
  for (let p = 0; p < b.length; p += 64) {
    const w = [];
    for (let i = 0; i < 16; i++) w[i] = (b[p + i * 4] << 24) | (b[p + i * 4 + 1] << 16) | (b[p + i * 4 + 2] << 8) | b[p + i * 4 + 3];
    for (let i = 16; i < 64; i++) w[i] = (w[i - 16] + (r(w[i - 15], 7) ^ r(w[i - 15], 18) ^ (w[i - 15] >>> 3)) + w[i - 7] + (r(w[i - 2], 17) ^ r(w[i - 2], 19) ^ (w[i - 2] >>> 10))) | 0;
    let [a, c, d, e, g, h, i2, j] = H;
    for (let i = 0; i < 64; i++) {
      const t1 = (j + (r(g, 6) ^ r(g, 11) ^ r(g, 25)) + ((g & h) ^ (~g & i2)) + K[i] + w[i]) | 0;
      const t2 = ((r(a, 2) ^ r(a, 13) ^ r(a, 22)) + ((a & c) ^ (a & d) ^ (c & d))) | 0;
      j = i2; i2 = h; h = g; g = (e + t1) | 0; e = d; d = c; c = a; a = (t1 + t2) | 0;
    }
    [a, c, d, e, g, h, i2, j].forEach((v, i) => { H[i] = (H[i] + v) | 0; });
  }
  const o = []; for (const v of H) o.push((v >>> 24) & 255, (v >>> 16) & 255, (v >>> 8) & 255, v & 255);
  return o;
}
const shaHex = s => hex(sha256(utf8(s))).toUpperCase();
function random(n) { // UUID بييجي من مولد النظام العشوائي
  let o = []; while (o.length < n) o = o.concat(sha256(utf8(UUID.string() + UUID.string() + UUID.string())));
  return o.slice(0, n);
}

// ===== AES-256-GCM =====
const SBOX = (() => {
  const s = new Array(256); let p = 1, q = 1;
  do {
    p = (p ^ (p << 1) ^ (p & 128 ? 0x11b : 0)) & 255;
    q ^= q << 1; q ^= q << 2; q ^= q << 4; q &= 255; if (q & 128) q ^= 9;
    const l = (x, n) => ((x << n) | (x >> (8 - n))) & 255;
    s[p] = q ^ l(q, 1) ^ l(q, 2) ^ l(q, 3) ^ l(q, 4) ^ 0x63;
  } while (p !== 1);
  s[0] = 0x63; return s;
})();
function aesKey(key) {
  const w = []; for (let i = 0; i < 8; i++) w.push(key.slice(i * 4, i * 4 + 4));
  let rc = 1;
  for (let i = 8; i < 60; i++) {
    let t = w[i - 1].slice();
    if (i % 8 === 0) { t = [SBOX[t[1]] ^ rc, SBOX[t[2]], SBOX[t[3]], SBOX[t[0]]]; rc <<= 1; }
    else if (i % 8 === 4) t = t.map(x => SBOX[x]);
    w.push(w[i - 8].map((x, k) => x ^ t[k]));
  }
  return [].concat(...w);
}
function aesBlock(rk, inp) {
  const x2 = a => ((a << 1) ^ (a & 128 ? 0x1b : 0)) & 255;
  let s = inp.map((v, i) => v ^ rk[i]);
  for (let r = 1; r <= 14; r++) {
    const t = []; for (let i = 0; i < 16; i++) t[i] = SBOX[s[(i + 4 * (i % 4)) % 16]];
    if (r < 14) for (let c = 0; c < 16; c += 4) {
      const [a, b, d, e] = t.slice(c, c + 4), u = a ^ b ^ d ^ e;
      t[c] = a ^ u ^ x2(a ^ b); t[c + 1] = b ^ u ^ x2(b ^ d); t[c + 2] = d ^ u ^ x2(d ^ e); t[c + 3] = e ^ u ^ x2(e ^ a);
    }
    s = t.map((v, i) => v ^ rk[r * 16 + i]);
  }
  return s;
}
function gcm(key, iv, data, encrypting) {
  const rk = aesKey(key), w4 = b => [0, 4, 8, 12].map(i => (b[i] << 24) | (b[i + 1] << 16) | (b[i + 2] << 8) | b[i + 3]);
  const H = w4(aesBlock(rk, new Array(16).fill(0)));
  const ctr = n => aesBlock(rk, iv.concat([(n >>> 24) & 255, (n >>> 16) & 255, (n >>> 8) & 255, n & 255]));
  const out = []; for (let i = 0; i < data.length; i += 16) { const k = ctr(2 + i / 16); for (let j = 0; j < 16 && i + j < data.length; j++) out.push(data[i + j] ^ k[j]); }
  const ct = encrypting ? out : data; let y = [0, 0, 0, 0];
  const mul = x => {
    let z = [0, 0, 0, 0], v = H.slice();
    for (let i = 0; i < 128; i++) {
      if ((x[i >> 5] >>> (31 - (i & 31))) & 1) z = z.map((a, k) => a ^ v[k]);
      const l = v[3] & 1; v = [v[0] >>> 1, (v[1] >>> 1) | (v[0] << 31), (v[2] >>> 1) | (v[1] << 31), (v[3] >>> 1) | (v[2] << 31)];
      if (l) v[0] ^= 0xe1000000;
    }
    return z;
  };
  for (let i = 0; i < ct.length; i += 16) { const b = ct.slice(i, i + 16); while (b.length < 16) b.push(0); y = mul(w4(b).map((a, k) => a ^ y[k])); }
  y = mul([y[0], y[1], y[2], y[3] ^ (ct.length * 8)]);
  const k0 = ctr(1), tag = []; y.forEach((v, i) => { for (let j = 0; j < 4; j++) tag.push(((v >>> (24 - 8 * j)) & 255) ^ k0[i * 4 + j]); });
  return { out, tag };
}

// ===== RSA PKCS#1 v1.5 بمفتاح الراوتر العام =====
function rsaEncrypt(pem, msg) {
  const der = unb64(pem.replace(/-----[^-]+-----/g, ""));
  const tlv = p => { let l = der[p + 1], h = 2; if (l & 128) { const c = l & 127; l = 0; for (let i = 0; i < c; i++) l = l * 256 + der[p + 2 + i]; h += c; } return { tag: der[p], v: p + h, end: p + h + l }; };
  let t = tlv(0); const first = tlv(t.v);
  if (first.tag === 0x30) { const bits = tlv(first.end); t = tlv(bits.v + 1); }
  const n = tlv(t.v), e = tlv(n.end), big = r => BigInt("0x" + hex(der.slice(r.v, r.end)));
  const N = big(n); let E = big(e), size = Math.ceil(N.toString(16).length / 2);
  const pad = []; while (pad.length < size - msg.length - 3) pad.push(...random(32).filter(x => x)); pad.length = size - msg.length - 3;
  let m = BigInt("0x" + hex([0, 2, ...pad, 0, ...msg])), r = 1n;
  while (E > 0n) { if (E & 1n) r = r * m % N; m = m * m % N; E >>= 1n; }
  return unhex(r.toString(16).padStart(size * 2, "0"));
}

// ===== الاتصال بالراوتر =====
class RouterError extends Error { constructor(m, kind) { super(m); this.kind = kind; } }
const R = { kind: "", host: HOSTS[0], user: "admin", base: "", sid: null, key: null, password: null, token: null, id: 1, login: null, denied: new Set() };

async function post(sid, service, method, params) {
  const q = new Request(R.base + "/ubus/?t=" + Date.now());
  q.method = "POST"; q.timeoutInterval = 12;
  q.allowInsecureRequest = true; // شهادة الراوتر المحلية موقعة ذاتيا
  q.headers = {
    "Content-Type": "application/json", "X-Requested-With": "XMLHttpRequest", "Origin": R.base, "Referer": R.base + "/",
    "Z-Mode": "0", "Z-Tag": service === "uci" ? params.config : method, ...(R.token ? { Cookie: R.token } : {}),
  };
  q.body = JSON.stringify([{ jsonrpc: "2.0", id: R.id++, method: "call", params: [sid, service, method, params] }]);
  let t;
  try { t = await q.loadString(); } catch (e) { throw new RouterError("مفيش اتصال بالراوتر. اتأكد إنك على الواي فاي بتاعه.", "net"); }
  for (const c of list(q.response && q.response.cookies)) if (c.name === "webtoken") R.token = "webtoken=" + c.value;
  let x; try { x = JSON.parse(t); x = Array.isArray(x) ? x[0] : x; } catch (e) { throw new RouterError("الراوتر رد برد مش مفهوم.", "format"); }
  if (x && x.error) throw new RouterError("الراوتر رفض الأمر (" + x.error.code + ").", x.error.code === -32002 ? "denied" : "rpc");
  const r = x && x.result;
  if (!Array.isArray(r) || r[0] !== 0) throw new RouterError("الراوتر ما نفذش الأمر (" + (Array.isArray(r) ? r[0] : "?") + ").", "status");
  const d = r[1] === undefined ? {} : r[1];
  if (d && typeof d.result === "string" && /^(fail|failure|false|error)$/i.test(d.result)) throw new RouterError("الراوتر رفض التعديل.", "status");
  return d;
}
async function call(service, method, params = {}) {
  if (!R.sid) await login();
  const used = R.sid, name = service + "." + method;
  try { return await post(used, service, method, params); }
  catch (e) {
    // الجلسة خلصت: دخول مرة واحدة وإعادة. لو الأمر نفسه ممنوع ما نكررش الدخول
    if (e.kind !== "denied" || R.denied.has(name)) throw e;
    if (R.sid === used) await login();
    try { return await post(R.sid, service, method, params); }
    catch (e2) { if (e2.kind === "denied") R.denied.add(name); throw e2; }
  }
}
function login() { if (!R.login) R.login = doLogin().finally(() => { R.login = null; }); return R.login; }
async function doLogin() {
  if (!R.password) throw new RouterError("اكتب باسورد الراوتر.", "auth");
  R.sid = null;
  let info, err;
  // أول محاولة ممكن تفشل لحد ما توافق على إذن الشبكة المحلية
  for (let i = 0; i < 4 && !info; i++) {
    if (!R.base || i) R.base = (i % 2 ? "http://" : "https://") + R.host;
    try { info = await post(ZERO, "zwrt_web", "web_login_info", {}); } catch (e) { err = e; if (i === 1) await sleep(1500); }
  }
  if (!info) { R.base = ""; throw err; }
  const left = num(info.login_fail_num);
  if (left !== null && left <= 0) throw new RouterError("الراوتر قافل الدخول مؤقتًا بسبب محاولات غلط. استنى شوية وجرب.", "locked");
  const salt = info.zte_web_sault || info.salt;
  if (!salt) throw new RouterError("نسخة الراوتر بتستخدم طريقة دخول مختلفة.", "format");
  let d;
  try { d = await post(ZERO, "zwrt_web", "web_login", { password: shaHex(shaHex(R.password) + salt) }); }
  catch (e) { if (e.kind === "net") throw e; d = {}; }
  if (d.result === 3) throw new RouterError("فيه حد تاني فاتح صفحة الراوتر. اقفلها وجرب تاني.", "busy");
  if (!d.ubus_rpc_session) { R.password = null; PENDING = null; throw new RouterError("باسورد الراوتر غلط. راجعه قبل ما تجرب تاني.", "auth"); }
  R.sid = d.ubus_rpc_session;
  try { // مفتاح تشفير للرسايل وباسوردات الواي فاي
    const c = await post(R.sid, "zwrt_web", "web_crt_get", {}), k = R.key || random(32);
    await post(R.sid, "zwrt_web", "web_http_enstr_set", { web_enstr: b64(rsaEncrypt(c.result || c.crt, utf8(hex(k)))) });
    R.key = k;
  } catch (e) { R.key = null; }
}
function enc(s) {
  if (!R.key) throw new RouterError("التشفير مع الراوتر ما اتفتحش. اقفل البرنامج وافتحه تاني.", "crypto");
  const iv = random(12), g = gcm(R.key, iv, utf8(s), true);
  return b64([...iv, ...g.tag, ...g.out]);
}
function dec(s) {
  if (!R.key) throw new RouterError("التشفير مع الراوتر ما اتفتحش.", "crypto");
  const b = unb64(s); if (b.length < 28) throw new Error("short");
  const g = gcm(R.key, b.slice(0, 12), b.slice(28), false);
  if (hex(g.tag) !== hex(b.slice(12, 28))) throw new Error("tag");
  return text(g.out);
}

// ===== تخزين بسيط على الموبايل =====
const fm = FileManager.local(), FILE = fm.joinPath(fm.documentsDirectory(), "router-app.json");
// لكل راوتر بياناته لوحده: الأجهزة المعروفة وموبايلك وحجم الباقة
const NEW = () => ({ known: null, me: "", pack: 0, names: {} });
let ALL = { last: null, sites: {} }, S = NEW();
try { if (fm.fileExists(FILE)) { const o = JSON.parse(fm.readString(FILE)); if (o.sites) ALL = o; else ALL.sites["g5|192.168.0.1"] = { ...NEW(), ...o }; } } catch (e) {}
const save = () => { try { fm.writeString(FILE, JSON.stringify(ALL)); } catch (e) {} };
function site() { const id = R.kind + "|" + R.host; S = ALL.sites[id] = { ...NEW(), ...(ALL.sites[id] || {}) }; ALL.last = { kind: R.kind, host: R.host, user: R.user }; save(); }

const soft = async (p, d = null) => { try { return await p; } catch (e) { if (["net", "auth", "locked", "busy"].includes(e.kind) || e.kind === "denied" && R.kind !== "g5" && !R.again) throw e; return d; } };
const WEB = { source_module: "web", cid: 1 };
const uci = async (config, section) => (await call("uci", "get", { config, section })).values || {};

// ===== الواي فاي: مساعدات =====
async function waitNet() { await sleep(5000); for (let i = 0; i < 20; i++) { if (connected(await soft(call("zwrt_data", "get_wwaniface", WEB)))) return true; await sleep(3000); } return false; }
const domains = async () => { const v = (await call("uci", "get", { config: "zwrt_router", type: "domain_filter" })).values || {}; return Object.keys(v).filter(k => v[k] && v[k].fqdn && v[k].target === "DROP" && !v[k].mac).map(k => ({ id: k, site: v[k].fqdn })); };
async function apNames() {
  const r = await call("zwrt_wlan", "iface_report");
  const a = list(r.ifaces).filter(i => i.section_name && !/sta|backhaul/.test(i.section_name));
  if (!a.length) throw new RouterError("مقدرتش أقرا شبكات الواي فاي.", "format");
  return a;
}
const section = s => call("zwrt_wlan", "wlan_uci_get_section", { section: s });
async function wlanIdle() { // الواي فاي بيعمل إعادة تشغيل بعد أي تعديل، والموبايل ممكن يفصل ثواني
  await sleep(2500);
  for (let i = 0; i < 40; i++) {
    try { if ((await call("zwrt_wlan", "report")).load_status === "idle") return; } catch (e) { if (e.kind !== "net") throw e; }
    await sleep(1500);
  }
  throw new RouterError("التعديل اتبعت، بس الموبايل لسه مش راجع على الواي فاي. اتصل بيه وحدّث.", "net");
}
async function filterState() {
  const macs = new Set(); let mode = "disable";
  for (const n of await apNames()) {
    const s = await section(n.section_name), m = s.macfilter || "disable";
    if (m === "allow" || (m === "deny" && mode === "disable")) mode = m;
    if (m !== "disable") list(typeof s.acl_list === "string" ? s.acl_list.split(/[\s,]+/).filter(Boolean) : s.acl_list).forEach(x => macs.add(MAC(x)));
  }
  return { mode, macs: [...macs] };
}

const CUT = r => r.start === "00:00" && r.stop === "23:59" && r.days.length === 7;
async function rulesOf(mac) {
  const d = await call("zwrt_router.api", "router_get_pctrl_by_mac", { src_mac: mac });
  return Object.keys(d || {}).filter(k => d[k] && typeof d[k] === "object" && d[k].start_time).map(k => ({
    id: k, days: String(d[k].weekdays || "").split(/[\s,]+/).filter(x => DAYS.includes(x)), start: d[k].start_time, stop: d[k].stop_time, on: on(d[k].enabled),
  }));
}
const addRule = (mac, days, start, stop) => call("zwrt_router.api", "router_set_pctrl",
  { action: "add", src_mac: mac, weekdays: DAYS.filter(d => days.includes(d)).join(" "), start_time: start, stop_time: stop, enabled: 1 });
const binds = async () => {
  const v = (await call("uci", "get", { config: "dhcp", type: "host" })).values || {};
  return Object.keys(v).filter(k => v[k] && v[k].mac).map(k => ({ id: k, mac: MAC(Array.isArray(v[k].mac) ? v[k].mac[0] : v[k].mac), ip: v[k].ip }));
};
const autoMe = items => { const ip = Phone.ip(), x = ip && items.find(i => i.online && i.ip === ip); if (x && S.me !== x.mac) { S.me = x.mac; if (S.known && !S.known.includes(x.mac)) S.known.push(x.mac); } };
const guard = mac => { mac = MAC(mac); if (!/^([0-9A-F]{2}:){5}[0-9A-F]{2}$/.test(mac)) throw new Error("عنوان الجهاز مش صحيح."); if (!S.me) throw new Error("حدد موبايلك الأول من قايمة الأجهزة، عشان ما تقفلش على نفسك."); if (mac === MAC(S.me)) throw new Error("ده موبايلك إنت. مش هينفع تمنعه من هنا."); return mac; };
const connected = w => !!w && /connected/.test(String(w.connect_status || "")) && !/disconnected/.test(String(w.connect_status || ""));

const cellOf = n => { const b = String(n.nr5g_action_band || "").replace(/\D/g, ""), t = String(n.network_type || ""); return /SA|NR|5G/i.test(t) && !/ENDC|NSA/i.test(t) && b && n.nr5g_pci && n.nr5g_action_channel ? { pci: String(n.nr5g_pci), ch: String(n.nr5g_action_channel), band: b } : null; };

// ===== رسايل =====
const smsHex = t => { let o = ""; for (let i = 0; i < t.length; i++) o += t.charCodeAt(i).toString(16).toUpperCase().padStart(4, "0"); return o; };
const unSms = h => { let o = ""; for (let i = 0; i + 4 <= h.length; i += 4) { const c = parseInt(h.substr(i, 4), 16); if (c && c !== 9) o += String.fromCharCode(c); } return o; };
const isHex16 = s => s.length > 0 && s.length % 4 === 0 && /^[0-9A-Fa-f]+$/.test(s);
const GSM = /^[\n\f\r !"#$%&'()*+,\-.\/0-9:;<=>?@A-Z\[\\\]^_a-z{|}~\u00A0¡£¤¥§¿ÄÅÆÇÉÑÖØÜßàäåæèéìñòöøùüΓΔΘΛΞΠΣΦΨΩ€]*$/;
async function smsWait(cmd) {
  for (let i = 0; i < 45; i++) {
    await sleep(1000);
    const r = num((await call("zwrt_wms", "zwrt_wms_get_cmd_status", { sms_cmd: cmd })).sms_cmd_status_result);
    if (r === 3) return; if (r === 2) throw new Error(cmd === 4 ? "الرسالة ما اتبعتتش." : "الراوتر ما نفذش الأمر.");
  }
  throw new Error("الراوتر اتأخر في الرد. حدّث الرسايل وشوف قبل ما تعيد.");
}

function wifiCheck(ssid, key) {
  if (!ssid.trim() || utf8(ssid).length > 32) throw new Error("اسم الشبكة لازم يكون أقصر من كده، ومش فاضي.");
  if (!/^[\x20-\x7e]{8,63}$/.test(key)) throw new Error("الباسورد لازم يكون 8 حروف إنجليزي أو أرقام على الأقل.");
}
const shape = v => Array.isArray(v) ? (v.length ? [v.length, shape(v[0])] : []) : v && typeof v === "object" ? Object.fromEntries(Object.keys(v).map(k => [/^[a-z_.][\w.-]*$/i.test(k) && !/^[0-9a-f]{12}$/i.test(k) ? k : "?", shape(v[k])])) : v === "" || v == null ? "" : isFinite(v) ? "n" : "s";

// ===== راوترات تانية (وي وغيرها) =====
// كل عيلة ليها طريقة دخول وأوامر مختلفة، بس كلها بترجع نفس الشكل للواجهة.
const NET = { jar: {}, last: null };
const DIAG = []; // آخر خطوات الاتصال، من غير أي بيانات شخصية
const formEnc = o => Object.keys(o).map(k => encodeURIComponent(k) + "=" + encodeURIComponent(o[k])).join("&");
async function web(method, path, opt = {}) {
  const q = new Request((opt.base || R.base) + path);
  q.single = true; q.method = method; q.timeoutInterval = opt.timeout || 15; q.allowInsecureRequest = true;
  const b = opt.base || R.base, jar = Object.keys(NET.jar).map(k => k + "=" + NET.jar[k]).join("; ");
  q.headers = { Referer: b + "/", ...(method === "POST" ? { Origin: b } : {}), "X-Requested-With": "XMLHttpRequest", ...(jar ? { Cookie: jar } : {}), ...(opt.headers || {}) };
  if (method === "POST") q.body = opt.body || "";
  const step = method + " " + b.slice(0, 5) + " " + path.split("?")[0]; if (DIAG.length > 60) DIAG.splice(0, 20);
  let t; try { t = await q.loadString(); } catch (e) { DIAG.push(step + " x " + String(e.message || e).slice(0, 60)); throw new RouterError("مفيش اتصال بالراوتر. اتأكد إنك على الواي فاي بتاعه.", "net"); }
  const r = q.response || {}; DIAG.push(step + " " + r.statusCode + " " + (t || "").length); for (const c of list(r.cookies)) if (/^(deleted)?$/.test(c.value)) delete NET.jar[c.name]; else NET.jar[c.name] = c.value;
  return { status: r.statusCode || 200, text: t || "" };
}
const lost = () => new RouterError("جلسة الراوتر خلصت.", "denied");
const badPass = () => { R.password = null; PENDING = null; return new RouterError("اسم المستخدم أو الباسورد غلط. راجعهم قبل ما تجرب تاني، عشان الراوتر ما يقفلش الدخول.", "auth"); };
const locked = s => new RouterError("الراوتر قافل الدخول مؤقتًا بسبب محاولات غلط." + (s ? " استنى " + s + " ثانية وجرب." : " استنى دقيقتين وجرب."), "locked");
function rate(down, up) { // العدادات بتعد من ساعة ما الراوتر فتح، فالسرعة هي الفرق بين قرايتين
  const n = { t: Date.now(), down, up }, p = NET.last; NET.last = n;
  if (!p || n.t - p.t > 60000 || down < p.down || up < p.up || n.t === p.t) return { down: null, up: null };
  const s = (n.t - p.t) / 1000; return { down: (down - p.down) / s, up: (up - p.up) / s };
}
const row0 = (mac, o) => ({ mac: MAC(mac), name: "", ip: "", kind: "wifi", online: true, band: "", since: null, at: "", ...o });
const js = s => String(s).replace(/\\x([0-9a-fA-F]{2})/g, (_, h) => String.fromCharCode(parseInt(h, 16)));
const htm = s => String(s).replace(/&#(\d+);/g, (_, n) => String.fromCharCode(+n)).replace(/&lt;/g, "<").replace(/&gt;/g, ">").replace(/&quot;/g, '"').replace(/&apos;/g, "'").replace(/&amp;/g, "&");
const isMac = m => /^([0-9A-F]{2}:){5}[0-9A-F]{2}$/.test(MAC(m));

// ---- Huawei HG630 V2 / HG633 / DG8045 ----
const HW = {
  csrf: null, user: "",
  parse(t) { t = t.trim(); if (t.startsWith("while(1);")) t = t.slice(t.indexOf("/*") + 2, t.lastIndexOf("*/")); try { return JSON.parse(t); } catch (e) { throw new RouterError("الراوتر رد برد مش مفهوم.", "format"); } },
  async page(p) {
    const t = (await web("GET", p)).text, g = n => (t.match(new RegExp('<meta\\s+name="' + n + '"\\s+content="([^"]+)"')) || [])[1];
    if (!g("csrf_param") || !g("csrf_token")) throw lost();
    this.csrf = { csrf_param: g("csrf_param"), csrf_token: g("csrf_token") };
  },
  async get(p) { const r = await web("GET", p); if (r.status >= 400) throw [401, 403, 404].includes(r.status) ? lost() : new RouterError("الراوتر رد بخطأ " + r.status + ".", "status"); return this.parse(r.text); },
  async send(p, fields) {
    const r = await web("POST", p, { body: JSON.stringify({ csrf: this.csrf, ...fields }), headers: { "Content-Type": "application/json;charset=UTF-8" } });
    if (r.status >= 400) throw [401, 403, 404].includes(r.status) ? lost() : new RouterError("الراوتر رد بخطأ " + r.status + ".", "status");
    const d = this.parse(r.text); if (d && d.csrf_param && d.csrf_token) this.csrf = { csrf_param: d.csrf_param, csrf_token: d.csrf_token }; return d || {};
  },
  async cmd(p, fields = {}) {
    await this.page("/html/advance.html"); let d = await this.send(p, fields);
    if (d.errcode === 1) { await this.page("/html/advance.html"); d = await this.send(p, fields); }
    if (d.errcode) throw new RouterError("الراوتر رفض التعديل (" + d.errcode + ").", "status");
  },
  arr: x => (Array.isArray(x) ? x : [x]).filter(i => i && typeof i === "object"),
  yes: v => ["1", "true"].includes(String(v).toLowerCase()),
  async login() {
    await this.page("/"); let d;
    for (let i = 0; i < 2; i++) { // الإعادة بس لو الراوتر رفض رمز الصفحة، مش الباسورد
      const inner = b64(utf8(hex(sha256(utf8(R.password))))), c = this.csrf;
      d = await this.send("/api/system/user_login", { data: { UserName: R.user, Password: hex(sha256(utf8(R.user + inner + c.csrf_param + c.csrf_token))) } });
      if (d.errcode !== 1) break;
    }
    const e = d.errorCategory; if (e === "ok") return;
    if (e === "user_pass_err") throw badPass(); if (/^Three_time_err/.test(e)) throw locked();
    if (e === "Duplicate_login" || e === "Too_Many_user") throw new RouterError("فيه حد تاني فاتح صفحة الراوتر. اقفلها وجرب تاني.", "busy");
    throw new RouterError("الراوتر رفض الدخول (" + (e || "?") + ").", "format");
  },
  async live() {
    const a = [...this.arr(await this.get("/api/ntwk/lan_info")), ...this.arr(await this.get("/api/ntwk/wifi_info"))], s = k => a.reduce((n, i) => n + (num(i[k]) || 0), 0);
    return rate(s("sendbytes"), s("receivebytes"));
  },
  async home() {
    const w = this.arr(await this.get("/api/ntwk/wan")).filter(i => i.ID), n = w.find(i => /INTERNET/i.test(i.ServiceList || "") && i.ConnectionStatus === "Connected") || w.find(i => /INTERNET/i.test(i.ServiceList || "")) || w[0];
    const h = this.arr(await soft(this.get("/api/system/HostInfo"), [])), l = await soft(this.live(), {});
    return { operator: "خط الإنترنت", type: "", online: n ? n.ConnectionStatus === "Connected" : null, users: h.filter(i => this.yes(i.Active46 === undefined ? i.Active : i.Active46)).length, ...l };
  },
  lists: async () => HW.arr(await HW.get("/api/ntwk/wlanfilterone")).map(i => {
    if (!i.ID || !Array.isArray(i.MACAddresses)) throw new RouterError("قايمة الحظر في نسختك شكلها مختلف.", "format");
    return { ID: i.ID, band: i.FrequencyBand, on: HW.yes(i.MACAddressControlEnabled), policy: num(i.MacFilterPolicy), macs: i.MACAddresses };
  }),
  async devices() {
    const f = await soft(this.lists()), bl = f ? f.filter(l => l.on && l.policy === 0) : [], al = f ? f.filter(l => l.on && l.policy === 1) : [];
    const has = (l, m) => l.macs.some(x => MAC(x.MACAddress) === m);
    const items = this.arr(await this.get("/api/system/HostInfo")).filter(i => isMac(i.MACAddress)).map(i => {
      const port = String(i.Layer2Interface || ""), wifi = /SSID|WLAN|wl|ath/i.test(port), m = MAC(i.MACAddress);
      return { ...row0(m, { name: String(i.ActualName || i.HostName || "").trim(), ip: i.IPAddress || "", kind: wifi || !port ? "wifi" : "lan", online: this.yes(i.Active46 === undefined ? i.Active : i.Active46) }), blocked: bl.some(l => has(l, m)) || al.length > 0 && wifi && !al.some(l => has(l, m)) };
    });
    for (const l of bl) for (const x of l.macs) { const m = MAC(x.MACAddress); if (!items.some(i => i.mac === m)) items.push({ ...row0(m, { online: false }), blocked: true }); }
    return { filter: !!f && f.length > 0, items };
  },
  async block(mac, value) {
    for (const l of await this.lists()) {
      const allow = l.on && l.policy === 1, active = l.on ? l.macs : [], rest = active.filter(x => MAC(x.MACAddress) !== mac), next = allow === value ? rest : [...rest, { MACAddress: mac }];
      if (allow && !next.length) throw new Error("كده مفيش ولا جهاز هيقدر يدخل على الواي فاي.");
      await this.cmd("/api/ntwk/wlanfilterone", { data: { ID: l.ID, FrequencyBand: l.band, MACAddressControlEnabled: allow || next.length > 0, MacFilterPolicy: allow ? 1 : 0, MacFilters: next } });
    }
  },
  reboot() { return this.cmd("/api/service/reboot.cgi"); },
  async newIp() { // فصل ووصل الخط، والشركة بتدي عنوان جديد غالبًا
    const get = async () => { const w = this.arr(await this.get("/api/ntwk/wan")).filter(i => i.ID); return w.find(i => /INTERNET/i.test(i.ServiceList || "") && i.ConnectionStatus === "Connected"); };
    const o = await get(); if (!o) throw new Error("خط النت مش متصل دلوقتي."); await this.cmd("/api/ntwk/wan", { action: "pppreset", data: { ID: o.ID } });
    for (let i = 0; i < 20; i++) { await sleep(3000); const n = await soft(get()); if (n) return { changed: n.IPv4Addr && o.IPv4Addr ? n.IPv4Addr !== o.IPv4Addr : null }; }
    throw new Error("الخط لسه ما رجعش. استنى دقيقة وحدّث.");
  },
};

// ---- Huawei DN8245V ----
const ON = {
  args(s) { const o = []; for (const m of s.matchAll(/\s*(?:"((?:[^"\\]|\\.)*)"|'((?:[^'\\]|\\.)*)'|([^,]*))\s*(?:,|$)/g)) { if (m.index >= s.length) break; o.push(js(m[1] !== undefined ? m[1] : m[2] !== undefined ? m[2] : (m[3] || "").trim())); } return o; },
  calls(t, name) { return [...t.matchAll(new RegExp("new\\s+" + name + "\\s*\\(((?:[^()\"']|\"(?:[^\"\\\\]|\\\\.)*\"|'(?:[^'\\\\]|\\\\.)*')*)\\)", "g"))].map(m => this.args(m[1])); },
  token(t) { for (const p of [/id=["']hwonttoken["'][^>]*value=["']([0-9a-zA-Z]+)["']/i, /value=["']([0-9a-zA-Z]+)["'][^>]*id=["']hwonttoken["']/i, /name=["']onttoken["'][^>]*value=["']([0-9a-zA-Z]+)["']/i, /name=["']x\.X_HW_Token["'][^>]*value=["']([0-9a-zA-Z]+)["']/i]) { const m = t.match(p); if (m) return m[1]; } return ""; },
  check(r) { if (r.status === 403 || /txt_Username|txt_Password|var\s+LockLeftTime|pageName\s*=\s*['"]\/['"]/.test(r.text)) throw lost(); return r.text; },
  async get(p) { const r = await web("GET", p); if (r.status === 404) throw new RouterError("الصفحة دي مش موجودة في نسخة راوترك.", "status"); return this.check(r); },
  async cgi(page, kind, x, fields, timeout) {
    const f = "html/bbsp/" + page + "/" + page + ".asp", tk = this.token(await this.get("/" + f)); if (!tk) throw new RouterError("مقدرتش أقرا رمز الأمان من الراوتر.", "format");
    const r = await web("POST", "/html/bbsp/" + page + "/" + kind + ".cgi?" + (x ? (/^\w=/.test(x) ? x : "x=" + x) + "&" : "") + "RequestFile=" + f, { body: formEnc({ ...fields, "x.X_HW_Token": tk }), headers: { "Content-Type": "application/x-www-form-urlencoded", Referer: R.base + "/" + f }, timeout: timeout || 30 });
    const t = this.check(r), e = t.match(/errCode\s*=\s*['"]?([0-9a-fx]+)/i); if (r.status >= 400 || e && !/^(0|0x0)$/.test(e[1])) throw new RouterError("الراوتر رفض التعديل.", "status");
  },
  async login() {
    const h = await web("GET", "/"), l = h.text.match(/var\s+LockLeftTime\s*=\s*['"](\d+)/); if (l && +l[1] > 0) throw locked(+l[1]);
    const tk = ((await web("POST", "/asp/GetRandCount.asp")).text.match(/[0-9a-zA-Z]{8,}/) || [])[0]; if (!tk) throw new RouterError("نسخة الراوتر بتستخدم طريقة دخول مختلفة.", "format");
    NET.jar = { Cookie: "body:Language:english:id=-1" };
    const r = await web("POST", "/login.cgi", { body: formEnc({ UserName: R.user, PassWord: b64(utf8(R.password)), Language: "english", "x.X_HW_Token": tk }), headers: { "Content-Type": "application/x-www-form-urlencoded" } });
    if (/txt_Username|txt_Password|var\s+LockLeftTime/.test(r.text) || !/sid=/.test(NET.jar.Cookie || "") && !NET.jar.sid) throw badPass();
  },
  async live() {
    let rx = 0, tx = 0; const a = this.calls(await this.get("/html/bbsp/waninfo/waninfo_tedata.asp"), "WANStats").filter(x => x.length > 6); if (!a.length) return { down: null, up: null };
    a.forEach(x => { tx += num(x[2]) || 0; rx += num(x[6]) || 0; }); return rate(rx, tx);
  },
  async users() { const r = await web("POST", "/html/bbsp/common/GetLanUserDevInfo.asp"); return this.calls(this.check(r), "USERDevice").filter(a => a.length > 9 && isMac(a[2])).map(a => row0(a[2], { ip: a[1], name: a[9] === "--" ? "" : a[9], online: /online/i.test(a[6]), kind: /wifi|ssid|wlan/i.test(a[7] + a[3]) ? "wifi" : "lan", band: "" })); },
  async home() {
    const u = await this.users(), l = await soft(this.live(), {}), d = this.calls(await soft(this.get("/html/ssmp/deviceinfo/dslinfo.asp"), ""), "DSLInfo")[0];
    return { operator: "خط الإنترنت", type: "", online: null, users: u.filter(x => x.online).length, ...l, line: d ? { down: num(d[3]), up: num(d[2]) } : null };
  },
  async filter(kind) {
    const t = await this.get("/html/bbsp/" + kind + "/" + kind + ".asp"), v = n => (t.match(new RegExp("var\\s+" + n + "\\s*=\\s*['\"]?(\\d+)")) || [])[1], w = kind === "wlanmacfilter";
    if (v("enableFilter") === undefined) throw new RouterError("صفحة الحظر في نسختك شكلها مختلف.", "format");
    return { on: v("enableFilter") === "1", allow: v("Mode") === "1", rules: this.calls(t, "stMacFilter").filter(a => a.length > 1 && isMac(w ? a[3] : a[1])).map(a => ({ id: a[0], ssid: w ? a[1] : "", mac: MAC(w ? a[3] : a[1]) })) };
  },
  async devices() {
    const u = await this.users(), w = await soft(this.filter("wlanmacfilter")), l = await soft(this.filter("macfilter")), bl = [w, l].filter(f => f && f.on && !f.allow).flatMap(f => f.rules.map(r => r.mac));
    bl.forEach(m => { if (!u.some(x => x.mac === m)) u.push(row0(m, { online: false })); });
    return { filter: !!w || !!l, items: u.map(x => ({ ...x, blocked: bl.includes(x.mac) })) };
  },
  async block(mac, value, kind) {
    const S0 = "InternetGatewayDevice.X_HW_Security";
    if (!value) { for (const [p, x] of [["wlanmacfilter", S0 + ".WLANMacFilter"], ["macfilter", S0 + ".MacFilter"]]) { const f = await soft(this.filter(p)), r = f ? f.rules.filter(y => y.mac === mac) : []; if (r.length) await this.cgi(p, "del", x, Object.fromEntries(r.map(y => [y.id, ""]))); } return; }
    const lan = kind === "lan", p = lan ? "macfilter" : "wlanmacfilter", f = await this.filter(p);
    if (f.allow) throw new Error("الحظر عندك على وضع القايمة البيضا. غيّره من صفحة الراوتر الأول.");
    if (!f.on) { // لو فيه قواعد قديمة متوقفة، تشغيل الخاصية هيشغلها كلها
      if (f.rules.length) throw new Error("الحظر مقفول وفيه أجهزة قديمة متسجلة. شغّله من صفحة الراوتر الأول.");
      await this.cgi(p, "set", S0, lan ? { "x.MacFilterRight": 1, "x.MacFilterPolicy": 0 } : { "x.WlanMacFilterRight": 1, "x.WlanMacFilterPolicy": 0 });
    }
    if (lan) return this.cgi(p, "add", S0 + ".MacFilter", { "x.SourceMACAddress": mac, "x.DeviceAlias": "blocked" });
    for (const s of ["SSID-1", "SSID-5"]) if (!f.rules.some(r => r.mac === mac && r.ssid.toUpperCase() === s)) { try { await this.cgi(p, "add", S0 + ".WLANMacFilter", { "x.SourceMACAddress": mac, "x.DeviceName": "blocked", "x.SSIDName": s }); } catch (e) { if (s === "SSID-1" || e.kind !== "status") throw e; } }
  },
  async reboot() {
    for (const p of ["/html/ssmp/devmanage/e8cdevicemanormal.asp", "/html/ssmp/devmanage/devmanage.asp", "/html/ssmp/devmanage/e8cdevicemanage.asp", "/html/ssmp/devmanage/devicemanage.asp", "/html/ssmp/reset/reset.asp", "/html/ssmp/reboot/reboot.asp"]) {
      const t = await soft(this.get(p), ""), tk = this.token(t); if (!tk || !/ResetBoard/.test(t)) continue;
      const m = t.match(/set\.cgi\?x=([\w.]*ResetBoard)[^'"\s]*?RequestFile=([\w/.]+)/);
      try { await web("POST", p.slice(0, p.lastIndexOf("/")) + "/set.cgi?x=" + (m ? m[1] : "InternetGatewayDevice.X_HW_DEBUG.SMP.DM.ResetBoard") + "&RequestFile=" + (m ? m[2] : p.slice(1)), { body: formEnc({ "x.X_HW_Token": tk }), headers: { "Content-Type": "application/x-www-form-urlencoded", Referer: R.base + p }, timeout: 8 }); } catch (e) { if (e.kind !== "net") throw e; }
      return;
    }
    throw new Error("ملقتش أمر الريستارت في نسخة راوترك. اعمله من صفحة الراوتر الأصلية.");
  },
};

// تحديد سرعة جهاز على DN8245V: حد للسرعة + قاعدة على عنوان الجهاز في الاتجاهين
Object.assign(ON, {
  async qos() {
    const t = await this.get("/html/bbsp/qosconfig/qosconfig.asp"), e = this.calls(t, "QosSmartEnableInfo")[0]; if (!e) throw new RouterError("تحديد السرعة مش متاح في نسختك.", "status");
    return { on: e[1] === "1", up: num(e[2]) || 0, down: num(e[3]) || 0, pol: this.calls(t, "QosSmartRateItem").filter(a => a.length > 3).map(a => ({ id: a[0].split(".").pop(), rate: num(a[2]) || 0, on: a[3] === "1" })), rules: this.calls(t, "QosSmartItem").filter(a => a.length > 17).map(a => ({ id: a[0], pol: a[16], src: MAC(a[17]), dst: MAC(a[18]) })) };
  },
  async limit(mac) { const q = await this.qos(), r = q.rules.find(x => x.dst === mac), p = r && q.pol.find(x => x.id === r.pol && x.on); return p ? p.rate / 1e6 : 0; },
  async setLimit(mac, mbps) {
    const Q = "InternetGatewayDevice.QueueManagement"; let q = await this.qos(); const old = q.rules.filter(r => r.src === mac || r.dst === mac);
    if (old.length) await this.cgi("qosconfig", "del", "", Object.fromEntries(old.map(r => [r.id, ""])));
    if (!mbps) return;
    if (!q.on || !q.up || !q.down) { const d = this.calls(await soft(this.get("/html/ssmp/deviceinfo/dslinfo.asp"), ""), "DSLInfo")[0] || []; await this.cgi("qosconfig", "set", "z=" + Q, { "z.X_HW_Bandwidth": num(d[2]) || 4095, "z.X_HW_Down_Bandwidth": num(d[3]) || 36864 }); }
    const bps = Math.round(mbps * 1000) * 1000, find = async () => (await this.qos()).pol.find(p => p.rate === bps && p.on); let p = await find();
    if (!p) { await this.cgi("qosconfig", "add", "y=" + Q + ".Policer", { "y.CommittedRate": bps, "y.CommittedBurstSize": bps, "y.PeakRate": bps, "y.PeakBurstSize": bps, "y.PolicerEnable": 1 }); p = await find(); if (!p) throw new Error("الراوتر ما حفظش حد السرعة."); }
    const rule = f => this.cgi("qosconfig", "add", "x=" + Q + ".Classification", { "x.X_HW_Dircetion": "inbound", "x.ClassInterface": "ALLLAN", "x.SourceMACAddress": "", "x.DestMACAddress": "", "x.DestIP": "", "x.DestMask": "", "x.SourceIP": "", "x.SourceMask": "", "x.Protocol": -1, "x.DestPort": -1, "x.DestPortRangeMax": -1, "x.SourcePort": -1, "x.SourcePortRangeMax": -1, "x.DSCPMark": -1, "x.EthernetPriorityMark": -1, "x.X_HW_OutHardwareQueue": 0, "x.ClassPolicer": p.id, ...f });
    await rule({ "x.DestMACAddress": mac }); await sleep(300);
    try { await rule({ "x.SourceMACAddress": mac }); } catch (e) { if (e.kind !== "status") throw e; } // الرفع مش مدعوم في كل النسخ
  },
});

// ---- ZTE H168N / H188A / H288A (شكلين من السوفت وير) ----
const ZT = {
  v2: false, pem: "", tok: "",
  xml(t) {
    const o = []; const e = (t.match(/<IF_ERRORSTR>([\s\S]*?)<\/IF_ERRORSTR>/) || [])[1];
    if (/SessionTimeout/.test(e || t.slice(0, 400)) || /Frm_Username/.test(t)) throw lost();
    if (!/<ajax_response_xml_root/.test(t)) throw new RouterError("الراوتر رد برد مش مفهوم.", "format");
    if (e && e.trim() && e.trim() !== "SUCC") throw new RouterError("الراوتر رفض: " + htm(e.trim()), "status");
    for (const m of t.matchAll(/<Instance>([\s\S]*?)<\/Instance>/g)) { const d = {}; for (const p of m[1].matchAll(/<ParaName>([\s\S]*?)<\/ParaName>\s*<ParaValue\s*(?:\/>|>([\s\S]*?)<\/ParaValue>)/g)) d[p[1].trim().replace(/^OBJ_\w+_ID\./, "")] = htm(p[2] || "").trim(); o.push(d); }
    return o;
  },
  async open(page) { // لازم الصفحة تتفتح الأول عشان الراوتر يرد على بياناتها
    const r = await web("GET", this.v2 ? "/?_type=menuView&_tag=" + page + "&Menu3Location=0" : "/getpage.lua?pid=1002&nextpage=" + page + "_t.lp&Menu3Location=0");
    if (/Frm_Username|<IF_ERRORSTR>\s*SessionTimeout/.test(r.text)) throw lost();
    if (r.status === 404) throw new RouterError("الصفحة دي مش متاحة لحسابك على الراوتر.", "status");
    const one = r.text.match(/_sessionTmpToken\s*=\s*'((?:\\x[0-9a-fA-F]{2})+)'/), all = [...r.text.matchAll(/_sessionTmpToken\s*=\s*["']([^"']+)["']/g)];
    if (one || all.length) this.tok = js((one || all[all.length - 1])[1]);
  },
  url(n) { const [b, q] = n.split("?"); return (this.v2 ? "/?_type=menuData&_tag=" + b + ".lua" : "/common_page/" + b + "_lua.lua") + (q ? (this.v2 ? "&" : "?") + q : ""); },
  async data(n) { const r = await web("GET", this.url(n)); if (r.status === 404) throw new RouterError("مش متاح في نسختك.", "status"); return this.xml(r.text); },
  async read(page, ...names) { await this.open(page); const o = []; for (const n of names) o.push(await soft(this.data(n), [])); return o; },
  async write(page, n, action, fields, timeout) {
    await this.open(page); const body = formEnc({ IF_ACTION: action, ...fields, _sessionTOKEN: this.tok }), sum = hex(sha256(utf8(body)));
    const r = await web("POST", this.url(n), { body, timeout: timeout || 20, headers: { "Content-Type": "application/x-www-form-urlencoded; charset=UTF-8", Check: this.pem ? b64(rsaEncrypt(this.pem, utf8(sum))) : sum } });
    return this.xml(r.text);
  },
  async login() {
    NET.jar = {}; let h = (await web("GET", "/")).text; const F = { "Content-Type": "application/x-www-form-urlencoded" }; this.pem = "";
    const old = [...h.matchAll(/_sessionTmpToken\s*=\s*["']([^"']+)["']/g)];
    if (!/Frm_Username/.test(h) && old.length) { // لسه داخلين من قبل كده: نخرج ونبدأ نضيف
      await web("POST", "/", { headers: F, body: formEnc({ IF_LogOff: 1, sess_token: js(old[old.length - 1][1]) }) }); NET.jar = {}; h = (await web("GET", "/")).text;
    }
    let e = null; try { e = JSON.parse((await web("GET", "/?_type=loginData&_tag=login_entry")).text); } catch (x) { if (x.kind) throw x; }
    this.v2 = !!(e && e.sess_token !== undefined);
    if (this.v2) {
      if (+e.lockingTime > 0) throw locked(+e.lockingTime);
      const salt = (await web("GET", "/?_type=loginData&_tag=login_token")).text.replace(/<[^>]+>/g, "").trim();
      let d = {}; try { d = JSON.parse((await web("POST", "/?_type=loginData&_tag=login_entry", { headers: F, body: formEnc({ Username: R.user, Password: hex(sha256(utf8(R.password + salt))), _sessionTOKEN: e.sess_token, action: "login" }) })).text); } catch (x) { if (x.kind) throw x; }
      if (d.login_need_refresh !== true) { if (+d.lockingTime > 0) throw locked(+d.lockingTime); throw badPass(); }
      const p = (await web("GET", "/")).text.match(/-----BEGIN PUBLIC KEY-----[\s\S]*?-----END PUBLIC KEY-----/); if (p) this.pem = p[0].replace(/["']\s*\+\s*["']/g, "").replace(/\\n|\\|["'\s]/g, "");
      return;
    }
    const lk = h.match(/DiaplayLockTime\s*=\s*"?(\d+)/); if (lk && +lk[1] > 0) throw locked(+lk[1]);
    if (!/Frm_Username/.test(h)) throw new RouterError("نسخة الراوتر بتستخدم طريقة دخول مختلفة.", "format");
    const lit = h.match(/addParameter\("_sessionTOKEN",\s*"([^"]+)"\)/), all = [...h.matchAll(/_sessionTmpToken\s*=\s*["']([^"']+)["']/g)], t = lit ? lit[1] : all.length ? js(all[all.length - 1][1]) : "";
    const salt = (await web("GET", "/function_module/login_module/login_page/logintoken_lua.lua")).text.replace(/<[^>]+>/g, "").trim();
    await web("POST", "/", { headers: F, body: formEnc({ Username: R.user, Password: hex(sha256(utf8(R.password + salt))), action: "login", ...(t ? { _sessionTOKEN: t } : {}) }) });
    const a = (await web("GET", "/")).text;
    if (/Another user is configuring/i.test(a)) throw new RouterError("فيه حد تاني فاتح صفحة الراوتر. اقفلها وجرب تاني.", "busy");
    if (/Frm_Username/.test(a)) { const l2 = a.match(/DiaplayLockTime\s*=\s*"?(\d+)/); if (l2 && +l2[1] > 0) { R.password = null; throw locked(+l2[1]); } throw badPass(); }
  },
  async live() {
    const [w, l] = this.v2 ? await this.read("localNetStatus", "wlan_status_lua", "eth_lanstatus_lua") : await this.read("Localnet_LocalnetStatusUser", "wlanStatus", "lanStatus").then(async r => r[0].length + r[1].length ? r : this.read("Localnet_LocalnetStatusAd", "wlanStatus", "lanStatus"));
    const s = (a, k) => a.reduce((n, i) => n + (num(i[k]) || 0), 0); if (!w.length && !l.length) return { down: null, up: null };
    return rate(s(w, "TotalBytesSent") + s(l, "BytesSent"), s(w, "TotalBytesReceived") + s(l, "BytesReceived"));
  },
  async online() {
    const m = new Map(), put = (a, kind) => a.forEach(i => { const x = i.MACAddress || i.MACAddr; if (isMac(x) && !m.has(MAC(x))) { const port = i.AliasName || i.PhyPortName || ""; m.set(MAC(x), row0(x, { name: i.HostName || "", ip: i.IPAddress || i.IPAddr || "", kind: kind || (/ssid|wlan/i.test(port) ? "wifi" : "lan"), band: /5/.test(port) && /ssid/i.test(port) ? "5G" : "" })); } });
    if (this.v2) { const [a] = await this.read("homePage", "wlan_homepage_lua?InstNum=50"); put(a, "wifi"); const [d] = await this.read("lanMgrIpv4", "dhcp4s_dhcphostinfo_m"); put(d); }
    else { let [a, b] = await this.read("home", "home_wlanDevice", "home_lanDevice"); if (!a.length && !b.length) [a, b] = await this.read("Localnet_LocalnetStatusAd", "Localnet_WLAN_AccessDev", "home_lanDevice"); put(a, "wifi"); put(b, "lan"); }
    return [...m.values()];
  },
  async home() {
    const u = await this.online(), l = await soft(this.live(), {}), [d] = this.v2 ? await this.read("dslWanStatus", "dsl_interface_status_lua") : await this.read("Internet_AdminInternetStatus_DSL", "internet_dsl_interface"), x = d.find(i => i.Downstream_current_rate !== undefined);
    return { operator: "خط الإنترنت", type: "", online: null, users: u.length, ...l, line: x ? { down: num(x.Downstream_current_rate), up: num(x.Upstream_current_rate), max: num(x.Downstream_max_rate), snr: num(x.Downstream_noise_margin) === null ? null : num(x.Downstream_noise_margin) / 10 } : null };
  },
  async acl() { const r = this.v2 ? await this.read("wlanAdvanced", "wlan_macfilteraclpolicy_lua", "wlan_macfilterrule_m") : await this.read("Localnet_WlanAdvanced", "Localnet_WlanAdvanced_MACFilterACLPolicy", "Localnet_WlanAdvanced_MACFilterRule"); return { pol: r[0].filter(p => p._InstID && p.ACLPolicy), rules: r[1].filter(i => isMac(i.MACAddress)).map(i => ({ id: i._OBJ_InstID || i._InstID, mac: MAC(i.MACAddress), ap: i.Interface })) }; },
  isCut: r => r.FilterMode === "NotAllowed" && String(r.Week) === "127" && +r.StartHour === 0 && +r.StartMin === 0 && +r.EndHour === 23 && +r.EndMin === 59,
  async devices() {
    const u = await this.online(), a = await soft(this.acl()), ban = a ? a.pol.filter(p => p.ACLPolicy === "Ban").map(p => p._InstID) : [], bl = a ? a.rules.filter(r => ban.includes(r.ap)).map(r => r.mac) : [];
    [...new Set(bl)].forEach(m => { if (!u.some(x => x.mac === m)) u.push(row0(m, { online: false })); });
    return { filter: !!a && a.pol.length > 0, items: u.map(x => ({ ...x, blocked: bl.includes(x.mac) })) };
  },
  async block(mac, value) {
    const P = this.v2 ? "wlanAdvanced" : "Localnet_WlanAdvanced", rn = this.v2 ? "wlan_macfilterrule_m" : "Localnet_WlanAdvanced_MACFilterRule", pn = this.v2 ? "wlan_macfilteraclpolicy_lua" : "Localnet_WlanAdvanced_MACFilterACLPolicy", K = this.v2 ? "OBJ_ACLCFG_ID." : "", I = this.v2 ? "OBJ_ACLCFG_ID._OBJ_InstID" : "_InstID", a = await this.acl();
    if (!value) { for (const r of a.rules.filter(x => x.mac === mac)) await this.write(P, rn, "Delete", { [I]: r.id }); return; }
    const use = a.pol.filter(p => p.ACLPolicy === "Disabled" || p.ACLPolicy === "Ban"); if (!use.length) throw new Error("الحظر عندك على وضع القايمة البيضا. غيّره من صفحة الراوتر الأول.");
    // تشغيل الحظر على شبكة فيها قواعد قديمة متوقفة هيحظر أجهزتها كمان
    const old = a.rules.filter(r => r.mac !== mac && use.some(p => p.ACLPolicy === "Disabled" && p._InstID === r.ap)); if (old.length) throw new Error("فيه أجهزة قديمة متسجلة في قايمة الحظر وهي مقفولة. راجعها من صفحة الراوتر الأول.");
    for (const p of use) if (!a.rules.some(r => r.mac === mac && r.ap === p._InstID)) await this.write(P, rn, "Apply", { [I]: "-1", [K + "MACAddress"]: mac, [K + "Name"]: "blocked", [K + "Interface"]: p._InstID });
    if (use.some(p => p.ACLPolicy === "Disabled")) { const f = { _InstNum: a.pol.length }; a.pol.forEach((p, i) => { f["_InstID_" + i] = p._InstID; f["ACLPolicy_" + i] = p.ACLPolicy === "Disabled" ? "Ban" : p.ACLPolicy; }); await this.write(P, pn, "Apply", f); }
  },
  async rules(mac) { if (this.v2) return null; const r = await this.read("Internet_Parent_Ctrl", "ParentCtrl"); return r[0].filter(x => MAC(x.ChildId) === mac); },
  async cut(mac, value) {
    const old = (await this.rules(mac)).filter(this.isCut); for (const r of old) await this.write("Internet_Parent_Ctrl", "ParentCtrl", "Delete", { _InstID: r._InstID });
    if (value) await this.write("Internet_Parent_Ctrl", "ParentCtrl", "Apply", { Enable: 1, _InstID: "-1", ChildId: mac, Week: 127, Name: "cut" + mac.slice(-5).replace(":", ""), StartHour: 0, StartMin: 0, EndHour: 23, EndMin: 59, FilterMode: "NotAllowed" });
  },
  async aps() {
    const N = "Localnet_WlanBasicAd_WLANSSIDConf_EncryOption"; let a, pg;
    if (this.v2) { pg = "wlanBasic"; [a] = await this.read(pg, "wlan_sssidconf_lua"); } else for (pg of ["Localnet_WlanBasicAd", "Localnet_WlanBasicUser"]) { try { [a] = await this.read(pg, N); } catch (e) { if (e.kind !== "status") throw e; a = []; } if (a.length) break; }
    return { pg, n: this.v2 ? "wlan_sssidconf_lua" : N, aps: a.filter(i => i.ESSID !== undefined && i._InstID), psk: a.filter(i => /\.PSK\d+$/.test(i._InstID || "")) };
  },
  async wifi() { const a = await this.aps(); if (!a.aps.length) throw new RouterError("مقدرتش أقرا شبكات الواي فاي من نسخة راوترك.", "format"); return { merged: false, minutes: 0, aps: a.aps.filter(i => i.Enable === "1").map(i => { const p = a.psk.find(k => k._InstID.startsWith(i._InstID + ".")); return { id: i._InstID, ssid: i.ESSID, off: false, enc: i.BeaconType || "", hidden: i.ESSIDHideEnable === "1", key: p && p.KeyPassphrase ? p.KeyPassphrase : "", label: i.Alias || i._InstID }; }) }; },
  async wifiSave(id, ssid, key) {
    const a = await this.aps(), i = a.aps.find(x => x._InstID === id); if (!i) throw new Error("الشبكة دي مش موجودة."); if (/^None$/i.test(i.BeaconType || "")) throw new Error("الشبكة دي من غير باسورد. اقفلها بباسورد من صفحة الراوتر الأول.");
    const f = { _InstID: id, Enable: i.Enable, ESSID: ssid, ESSIDHideEnable: i.ESSIDHideEnable || "0" }; if (i.BeaconType) f.BeaconType = i.BeaconType;
    if (this.v2) f.KeyPassphrase = key; else { for (const k of ["WPAAuthMode", "11iAuthMode", "WPAEncryptType", "11iEncryptType", "MaxUserNum"]) if (i[k] !== undefined) f[k] = i[k]; const p = a.psk.find(k => k._InstID.startsWith(id + ".")); f._InstID_PSK = p ? p._InstID : id + ".PSK1"; f._PSKCONIG = "Y"; f._EAPCONIG = "N"; f.KeyPassphrase = key; f.Switch_KeyPassType = "0"; }
    try { await this.write(a.pg, a.n, "Apply", f); } catch (e) { if (e.kind !== "net") throw e; }
  },
  async reboot() { try { if (this.v2) await this.write("rebootAndReset", "devmgr_restartmgr_lua", "Restart", {}, 8); else await this.write("ManagDiag_DeviceManag", "deviceManag", "Restart", {}, 8); } catch (e) { if (e.kind !== "net") throw e; } },
};

// ---- TP-Link VN020-F3 وعيلتها (تجريبي: متجرب على راوتر وهمي بس) ----
const modpow = (m, E, N) => { let r = 1n; m %= N; while (E > 0n) { if (E & 1n) r = r * m % N; m = m * m % N; E >>= 1n; } return r; };
const TP = {
  Z: "0,0,0,0,0,0", mode: "", k: null, tok: "", aes: null, page: "", no: new Set(),
  // المفتاح العام بيقول لنا الراوتر بيستخدم أنهي طريقة دخول، من غير ما نبعت الباسورد
  async probe() {
    const get = async (m, p, body) => {
      for (let i = 0; i < 2; i++) try { const r = await web(m, p, { body, timeout: 8, headers: { "Content-Type": "text/plain" } }); if (r.status !== 500 || i) { const f = k => (r.text.match(new RegExp("\\b" + k + "[\"']?\\s*[:=]\\s*[\"']?([0-9a-fA-F]+)")) || [])[1], nn = f("nn"), ee = f("ee"); return nn && ee && nn.length >= 128 ? { nn, ee, seq: f("seq") } : null; } } catch (e) { if (i) return null; await sleep(300); }
      return null;
    };
    this.k = null; let k;
    if ((k = await get("POST", "/cgi/getGDPRParm")) && k.seq) { this.k = k; this.mode = "act"; return true; }
    if ((k = await get("POST", "/cgi/getParm") || await get("GET", "/cgi/getParm"))) {
      this.k = k; this.mode = "plain"; if (!k.seq) return true;
      let src = this.page; for (const p of ["/js/lib.js", "/js/encrypt.js"]) try { const r = await web("GET", p, { timeout: 8 }); if (r.status === 200) src += r.text; } catch (e) {}
      if (/cgi_gdpr/.test(src)) this.mode = "query"; return true;
    }
    if ((k = await get("POST", "/cgi?8", "[/cgi/getParm#" + this.Z + "#" + this.Z + "]0,0\r\n")) && k.seq) { this.k = k; this.mode = "old"; return true; }
    return false;
  },
  rsa(bytes, pkcs) {
    const { nn, ee } = this.k, size = nn.length / 2, N = BigInt("0x" + nn), E = BigInt("0x" + ee); let o = "";
    if (pkcs) { const n = size - bytes.length - 3; if (n < 8) throw new Error("الباسورد ده أطول من اللي الراوتر بيقبله."); let pad = []; while (pad.length < n) pad = pad.concat(random(32).filter(x => x)); return modpow(BigInt("0x" + hex([0, 2, ...pad.slice(0, n), 0, ...bytes])), E, N).toString(16).padStart(nn.length, "0"); }
    for (let i = 0; i < bytes.length; i += size) { const b = bytes.slice(i, i + size); while (b.length < size) b.push(0); o += modpow(BigInt("0x" + hex(b)), E, N).toString(16).padStart(nn.length, "0"); }
    return o;
  },
  seal(s, full) { const d = Native.aesEnc(this.aes.key, this.aes.iv, s); return { d, sign: this.rsa(utf8((full ? "key=" + this.aes.key + "&iv=" + this.aes.iv + "&" : "") + "h=" + this.aes.h + "&s=" + (+this.k.seq + d.length))) }; },
  async raw(types, body, full) {
    const headers = { "Content-Type": "text/plain", ...(this.tok ? { TokenID: this.tok } : {}) };
    if (this.mode === "plain") return web("POST", "/cgi?" + types, { body, headers });
    const e = this.seal(types + "\r\n" + body, full || this.mode === "old"), r = await web("POST", "/cgi_gdpr", { body: "sign=" + e.sign + "\r\ndata=" + e.d + "\r\n", headers });
    if (r.status !== 200) return r;
    const t = Native.aesDec(this.aes.key, this.aes.iv, r.text.trim()); return t === null || t === undefined ? { status: 401, text: "" } : { status: 200, text: t };
  },
  async login() {
    NET.jar = {}; this.tok = ""; if (!R.live) this.no.clear();
    if (!await this.probe()) throw new RouterError("نسخة الراوتر بتستخدم طريقة دخول مختلفة.", "format");
    const dig = () => random(16).map(x => x % 10).join(""), pw = R.password; this.aes = { key: dig(), iv: dig(), h: Native.md5(R.user + pw) }; let r;
    const act = a => this.raw("8", "[/cgi/login#" + this.Z + "#" + this.Z + "]0,2\r\n" + a.join("\r\n") + "\r\n", true);
    if (this.mode === "plain") r = await web("POST", "/cgi/login?UserName=" + this.rsa(utf8(R.user), true) + "&Passwd=" + this.rsa(utf8(b64(utf8(pw))), true) + "&Action=1&LoginStatus=0", { headers: { "Content-Type": "text/plain" } });
    else if (this.mode === "query") { const e = this.seal(R.user + "\n" + pw, true); r = await web("POST", "/cgi/login?data=" + encodeURIComponent(e.d) + "&sign=" + e.sign + "&Action=1&LoginStatus=0&isMobile=0", { headers: { "Content-Type": "text/plain" } }); }
    else if (this.mode === "act") r = await act(["UserName=" + R.user, "Passwd=" + b64(utf8(pw))]);
    else r = await act(["username=" + R.user, "password=" + pw]);
    const v = k => num((r.text.match(new RegExp(k + "[\"']?\\s*[:=]\\s*[\"']?(-?\\d+)")) || [])[1]), code = v("\\$\\.ret") !== null ? v("\\$\\.ret") : v("\\[error\\]") !== null ? v("\\[error\\]") : num((r.text.match(/\[error\](-?\d+)/) || [])[1]);
    DIAG.push("login " + this.mode + " " + r.status + " ret=" + code);
    const wait = v("currForbidTime"), tries = v("currAuthTimes");
    if (code && wait > 0) { R.password = null; PENDING = null; throw locked(wait); }
    if (code === 71233 || code && tries > 0) throw badPass();
    if (r.status !== 200 || code) throw new RouterError("الراوتر رفض الدخول (" + (code || r.status) + "). لو صفحة الراوتر مفتوحة عند حد، اقفلها وجرب.", "busy");
    const h = (await web("GET", "/")).text; this.tok = (h.match(/var\s+token\s*=\s*["']([^"']+)["']/) || [])[1] || "";
    try { await this.acts([{ t: 1, o: "IGD_DEV_INFO" }]); } catch (e) { DIAG.push("check " + e.kind); throw e.kind === "net" ? e : new RouterError("الراوتر قبل الدخول بس ما ردش على البيانات. انسخ التقرير وابعته في الشات.", "format"); }
  },
  async acts(list) {
    const edit = list.some(a => a.t > 1 && a.t < 5), types = list.map(a => a.t).join("&"), body = list.map((a, i) => { const f = a.a ? Object.keys(a.a).map(k => k + "=" + a.a[k]) : []; if (f.some(x => /[\r\n]/.test(x))) throw new Error("النص فيه سطر جديد."); return "[" + a.o + "#" + (a.s || this.Z) + "#" + this.Z + "]" + i + "," + f.length + "\r\n" + f.join("\r\n") + "\r\n"; }).join("");
    let r; // القراية بس هي اللي بتتعاد، التعديل بيتبعت مرة واحدة
    for (let i = 0; ; i++) { try { r = await this.raw(types, body); } catch (e) { if (edit || e.kind !== "net" || i > 1 || list[0].t === 7) throw e; await sleep(400); continue; } if (edit || i > 1 || ![500, 406].includes(r.status)) break; await sleep(300); }
    if ([401, 403, 406, 500].includes(r.status)) throw lost();
    const er = num((r.text.match(/\[error\](-?\d+)/) || [])[1]); if ([71145, -40101, -40102, -40103, -40104, -40401].includes(er)) throw lost();
    if (r.status >= 400 || er) throw new RouterError("الراوتر رفض الأمر (" + (er || r.status) + ").", "status");
    const out = list.map(() => []); let it = null;
    for (const l of r.text.split(/\r?\n/)) {
      const m = l.match(/^\[(\d+(?:,\d+){5})\](\d+)/), q = l.indexOf("=");
      if (m) { it = { stack: m[1] }; if (out[+m[2]]) out[+m[2]].push(it); } else if (l[0] === "[") it = null; else if (it && q > 0) it[l.slice(0, q).toLowerCase()] = l.slice(q + 1);
    }
    return out;
  },
  async opt(o, t = 5) { // حاجات مش موجودة في كل النسخ: لو اترفضت مرة ما نسألش عنها تاني
    if (this.no.has(o)) return [];
    try { return (await this.acts([{ t, o }]))[0]; } catch (e) { if (e.kind !== "status" && !(e.kind === "denied" && R.again)) throw e; this.no.add(o); return []; }
  },
  async hosts() {
    const st = {}; for (const s of await this.opt("STAT_ENTRY")) if (isMac(s.macaddress)) st[MAC(s.macaddress)] = (num(s.totalbytesrx) || 0) + (num(s.totalbytestx) || 0);
    return (await this.acts([{ t: 5, o: "LAN_HOST_ENTRY" }]))[0].filter(h => isMac(h.macaddress)).map(h => row0(h.macaddress, { name: /^(unknown|--)?$/i.test(h.hostname || "") ? "" : h.hostname, ip: h.ipaddress || "", online: h.active !== "0", kind: h.x_tp_conntype === "0" ? "lan" : "wifi", band: { 1: "2.4G", 2: "2.4G", 3: "5G", 4: "5G" }[h.x_tp_conntype] || "", used: st[MAC(h.macaddress)] === undefined ? null : st[MAC(h.macaddress)] }));
  },
  async live() { const s = await this.opt("STAT_ENTRY"); if (!s.length) return { down: null, up: null }; const f = k => s.reduce((n, i) => n + (num(i[k]) || 0), 0); return rate(f("totalbytesrx"), f("totalbytestx")); },
  async home() {
    const u = await this.hosts(), w = [...await this.opt("WAN_PPP_CONN"), ...await this.opt("WAN_IP_CONN")].filter(i => i.connectionstatus && i.enable !== "0"), d = (await this.opt("WAN_DSL_INTF_CFG"))[0], l = await soft(this.live(), {}), t = v => num(v) === null ? null : num(v) / 10;
    return { operator: "خط الإنترنت", type: "", online: w.length ? w.some(i => i.connectionstatus === "Connected") : null, users: u.filter(x => x.online).length, ...l, line: d && num(d.downstreamcurrrate) ? { down: num(d.downstreamcurrrate), up: num(d.upstreamcurrrate), max: num(d.downstreammaxrate), snr: t(d.downstreamnoisemargin) } : null };
  },
  async devices() { return { filter: false, items: (await this.hosts()).map(x => ({ ...x, blocked: false })) }; },
  // وقف النت: قاعدة في جدار حماية الراوتر على عنوان الجهاز
  async wall() { const [f, h, r] = [await this.opt("FIREWALL", 1), await this.opt("INTERNAL_HOST"), await this.opt("RULE")]; if (!f[0] || f[0].enable === undefined || this.no.has("RULE") || this.no.has("INTERNAL_HOST")) return null; const own = x => !x.isparentctrl || x.isparentctrl === "0"; return { on: f[0].enable === "1", allow: f[0].defaultaction === "1", f: f[0], hosts: h.filter(own), rules: r.filter(own) }; },
  isCut: r => r.enable === "1" && r.action === "1" && !r.externalhostref && !r.scheduleref && r.live,
  async rules(mac) { const w = await this.wall(); if (!w) return null; const n = w.hosts.filter(h => MAC(h.mac) === mac).map(h => h.entryname); return w.rules.filter(r => n.includes(r.internalhostref)).map(r => ({ ...r, live: w.on && !w.allow })); },
  async cut(mac, value) {
    const w = await this.wall(); if (!w) throw new Error("وقف النت مش متاح في نسخة راوترك.");
    if (w.on && w.allow) throw new Error("جدار الحماية عندك على وضع القايمة البيضا. غيّره من صفحة الراوتر الأول.");
    const mine = w.hosts.filter(h => MAC(h.mac) === mac), names = mine.map(h => h.entryname);
    if (!value) { for (const r of w.rules.filter(r => names.includes(r.internalhostref) && this.isCut({ ...r, live: true }))) await this.acts([{ t: 4, o: "RULE", s: r.stack }]); for (const h of mine.filter(h => /^app/.test(h.entryname))) try { await this.acts([{ t: 4, o: "INTERNAL_HOST", s: h.stack }]); } catch (e) { if (e.kind !== "status") throw e; } return; }
    if (!w.on && w.rules.some(r => r.enable === "1")) throw new Error("جدار الحماية مقفول وفيه قواعد قديمة متسجلة. راجعها من صفحة الراوتر الأول.");
    if ((await this.rules(mac)).some(this.isCut)) return;
    const id = mac.replace(/:/g, "").slice(-8); let n = (mine.find(h => (h.type === undefined || h.type === "1") && (!h.portstart || h.portstart === "1" || h.portstart === "0")) || {}).entryname;
    if (!n) { n = "app" + id; await this.acts([{ t: 3, o: "INTERNAL_HOST", a: { entryName: n, type: 1, mac, portStart: 1, portEnd: 65535 } }]); }
    await this.acts([{ t: 3, o: "RULE", a: { ruleName: "app" + id, enable: 1, action: 1, direction: 1, protocol: 3, internalHostRef: n, externalHostRef: "", scheduleRef: "" } }]);
    if (!w.on) {
      const net = () => new Promise(ok => Native.speed("ping", (e, b, ms) => ok(!e))), was = await net();
      await this.acts([{ t: 2, o: "FIREWALL", a: { enable: 1, defaultAction: 0 } }]); await sleep(1500);
      if (was && !await net() && !await net()) { await this.acts([{ t: 2, o: "FIREWALL", a: { enable: 0 } }]); await this.cut(mac, false); throw new Error("جدار حماية الراوتر قفل النت عن موبايلك كمان، فرجعت كل حاجة زي ما كانت."); }
    }
  },
  async aps() { return (await this.acts([{ t: 5, o: "LAN_WLAN" }]))[0].filter(w => w.ssid); },
  async wifi() { const a = await this.aps(); if (!a.length) throw new RouterError("مقدرتش أقرا شبكات الواي فاي من نسخة راوترك.", "format"); return { merged: false, minutes: 0, aps: a.filter(w => w.enable !== "0").map(w => { const five = w.x_tp_band ? /^5/.test(w.x_tp_band) : w.stack.split(",")[1] === "2", p = w.x_tp_presharedkey; return { id: w.stack.replace(/,/g, "."), ssid: w.ssid, off: false, enc: w.beacontype || "", hidden: w.ssidadvertisementenabled === "0", key: p && !/^\*+$/.test(p) ? p : /^(None|Basic)$/i.test(w.beacontype || "") ? "" : null, label: five ? "5 جيجا" : "2.4 جيجا" }; }) }; },
  async wifiSave(id, ssid, key) {
    const w = (await this.aps()).find(x => x.stack === id.replace(/\./g, ",")); if (!w) throw new Error("الشبكة دي مش موجودة.");
    const M = { WPA: ["WPA"], "11i": ["IEEE11i"], WPAand11i: ["WPA", "IEEE11i"], WPA3: ["WPA3"], WPA3and11i: ["WPA3", "IEEE11i"] }[w.beacontype]; if (!M || M.some(p => /^EAP/.test(w[p.toLowerCase() + "authenticationmode"] || ""))) throw new Error("نوع حماية الشبكة دي ما بيتغيرش من هنا. غيّره من صفحة الراوتر.");
    const a = { SSID: ssid, BeaconType: w.beacontype }; for (const k of [...M.flatMap(p => [p + "AuthenticationMode", p + "EncryptionModes"]), "X_TP_GroupKeyUpdateInterval"]) if (w[k.toLowerCase()]) a[k] = w[k.toLowerCase()]; a.X_TP_PreSharedKey = key;
    try { await this.acts([{ t: 2, o: "LAN_WLAN", s: w.stack, a }]); } catch (e) { if (e.kind !== "net") throw e; }
  },
  async reboot() { try { await this.acts([{ t: 7, o: "ACT_REBOOT" }]); } catch (e) { if (e.kind !== "net") throw e; } },
};

const KINDS = {
  g5: { title: "ZTE 5G و4G بشريحة (G5TS وعيلته)", caps: { sim: 1, bind: 1, cut: 1, rules: 1, guest: 1, wifi: 1, hw: 1 } },
  zte: { title: "ZTE H168N / H188A / H288A", d: ZT, caps: { wifi: 1, cut: 1 } },
  hg: { title: "Huawei HG630 V2 / HG633 / DG8045", d: HW, caps: { newip: 1 } },
  dn: { title: "Huawei DN8245V", d: ON, caps: {} },
  tp: { title: "TP-Link VN020-F3 (تجريبي)", d: TP, caps: { wifi: 1, cut: 1, beta: 1 } },
};
async function detect(kind, hosts) {
  let seen = "", up = false;
  for (const h of hosts) for (const s of ["https://", "http://"]) {
    const base = s + h; let t; NET.jar = {}; NET.last = null;
    try { t = (await web("GET", "/", { base, timeout: 6 })).text; } catch (e) { continue; }
    up = true; R.base = base; R.host = h;
    const k = /name="csrf_param"/.test(t) ? "hg" : /GetRandCount\.asp|LockLeftTime|txt_Username|hwonttoken/.test(t) ? "dn" : /Frm_Username|logintoken_lua|_sessionTmpToken|_type=loginData|ZXHN/.test(t) ? "zte" : "";
    if (k && (!kind || kind === k)) return k;
    if (kind && k) seen = k;
    const link = /tp-?link|VN020|encrypt\.js|oid_str\.js|\/cgi\/(getParm|login)/i.test(t);
    if (!k && (kind === "tp" || !kind && link)) { TP.page = t; if (await TP.probe()) return "tp"; }
    if (!k && (!kind || kind === "g5")) { try { const i = await post(ZERO, "zwrt_web", "web_login_info", {}); if (i.zte_web_sault || i.salt) return "g5"; } catch (e) {} }
    if (!k && (!kind || kind === "zte")) { try { if (JSON.parse((await web("GET", "/?_type=loginData&_tag=login_entry", { timeout: 6 })).text).sess_token !== undefined) return "zte"; } catch (e) {} }
    if (!k && !kind && !link) { TP.page = t; if (await TP.probe()) return "tp"; }
    if (link) seen = "tp";
  }
  if (!up) throw new RouterError("مفيش راوتر رد. اتأكد إنك على الواي فاي بتاعه، وإن عنوانه صح.", "net");
  if (seen === "tp") throw new RouterError("ده راوتر TP-Link بس بطريقة دخول مختلفة عن VN020. انسخ التقرير وابعته في الشات عشان أضيفه.", "unknown");
  if (KINDS[seen]) throw new RouterError("الراوتر ده شكله " + KINDS[seen].title + ". غيّر النوع وجرب.", "unknown");
  throw new RouterError("الموديل ده مش معروف للبرنامج لسه. ابعت اسمه من الاستيكر عشان أضيفه.", "unknown");
}

// ===== أوامر الواجهة =====
let PENDING = null;
const API = {
  async start(a) {
    const kinds = Object.keys(KINDS).map(k => [k, KINDS[k].title]), last = ALL.last, need = { need: true, kinds, last };
    // لسه داخلين: نكمل على نفس الجلسة، ولو خلصت بتتجدد لوحدها
    if (!a.password && R.live && R.password) return { need: false, kind: R.kind, title: KINDS[R.kind].title, caps: KINDS[R.kind].caps };
    R.live = false;
    if (a.password) PENDING = a; else if (PENDING) a = PENDING; // لو الراوتر ما ردش أول مرة، ما نطلبش الباسورد تاني
    if (typeof TEST_PW === "string" && !a.password) a = { password: TEST_PW, remember: true };
    if (a.password) { R.password = a.password; R.user = (a.user || "").trim() || "admin"; }
    else if (!R.password && Keychain.contains(KEY_PW) && last) { R.password = Keychain.get(KEY_PW); R.user = last.user; }
    if (!R.password) return need;
    const host = a.password ? (a.host || "").trim() : last.host, kind = a.password ? a.kind || "" : last.kind;
    if (host && !(typeof TEST_HOST === "string" && host === TEST_HOST) && !/^(10|192\.168|172\.(1[6-9]|2\d|3[01]))(\.\d{1,3}){2,3}$/.test(host)) throw new RouterError("عنوان الراوتر مش صحيح. زي 192.168.1.1", "unknown");
    R.sid = R.key = R.token = null; R.denied.clear(); NET.jar = {}; NET.last = null;
    const own = typeof TEST_HOST === "string" ? TEST_HOST : Phone.ip() ? Phone.ip().replace(/\.\d+$/, ".1") : "", hosts = host ? [host] : [...new Set([...(own ? [own] : []), ...HOSTS])];
    try { R.kind = await detect(kind, hosts); }
    catch (e) { if (e.kind !== "net" || !a.password) throw e; await sleep(4000); R.kind = await detect(kind, hosts); } // أول مرة: مستنيين موافقة إذن الشبكة المحلية
    if (R.kind === "g5") await login(); else await KINDS[R.kind].d.login(); // الباسورد المحفوظ ما بيتمسحش لو الدخول فشل
    PENDING = null;
    if (a.password && a.remember) Keychain.set(KEY_PW, a.password);
    R.live = true; site(); return { need: false, kind: R.kind, title: KINDS[R.kind].title, caps: KINDS[R.kind].caps };
  },
  async logout() { try { if (R.kind === "g5" && R.sid) await post(R.sid, "zwrt_web", "web_logout", {}); } catch (e) {} if (Keychain.contains(KEY_PW)) Keychain.remove(KEY_PW); R.sid = R.password = R.key = null; R.live = false; return {}; },
  async kinds() { return { kinds: Object.keys(KINDS).map(k => [k, KINDS[k].title]), last: ALL.last }; },
  async live() { const d = await call("zwrt_data", "get_wwandst", { ...WEB, type: 4 }); return { down: num(d.real_rx_speed), up: num(d.real_tx_speed) }; },
  async home() {
    const net = await soft(call("zte_nwinfo_api", "nwinfo_get_netinfo"), {});
    const month = await soft(call("zwrt_data", "get_wwandst", { ...WEB, type: 2 }), {});
    const live = await soft(call("zwrt_data", "get_wwandst", { ...WEB, type: 4 }), {});
    const users = await soft(call("zwrt_router.api", "router_get_user_list_num"), {});
    const temp = await soft(call("zwrt_bsp.thermal", "get_cpu_temp"), {});
    const wan = await soft(call("zwrt_data", "get_wwaniface", WEB));
    const cap = await soft(call("zwrt_wms", "zwrt_wms_get_wms_capacity"), {});
    const clear = await soft(call("zwrt_data", "get_wwandst_clearday", WEB), {});
    const nr = num(net.nr5g_rsrp), lte = num(net.lte_rsrp);
    return {
      operator: net.network_provider_fullname || net.network_provider || "", type: net.network_type || "", bars: num(net.signalbar),
      band5: net.nr5g_action_band || "", band4: net.wan_active_band || "",
      nr: nr !== null && nr < 0 ? { rsrp: nr, rsrq: num(net.nr5g_rsrq), snr: num(net.nr5g_snr), pci: net.nr5g_pci, ch: net.nr5g_action_channel } : null,
      lte: lte !== null && lte < 0 ? { rsrp: lte, rsrq: num(net.lte_rsrq), snr: num(net.lte_snr), pci: net.lte_pci, ch: net.wan_active_channel } : null,
      month: num(month.month_rx_bytes) === null ? null : num(month.month_rx_bytes) + (num(month.month_tx_bytes) || 0),
      down: num(live.real_rx_speed), up: num(live.real_tx_speed), users: num(users.access_total_num), temp: num(temp.cpuss_temp),
      online: wan ? connected(wan) : null, data: wan ? on(wan.enable) || on(wan.connect_mode) && connected(wan) : null, unread: num(cap.sms_dev_unread_num) || 0,
      clear: on(clear.enable) ? num(clear.clearday) : null, pack: S.pack,
    };
  },
  async setPack({ gb, day }) {
    if (!(gb >= 0 && gb <= 100000)) throw new Error("حجم الباقة مش صحيح.");
    if (day !== null) { if (!(day >= 1 && day <= 31)) throw new Error("يوم التجديد لازم يكون من 1 لـ 31."); await call("zwrt_data", "set_wwandst_clearday", { ...WEB, enable: 1, clearday: day }); }
    S.pack = gb; save(); return {};
  },
  async setData({ value }) { await call("zwrt_data", "set_wwaniface", { ...WEB, enable: value ? 1 : 0 }); await sleep(3000); return {}; },

  async devices() {
    const w = list((await call("zwrt_router.api", "router_wireless_access_list", { start_id: 1, end_id: 64 })).wireless_access_list_info);
    const l = list((await soft(call("zwrt_router.api", "router_lan_access_list"), {})).lan_access_list_info);
    const o = list((await soft(call("zwrt_router.api", "router_offline_list", { start_id: 1, end_id: 64 }), {})).offline_list_info);
    const f = await soft(filterState()), b = await soft(binds()), c = await soft(call("zwrt_router.api", "router_get_macs_setted_pctrl"), {});
    const blocked = f && f.mode === "deny" ? f.macs : [], allow = f && f.mode === "allow" ? f.macs : null, ruled = list(c.macs).map(MAC), out = new Map();
    const add = (d, kind, online) => {
      const mac = MAC(d.mac_address); if (!mac || out.has(mac) && !online) return;
      out.set(mac, { mac, name: d.hostname || "", ip: d.ip_address || "", kind, online, band: d.interface_type || "", since: num(d.duration_time), at: online ? d.access_time || "" : d.offline_time || "" });
    };
    w.forEach(d => add(d, "wifi", true)); l.forEach(d => add(d, "lan", true)); o.forEach(d => add(d, "", false));
    blocked.forEach(m => { if (!out.has(m)) out.set(m, { mac: m, name: "", ip: "", kind: "wifi", online: false, band: "", since: null, at: "" }); });
    const first = !S.known, fresh = new Set();
    if (first) S.known = [...out.keys()]; else for (const m of out.keys()) if (!S.known.includes(m)) fresh.add(m);
    if (first) save();
    autoMe([...out.values()]); save();
    return { me: S.me, filter: !!f, bindable: !!b, items: [...out.values()].map(d => ({ ...d, fresh: fresh.has(d.mac), blocked: allow ? !allow.includes(d.mac) : blocked.includes(d.mac), fixed: ((b || []).find(x => x.mac === d.mac) || {}).ip || "", ruled: ruled.includes(d.mac) })) };
  },
  async setMe({ mac }) { S.me = MAC(mac); save(); return {}; },
  async approve({ mac }) { S.known = [...new Set([...(S.known || []), MAC(mac)])]; save(); return {}; },
  async rename({ mac, name }) { name = name.trim().replace(/["\\\x00-\x1f]/g, "").slice(0, 32); if (!name) throw new Error("اكتب اسم للجهاز."); await call("zwrt_router.api", "router_modify_lan_hostname", { mac, hostname: name }); return {}; },
  async block({ mac, value }) {
    mac = MAC(mac); if (value) guard(mac);
    const f = await filterState(), allow = f.mode === "allow", keep = f.macs.filter(m => m !== mac), next = allow === !!value ? keep : [...keep, mac];
    if (allow && !next.length) throw new Error("كده مفيش ولا جهاز هيقدر يدخل على الواي فاي.");
    const cmd = {}; for (const a of await apNames()) cmd[a.section_name] = { isTest: false, macfilter: allow ? "allow" : "deny", [allow ? "allowmaclist" : "denymaclist"]: next };
    await call("zwrt_wlan", "set", cmd); await wlanIdle();
    const g = await filterState(), isBlocked = g.mode === "allow" ? !g.macs.includes(mac) : g.mode === "deny" && g.macs.includes(mac);
    if (isBlocked !== !!value) throw new Error("الراوتر قال تمام بس التعديل ما اتطبقش.");
    return {};
  },
  async bind({ mac, ip }) {
    mac = MAC(mac); const all = await binds(), old = all.filter(b => b.mac === mac);
    if (ip) {
      const p = R.host.split(".").slice(0, 3).join("."), n = num(ip.split(".")[3]);
      if (ip.replace(/\.\d+$/, "") !== p || !(n >= 2 && n <= 254)) throw new Error("الـ IP لازم يكون من " + p + ".2 لحد " + p + ".254");
      if (all.some(b => b.ip === ip && b.mac !== mac)) throw new Error("الـ IP ده متثبت لجهاز تاني.");
    }
    if (old.length) await call("zwrt_router.api", "router_set_mac_ip_bind", { action: "delete", section_id: old.map(b => b.id) });
    if (ip) await call("zwrt_router.api", "router_set_mac_ip_bind", { action: "add", mac, ip, name: "", enable: 1 });
    await sleep(800); const now = (await binds()).find(b => b.mac === mac);
    if ((now ? now.ip : "") !== (ip || "")) throw new Error("الراوتر ما حفظش التثبيت.");
    return {};
  },
  async rules({ mac }) { const r = await rulesOf(MAC(mac)); return { cut: r.some(x => CUT(x) && x.on), items: r.filter(x => !CUT(x)) }; },
  async cut({ mac, value }) {
    mac = MAC(mac); if (value) guard(mac);
    const r = (await rulesOf(mac)).filter(CUT);
    if (r.length) await call("zwrt_router.api", "router_set_pctrl", { action: "delete", section_id: r.map(x => x.id) });
    if (value) await addRule(mac, DAYS, "00:00", "23:59");
    await sleep(600); if ((await rulesOf(mac)).some(CUT) !== !!value) throw new Error("الراوتر ما حفظش التعديل.");
    return {};
  },
  async addRule({ mac, days, start, stop }) {
    mac = guard(mac);
    if (!days.length) throw new Error("اختار يوم واحد على الأقل."); if (start === stop) throw new Error("وقت البداية والنهاية زي بعض.");
    if (start < stop) await addRule(mac, days, start, stop);
    else { // الفترة بتعدي نص الليل: بتتقسم على يومين
      await addRule(mac, days, start, "23:59");
      if (stop !== "00:00") await addRule(mac, days.map(d => DAYS[(DAYS.indexOf(d) + 1) % 7]), "00:00", stop);
    }
    return {};
  },
  async delRule({ id }) { await call("zwrt_router.api", "router_set_pctrl", { action: "delete", section_id: [id] }); return {}; },

  async wifi() {
    const r = await call("zwrt_wlan", "report"), a = await apNames(), k = await soft(call("zwrt_wlan", "wlan_get_key"), {}), keys = {};
    for (const x of list(k.wlan_keys)) try { keys[x.section_name] = x.key_encode ? text(unb64(dec(x.key_encode))) : ""; } catch (e) {}
    const g = await soft(section("guest_2g"), {}), tx = await soft(section(r.radio2 || "radio2"), {});
    return { on: on(r.wifi_onoff), merged: on(r.lbd_enable), minutes: num(g.guest_active_time) || 0, range: num(tx.txpowerpercent), aps: a.map(x => ({ id: x.section_name, ssid: x.ssid || "", off: on(x.disabled), enc: x.encryption || "", hidden: on(x.hidden), key: keys[x.section_name] === undefined ? null : keys[x.section_name] })) };
  },
  async wifiSave({ ids, ssid, key }) {
    wifiCheck(ssid, key);
    const cmd = { source_module: "web" };
    for (const id of ids) {
      const s = await section(id), open = !s.encryption || s.encryption === "none", e = open ? "psk2+ccmp" : s.encryption;
      cmd[id] = { isTest: false, disabled: on(s.disabled) ? "1" : "0", ssid, isolate: on(s.isolate) ? "1" : "0", hidden: on(s.hidden) ? "1" : "0", encryption: e, key: enc(b64(utf8(key))) };
      if (/^(psk2\+ccmp|psk-mixed\+tkip\+ccmp)$/.test(e)) cmd[id].pmf = on(s.pmf) ? "1" : "0";
    }
    await call("zwrt_wlan", "set", cmd); return {}; // الموبايل هيفصل هنا لحد ما يدخل بالاسم والباسورد الجداد
  },
  async apToggle({ ids, value }) { const cmd = { source_module: "web" }; ids.forEach(i => { cmd[i] = { isTest: false, disabled: value ? "0" : "1" }; }); await call("zwrt_wlan", "set", cmd); await wlanIdle(); return {}; },
  async guest({ value, minutes }) { const x = { disabled: value ? "0" : "1", guest_active_time: String(minutes) }; await call("zwrt_wlan", "set", { guest_2g: x, guest_5g: { ...x } }); await wlanIdle(); return {}; },

  async sms() {
    const m = list((await call("zwrt_wms", "zte_libwms_get_sms_data", { page: 0, data_per_page: 200, mem_store: 1, tags: 10, order_by: "order by id desc" })).messages);
    const open = v => { let p = String(v || ""); try { p = dec(p); } catch (e) {} return p; };
    return { items: m.map(x => {
      const n = open(x.number), c = open(x.content), t = String(x.date || "").split(/[,;]/);
      return { id: String(x.id), number: isHex16(n) && n.length >= 16 && /^00/.test(n) ? unSms(n) : n.replace(/;$/, ""), text: isHex16(c) ? unSms(c) : c, tag: String(x.tag), date: t.length > 5 ? "20" + t[0] + "-" + t[1].padStart(2, "0") + "-" + t[2].padStart(2, "0") + " " + t[3].padStart(2, "0") + ":" + t[4].padStart(2, "0") : "" };
    }) };
  },
  async smsRead({ ids }) { if (ids.length) await call("zwrt_wms", "zwrt_wms_modify_tag", { id: ids.map(i => i + ";").join(""), tag: 0 }); return {}; },
  async smsDelete({ ids }) { await call("zwrt_wms", "zwrt_wms_delete_sms", { id: ids.map(i => i + ";").join("") }); await smsWait(6); return {}; },
  async smsSend({ number, body }) {
    number = number.replace(/[\s-]/g, ""); if (!/^\+?\d{2,20}$/.test(number)) throw new Error("الرقم مش صحيح."); if (!body.trim()) throw new Error("اكتب الرسالة.");
    const d = new Date(), p = n => String(n).padStart(2, "0"), z = Math.trunc(-d.getTimezoneOffset() / 60);
    await call("zwrt_wms", "zte_libwms_send_sms", { number: enc(number), sms_time: [p(d.getFullYear() % 100), p(d.getMonth() + 1), p(d.getDate()), p(d.getHours()), p(d.getMinutes()), p(d.getSeconds()), (z > 0 ? "+" : "") + z].join(";"), message_body: enc(smsHex(body)), id: "-1", encode_type: GSM.test(body) ? "GSM7_default" : "UNICODE" });
    await smsWait(4); return {};
  },

  async more() {
    const n = await soft(call("zte_nwinfo_api", "nwinfo_get_netinfo"), {}), r = await soft(uci("zwrt_zte_mc", "reboot_schedule")), v = await soft(uci("zwrt_common_info", "common_config"), {}), l = await soft(call("zwrt_led", "get_nightmode_state"));
    const bands = x => String(x || "").split(",").filter(b => /^\d+$/.test(b));
    return { mode: n.net_select || "", lte: bands(n.lte_band), nr: bands(n.nr5g_sa_band_lock), version: v.wa_inner_version || "", locked: [n.lock_nr_cell, n.lock_lte_cell].some(x => x && !/^[0,\s]*$/.test(String(x))), cell: !!cellOf(n), sites: (await soft(domains(), [])).length,
      reboot: r && { on: on(r.reboot_schedule_enable), mode: num(r.reboot_schedule_mode) || 1, dow: num(r.reboot_dow) || 0, dod: num(r.reboot_dod) || 1, hour: num(r.reboot_schedule_mode) === 2 ? num(r.reboot_hour2) : num(r.reboot_hour1), min: num(r.reboot_schedule_mode) === 2 ? num(r.reboot_min2) : num(r.reboot_min1) },
      led: l && { on: on(l.switch), start: l.starttime || "", end: l.endtime || "" } };
  },
  async network({ mode, lte, nr }) {
    const N = "zte_nwinfo_api", old = await call(N, "nwinfo_get_netinfo"), before = connected(await soft(call("zwrt_data", "get_wwaniface", WEB)));
    if (mode && !/^(NETWORK_auto|4G_AND_5G|LTE_AND_5G|Only_5G|Only_LTE)$/.test(mode)) throw new Error("وضع شبكة مش معروف.");
    if (lte) await call(N, "nwinfo_set_lte_ext_band", { lte_band: lte.join(",") });
    if (nr) await call(N, "nwinfo_set_sa_bandlock", { nr5g_sa_band_lock: nr.join(",") });
    if (mode) await call(N, "nwinfo_set_netselect", { net_select: mode });
    if (!before) return { back: false };
    if (await waitNet()) return { back: false };
    // النت ما رجعش: نرجع الإعدادات لوحدنا
    if (mode && old.net_select) await call(N, "nwinfo_set_netselect", { net_select: old.net_select });
    if (lte || nr) await call(N, "nwinfo_reset_band_cell_setting"); return { back: true };
  },
  async cell({ value }) { // تثبيت على برج 5G الحالي، ولو النت ما رجعش بيتفك لوحده
    const N = "zte_nwinfo_api"; if (!value) { await call(N, "nwinfo_reset_band_cell_setting"); return { back: false }; }
    const n = await call(N, "nwinfo_get_netinfo"), c = cellOf(n); if (!c) throw new Error("التثبيت بيشتغل بس لما الراوتر يكون على 5G مستقل (SA).");
    await call(N, "nwinfo_lock_nr_cell", { lock_nr_pci: c.pci, lock_nr_earfcn: c.ch, lock_nr_cell_band: c.band });
    if (await waitNet()) return { back: false }; await call(N, "nwinfo_reset_band_cell_setting"); return { back: true };
  },
  async sites() { return { items: await domains() }; },
  async addSite({ site }) {
    site = site.trim().toLowerCase().replace(/^https?:\/\//, "").replace(/^www\./, "").split(/[/?#:]/)[0];
    if (!/^[a-z0-9-]+(\.[a-z0-9-]+)+$/.test(site)) throw new Error("اكتب عنوان الموقع زي facebook.com");
    if ((await domains()).some(d => d.site === site)) throw new Error("الموقع ده ممنوع أصلًا.");
    await call("zwrt_router.api", "router_set_domain_filter", { action: "add", enable: 1, target: "DROP", fqdn: site });
    await sleep(800); const items = await domains(); if (!items.some(d => d.site === site)) throw new Error("الراوتر ما حفظش الموقع."); return { items };
  },
  async delSite({ id }) { await call("zwrt_router.api", "router_set_domain_filter", { action: "delete", section_id: [id] }); await sleep(800); const items = await domains(); if (items.some(d => d.id === id)) throw new Error("الراوتر ما مسحش الموقع."); return { items }; },
  async range({ value }) {
    if (![100, 80, 40].includes(value)) throw new Error("اختيار مش معروف."); const r = await call("zwrt_wlan", "report"), cmd = {};
    for (const x of [r.radio2 || "radio2", r.radio5 || "radio5"]) cmd[x] = { txpowerpercent: String(value) };
    await call("zwrt_wlan", "set", cmd); await wlanIdle(); if (num((await section(r.radio2 || "radio2")).txpowerpercent) !== value) throw new Error("الراوتر ما حفظش التعديل."); return {};
  },
  async speed() { // بيقيس من الموبايل للنت عن طريق Cloudflare
    const run = k => new Promise((ok, no) => Native.speed(k, (e, bytes, ms) => e ? (DIAG.push("speed " + k + " " + e), no)(new Error("مقدرتش أوصل لسيرفر القياس. اتأكد إن النت شغال.")) : ok({ bytes, ms })));
    let ping = null; for (let i = 0; i < 5; i++) { const p = await run("ping"); if (i) ping = ping === null ? p.ms : Math.min(ping, p.ms); }
    const d = await run("down"), u = await run("up"); return { ping: Math.round(ping), down: d.bytes / d.ms * 1000, up: u.bytes / u.ms * 1000 };
  },
  async qr({ ssid, key }) { const e = s => String(s).replace(/([\\;,":])/g, "\\$1"); return { img: Native.qr("WIFI:T:" + (key ? "WPA" : "nopass") + ";S:" + e(ssid) + ";" + (key ? "P:" + e(key) + ";" : "") + ";") }; },
  async diag() { Pasteboard.copyString(["تقرير اتصال الراوتر", ...DIAG].join("\n")); return {}; },
  async netReset() { await call("zte_nwinfo_api", "nwinfo_reset_band_cell_setting"); await call("zte_nwinfo_api", "nwinfo_set_netselect", { net_select: "NETWORK_auto" }); return {}; },
  async reboot() { await call("zwrt_mc.device.manager", "device_reboot", { moduleName: "web" }); R.sid = null; return {}; },
  async rebootPlan({ value, mode, dow, dod, hour, min }) {
    const d = { reboot_schedule_enable: value ? "1" : "0" };
    if (value) { const i = mode === 2 ? "2" : "1"; d.reboot_schedule_mode = i; d["reboot_hour" + i] = String(hour); d["reboot_min" + i] = String(min); d["reboot_timeframe_hours" + i] = String(hour - hour % 2); if (mode === 2) d.reboot_dod = String(dod); else d.reboot_dow = String(dow); }
    await call("zwrt_mc.device.manager", "set_device_info", { deviceInfoList: d }); return {};
  },
  async led({ value, start, end }) { await call("zwrt_led", "set_nightmode_state", value ? { switch: "1", starttime: start, endtime: end } : { switch: "0" }); return {}; },
  async page() { Safari.open((R.base || "http://" + (ALL.last ? ALL.last.host : R.host)) + "/"); return {}; },
  async report() { // تقرير للمشاكل: أسماء الحقول بس، من غير قيم شخصية
    const T = [["zte_nwinfo_api", "nwinfo_get_netinfo", {}], ["zwrt_data", "get_wwandst", { ...WEB, type: 4 }], ["zwrt_data", "get_wwandst", { ...WEB, type: 2 }], ["zwrt_data", "get_wwaniface", WEB], ["zwrt_router.api", "router_wireless_access_list", { start_id: 1, end_id: 64 }], ["zwrt_router.api", "router_lan_access_list", {}], ["zwrt_router.api", "router_offline_list", { start_id: 1, end_id: 64 }], ["zwrt_router.api", "router_get_macs_setted_pctrl", {}], ["uci", "get", { config: "dhcp", type: "host" }], ["zwrt_wlan", "report", {}], ["zwrt_wlan", "iface_report", {}], ["zwrt_wlan", "wlan_get_key", {}], ["zwrt_wlan", "wlan_uci_get_section", { section: "main_2g" }], ["zwrt_wms", "zwrt_wms_get_wms_capacity", {}], ["zwrt_led", "get_nightmode_state", {}], ["zwrt_zte_mc", "x", null], ["uci", "get", { config: "zwrt_zte_mc", section: "reboot_schedule" }], ["zwrt_bsp.thermal", "get_cpu_temp", {}]].filter(t => t[2]);
    const L = ["تقرير برنامج الراوتر", "تشفير: " + (R.key ? "تمام" : "لأ")];
    try { L.push("نسخة: " + ((await uci("zwrt_common_info", "common_config")).wa_inner_version || "?")); } catch (e) {}
    for (const [s, m, p] of T) { let x; try { x = "OK " + JSON.stringify(shape(await call(s, m, p))); } catch (e) { x = "ERR " + (e.kind || "") + " " + e.message; } L.push(s + "." + m + " " + (p.type || p.section || "") + ": " + x); }
    Pasteboard.copyString(L.join("\n")); return {};
  },
};

// ===== نفس الأوامر للراوترات التانية =====
const verify = async (mac, value) => { await sleep(1200); const x = (await D().devices()).items.find(i => i.mac === mac); if (!!(x && x.blocked) !== value) throw new Error("الراوتر قال تمام بس التعديل ما اتطبقش."); };
const D = () => KINDS[R.kind].d;
const ALT = {
  home: () => D().home().then(h => ({ bars: null, temp: null, month: null, data: null, unread: 0, clear: null, pack: 0, nr: null, lte: null, down: null, up: null, line: null, ...h })),
  live: () => D().live(),
  async devices() {
    const r = await D().devices(); if (!S.known) S.known = r.items.map(i => i.mac); autoMe(r.items); save();
    return { me: S.me, filter: r.filter, bindable: false, items: r.items.map(i => ({ ...i, name: S.names[i.mac] || i.name, fresh: !S.known.includes(i.mac), fixed: "", ruled: false })) };
  },
  async rename({ mac, name }) { name = name.trim().slice(0, 32); if (!name) throw new Error("اكتب اسم للجهاز."); S.names[MAC(mac)] = name; save(); return {}; },
  async block({ mac, value, kind }) { mac = MAC(mac); if (value) guard(mac); await D().block(mac, !!value, kind); await verify(mac, !!value); return {}; },
  async rules({ mac }) { const r = D().rules ? await D().rules(MAC(mac)) : null, limit = D().limit ? await soft(D().limit(MAC(mac))) : null; return r ? { cut: r.some(D().isCut), items: [], limit } : { none: true, cut: false, items: [], limit }; },
  async limit({ mac, mbps }) {
    mac = MAC(mac); if (!isMac(mac)) throw new Error("عنوان الجهاز مش صحيح."); if (mbps && !(mbps >= 0.5 && mbps <= 1000)) throw new Error("السرعة لازم تكون من نص ميجا لـ 1000.");
    await D().setLimit(mac, mbps || 0); await sleep(500); if (Math.abs(await D().limit(mac) - (mbps || 0)) > 0.01) throw new Error("الراوتر ما حفظش السرعة."); return {};
  },
  async newIp() { if (!D().newIp) throw new Error("الميزة دي مش متاحة على الراوتر ده."); return D().newIp(); },
  async cut({ mac, value }) { mac = MAC(mac); if (value) guard(mac); await D().cut(mac, !!value); await sleep(800); if ((await D().rules(mac)).some(D().isCut) !== !!value) throw new Error("الراوتر ما حفظش التعديل."); return {}; },
  wifi: () => D().wifi(),
  async wifiSave({ ids, ssid, key }) { wifiCheck(ssid, key); await D().wifiSave(ids[0], ssid, key); return {}; },
  async more() { return {}; },
  async reboot() { await D().reboot(); return {}; },
  async report() { const L = ["تقرير برنامج الراوتر", "نوع: " + R.kind + (R.kind === "zte" ? (ZT.v2 ? " 2" : " 1") + (ZT.pem ? " rsa" : "") : "")]; for (const f of ["home", "devices", "wifi"]) { if (!D()[f]) continue; let x; try { x = "OK " + JSON.stringify(shape(await D()[f]())); } catch (e) { x = "ERR " + (e.kind || "") + " " + e.message; } L.push(f + ": " + x); } if (R.kind === "tp") L.push("طريقة: " + TP.mode, "مش متاح: " + [...TP.no].join(",")); L.push(...DIAG.slice(-25)); Pasteboard.copyString(L.join("\n")); return {}; },
};
const SHARED = ["start", "kinds", "logout", "setMe", "approve", "page", "speed", "qr", "diag"];
async function dispatch(name, args) {
  if (R.kind === "g5" || SHARED.includes(name)) { if (!Object.prototype.hasOwnProperty.call(API, name)) throw new Error("أمر غير معروف"); return API[name](args); }
  if (!Object.prototype.hasOwnProperty.call(ALT, name)) throw new Error("الميزة دي مش متاحة على الراوتر ده.");
  return serial(async () => {
    try { return await ALT[name](args); }
    catch (e) { // الجلسة خلصت: دخول مرة واحدة وإعادة
      if (e.kind !== "denied" || !R.password) throw e;
      await sleep(1500); await D().login();
      R.again = true; try { return await ALT[name](args); } finally { R.again = false; } // لو لسه مرفوض بعد الدخول، يبقى الصفحة مش متاحة للحساب
    }
  });
}
let chain = Promise.resolve(); // الراوترات دي بتلخبط لو جالها أمرين مع بعض
const serial = f => { const p = chain.then(f, f); chain = p.catch(() => {}); return p; };


// التشفير من نظام الآيفون نفسه، أسرع
enc = s => { if (!R.key) throw new RouterError("التشفير مع الراوتر ما اتفتحش. اقفل البرنامج وافتحه تاني.", "crypto"); return Native.seal(hex(R.key), s); };
dec = s => { if (!R.key) throw new RouterError("التشفير مع الراوتر ما اتفتحش.", "crypto"); const v = Native.open(hex(R.key), s); if (v === null || v === undefined) throw new Error("dec"); return v; };
globalThis.handle = async raw => {
  const m = JSON.parse(raw); let r;
  try { r = { id: m.id, ok: true, data: await dispatch(m.do, m.args || {}) }; }
  catch (e) { r = { id: m.id, ok: false, error: String(e.message || e), kind: e.kind || "" }; }
  Native.reply(JSON.stringify(r).replace(/\u2028|\u2029/g, " "));
};
