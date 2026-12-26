import SwiftUI
import WebKit
import JavaScriptCore
import CryptoKit
import Security
import CommonCrypto
import CoreImage.CIFilterBuiltins

@main struct RouterApp: App {
    var body: some Scene { WindowGroup { Screen().ignoresSafeArea() } }
}

struct Screen: UIViewRepresentable {
    func makeCoordinator() -> Engine { Engine() }
    func makeUIView(context: Context) -> WKWebView { context.coordinator.web }
    func updateUIView(_ v: WKWebView, context: Context) {}
}

/// الراوترات المحلية بس: مفيش أي اتصال بيطلع برة شبكة البيت.
func isLocal(_ host: String?) -> Bool {
    guard let host else { return false }
    #if DEBUG
    if host == "127.0.0.1" { return true }
    #endif
    let p = host.split(separator: ".").compactMap { Int($0) }
    guard p.count == 4, p.allSatisfy({ 0...255 ~= $0 }) else { return false }
    return p[0] == 10 || (p[0] == 192 && p[1] == 168) || (p[0] == 172 && 16...31 ~= p[1])
}

final class Net: NSObject, URLSessionTaskDelegate {
    lazy var session = make(6)
    /// راوترات زي TP-Link بتقبل اتصال واحد بس في نفس اللحظة
    lazy var single = make(1)
    private func make(_ n: Int) -> URLSession {
        let c = URLSessionConfiguration.ephemeral
        c.httpMaximumConnectionsPerHost = n
        c.httpShouldSetCookies = false; c.httpCookieAcceptPolicy = .never
        c.allowsCellularAccess = false; c.connectionProxyDictionary = [:]
        c.requestCachePolicy = .reloadIgnoringLocalCacheData
        c.tlsMinimumSupportedProtocolVersion = .TLSv10 // راوترات قديمة
        return URLSession(configuration: c, delegate: self, delegateQueue: .main)
    }
    func urlSession(_ s: URLSession, task: URLSessionTask, didReceive ch: URLAuthenticationChallenge, completionHandler done: @escaping (URLSession.AuthChallengeDisposition, URLCredential?) -> Void) {
        // شهادة الراوتر موقعة ذاتيا، فبنقبلها للعناوين المحلية بس
        if ch.protectionSpace.authenticationMethod == NSURLAuthenticationMethodServerTrust, isLocal(ch.protectionSpace.host), let t = ch.protectionSpace.serverTrust { done(.useCredential, URLCredential(trust: t)) }
        else { done(.performDefaultHandling, nil) }
    }
    func urlSession(_ s: URLSession, task: URLSessionTask, willPerformHTTPRedirection r: HTTPURLResponse, newRequest q: URLRequest, completionHandler done: @escaping (URLRequest?) -> Void) {
        done(isLocal(q.url?.host) ? q : nil)
    }
}

/// قياس سرعة النت: السيرفر الوحيد اللي برة شبكة البيت، ومن غير أي بيانات عنك
final class Speed: NSObject, URLSessionDataDelegate {
    private static var running: Set<Speed> = []
    private let kind: String, done: (String?, Double, Double) -> Void
    private var last = "timeout", bytes = 0.0, left = 0, t0 = Date(), started = false, ended = false, s: URLSession!
    init(_ k: String, _ d: @escaping (String?, Double, Double) -> Void) {
        kind = k; done = d; super.init(); Speed.running.insert(self)
        s = URLSession(configuration: Speed.cfg, delegate: self, delegateQueue: .main)
        let n = k == "ping" ? 1 : k == "down" ? 6 : 4, size = k == "down" ? 10_000_000 : 0 // السيرفر بيقبل أحجام معينة بس
        left = n; t0 = Date()
        for _ in 0..<n {
            if k == "up" {
                var q = URLRequest(url: URL(string: "https://speed.cloudflare.com/__up")!); q.httpMethod = "POST"
                s.uploadTask(with: q, from: Data(count: 5_000_000)).resume()
            } else { s.dataTask(with: URL(string: "https://speed.cloudflare.com/__down?bytes=\(size)")!).resume() }
        }
        DispatchQueue.main.asyncAfter(deadline: .now() + (k == "ping" ? 6 : 9)) { [weak self] in self?.end() }
    }
    private static let cfg: URLSessionConfiguration = { let c = URLSessionConfiguration.ephemeral; c.allowsCellularAccess = false; c.requestCachePolicy = .reloadIgnoringLocalCacheData; return c }()
    private func add(_ n: Double) { if !started { started = true; t0 = Date() } else { bytes += n } }
    func urlSession(_ s: URLSession, dataTask: URLSessionDataTask, didReceive d: Data) { if kind == "down", (dataTask.response as? HTTPURLResponse)?.statusCode == 200 { add(Double(d.count)) } }
    func urlSession(_ s: URLSession, task: URLSessionTask, didSendBodyData n: Int64, totalBytesSent: Int64, totalBytesExpectedToSend: Int64) { add(Double(n)) }
    func urlSession(_ s: URLSession, task: URLSessionTask, didCompleteWithError e: Error?) {
        if kind == "ping" { finish((task.response as? HTTPURLResponse) == nil ? (e.map { "\(($0 as NSError).code)" } ?? "net") : nil); return }
        if let e { last = "\((e as NSError).code)" } else if let c = (task.response as? HTTPURLResponse)?.statusCode, c >= 400 { last = "http \(c)" }
        left -= 1; if left == 0 { end() }
    }
    private func end() { finish(kind != "ping" && bytes > 0 ? nil : last) }
    private func finish(_ e: String?) {
        guard !ended else { return }; ended = true
        let ms = max(1, Date().timeIntervalSince(t0) * 1000); s.invalidateAndCancel(); done(e, bytes, ms); Speed.running.remove(self)
    }
}

final class Engine: NSObject, WKScriptMessageHandler, WKNavigationDelegate {
    let web: WKWebView
    private let js = JSContext()!
    private let net = Net()

    override init() {
        let c = WKWebViewConfiguration()
        web = WKWebView(frame: .zero, configuration: c)
        super.init()
        web.configuration.userContentController.add(self, name: "router")
        web.navigationDelegate = self
        web.isOpaque = false; web.backgroundColor = UIColor { $0.userInterfaceStyle == .dark ? UIColor(red: 0.031, green: 0.051, blue: 0.141, alpha: 1) : UIColor(red: 0.902, green: 0.941, blue: 0.984, alpha: 1) }; web.scrollView.bounces = false
        web.scrollView.contentInsetAdjustmentBehavior = .never
        web.scrollView.keyboardDismissMode = .interactive
        bridge()
        js.evaluateScript(text("engine", "js"))
        web.loadHTMLString(page, baseURL: nil)
    }
    private var page: String { text("ui", "html").replacingOccurrences(of: "/*FONT*/", with: text("font", "css")) }
    private func text(_ n: String, _ e: String) -> String { (try? String(contentsOf: Bundle.main.url(forResource: n, withExtension: e)!, encoding: .utf8)) ?? "" }

    func userContentController(_ u: WKUserContentController, didReceive m: WKScriptMessage) {
        if let s = m.body as? String { js.objectForKeyedSubscript("handle").call(withArguments: [s]) }
    }
    func webView(_ w: WKWebView, decidePolicyFor a: WKNavigationAction, decisionHandler: @escaping (WKNavigationActionPolicy) -> Void) {
        decisionHandler(a.navigationType == .other ? .allow : .cancel)
    }
    func webViewWebContentProcessDidTerminate(_ w: WKWebView) { w.loadHTMLString(page, baseURL: nil) }

    private func bridge() {
        js.exceptionHandler = { _, e in print("JSERR", e?.toString() ?? "") }
        let n = JSValue(newObjectIn: js)!
        func add(_ k: String, _ f: Any) { n.setObject(f, forKeyedSubscript: k as NSString) }

        let timer: @convention(block) (Double, JSValue) -> Void = { ms, f in DispatchQueue.main.asyncAfter(deadline: .now() + ms / 1000) { f.call(withArguments: []) } }
        let uuid: @convention(block) () -> String = { UUID().uuidString }
        let ip: @convention(block) () -> String = { Engine.wifiIP() }
        let browse: @convention(block) (String) -> Void = { if let u = URL(string: $0) { UIApplication.shared.open(u) } }
        let copy: @convention(block) (String) -> Void = { UIPasteboard.general.string = $0 }
        let load: @convention(block) (String) -> String? = { UserDefaults.standard.string(forKey: $0) }
        let store: @convention(block) (String, String) -> Void = { UserDefaults.standard.set($1, forKey: $0) }
        let kcGet: @convention(block) (String) -> String? = { Vault.get($0) }
        let kcSet: @convention(block) (String, JSValue) -> Void = { Vault.set($0, $1.isNull || $1.isUndefined ? nil : $1.toString()) }
        let reply: @convention(block) (String) -> Void = { [weak self] s in self?.web.evaluateJavaScript("window.__reply(\(s))", completionHandler: nil) }
        let seal: @convention(block) (String, String) -> String? = { k, s in
            guard let b = try? AES.GCM.seal(Data(s.utf8), using: SymmetricKey(data: Engine.hex(k))) else { return nil }
            return (Data(b.nonce) + b.tag + b.ciphertext).base64EncodedString()
        }
        let open: @convention(block) (String, String) -> String? = { k, s in
            guard let d = Data(base64Encoded: s), d.count >= 28, let nonce = try? AES.GCM.Nonce(data: d.prefix(12)),
                  let b = try? AES.GCM.SealedBox(nonce: nonce, ciphertext: d.dropFirst(28), tag: d.dropFirst(12).prefix(16)),
                  let p = try? AES.GCM.open(b, using: SymmetricKey(data: Engine.hex(k))) else { return nil }
            return String(decoding: p, as: UTF8.self)
        }
        let http: @convention(block) (String, JSValue) -> Void = { [weak self] raw, done in
            guard let self, let o = try? JSONSerialization.jsonObject(with: Data(raw.utf8)) as? [String: Any], let u = URL(string: o["url"] as? String ?? ""), isLocal(u.host) else { done.call(withArguments: ["blocked"]); return }
            var q = URLRequest(url: u, timeoutInterval: (o["timeout"] as? Double) ?? 15)
            q.httpMethod = o["method"] as? String ?? "GET"
            for (k, v) in o["headers"] as? [String: String] ?? [:] { q.setValue(v, forHTTPHeaderField: k) }
            if q.httpMethod == "POST" { q.httpBody = Data((o["body"] as? String ?? "").utf8) }
            ((o["single"] as? Bool ?? false) ? self.net.single : self.net.session).dataTask(with: q) { d, r, e in
                guard let r = r as? HTTPURLResponse, let u = r.url else { done.call(withArguments: [e?.localizedDescription ?? "net"]); return }
                let ck = HTTPCookie.cookies(withResponseHeaderFields: r.allHeaderFields as? [String: String] ?? [:], for: u).map { ["name": $0.name, "value": $0.value] }
                let cj = String(decoding: (try? JSONSerialization.data(withJSONObject: ck)) ?? Data("[]".utf8), as: UTF8.self)
                done.call(withArguments: [NSNull(), r.statusCode, cj, String(decoding: d ?? Data(), as: UTF8.self)])
            }.resume()
        }
        let md5: @convention(block) (String) -> String = { Insecure.MD5.hash(data: Data($0.utf8)).map { String(format: "%02x", $0) }.joined() }
        let aesEnc: @convention(block) (String, String, String) -> String? = { k, v, s in Engine.cbc(kCCEncrypt, k, v, Data(s.utf8))?.base64EncodedString() }
        let aesDec: @convention(block) (String, String, String) -> String? = { k, v, s in Data(base64Encoded: s, options: .ignoreUnknownCharacters).flatMap { Engine.cbc(kCCDecrypt, k, v, $0) }.map { String(decoding: $0, as: UTF8.self) } }
        let speed: @convention(block) (String, JSValue) -> Void = { k, f in _ = Speed(k) { e, b, ms in let er: Any = e.map { $0 as Any } ?? NSNull(); f.call(withArguments: [er, b, ms]) } }
        let qr: @convention(block) (String) -> String = { t in
            let f = CIFilter.qrCodeGenerator(); f.message = Data(t.utf8); f.correctionLevel = "M"
            guard let i = f.outputImage?.transformed(by: CGAffineTransform(scaleX: 10, y: 10)), let g = CIContext().createCGImage(i, from: i.extent), let p = UIImage(cgImage: g).pngData() else { return "" }
            return p.base64EncodedString()
        }
        add("md5", md5); add("aesEnc", aesEnc); add("aesDec", aesDec); add("speed", speed); add("qr", qr)
        add("timer", timer); add("uuid", uuid); add("ip", ip); add("browse", browse); add("copy", copy); add("load", load); add("store", store)
        add("kcGet", kcGet); add("kcSet", kcSet); add("reply", reply); add("seal", seal); add("open", open); add("http", http)
        js.setObject(n, forKeyedSubscript: "Native" as NSString)
        #if DEBUG
        if let t = UserDefaults.standard.string(forKey: "testhost") { js.setObject(t, forKeyedSubscript: "TEST_HOST" as NSString) }
        if let t = UserDefaults.standard.string(forKey: "testpw") { js.setObject(t, forKeyedSubscript: "TEST_PW" as NSString) }
        if let t = UserDefaults.standard.string(forKey: "testdo") { // أوامر بتتنفذ لوحدها في اختبار المحاكي
            let r: @convention(block) (String) -> Void = { print("TESTDO", $0.prefix(600)); fflush(stdout) }
            js.setObject(r, forKeyedSubscript: "TEST_LOG" as NSString)
            DispatchQueue.main.asyncAfter(deadline: .now() + 22) { [weak self] in self?.js.evaluateScript("(async()=>{for(const n of '\(t)'.split(',')){let x;try{x='OK '+JSON.stringify(await dispatch(n,{ssid:'a',key:'b'}))}catch(e){x='ERR '+e.message}TEST_LOG(n+' '+x)}TEST_LOG('diag '+DIAG.slice(-12).join(' | '))})()") }
        }
        #endif
    }
    static func cbc(_ op: Int, _ key: String, _ iv: String, _ d: Data) -> Data? {
        let k = [UInt8](key.utf8), v = [UInt8](iv.utf8), i = [UInt8](d); guard k.count == 16, v.count == 16 else { return nil }
        var o = [UInt8](repeating: 0, count: i.count + 16), n = 0
        guard CCCrypt(CCOperation(op), CCAlgorithm(kCCAlgorithmAES), CCOptions(kCCOptionPKCS7Padding), k, 16, v, i, i.count, &o, o.count, &n) == kCCSuccess else { return nil }
        return Data(o.prefix(n))
    }
    static func hex(_ s: String) -> Data {
        var d = Data(); var i = s.startIndex
        while i < s.endIndex { let j = s.index(i, offsetBy: 2); d.append(UInt8(s[i..<j], radix: 16) ?? 0); i = j }
        return d
    }
    /// عنوان الموبايل على الواي فاي، عشان نعرف الراوتر وموبايلك من غير سؤال
    static func wifiIP() -> String {
        var list: UnsafeMutablePointer<ifaddrs>?; guard getifaddrs(&list) == 0 else { return "" }; defer { freeifaddrs(list) }
        var p = list
        while let a = p {
            p = a.pointee.ifa_next
            guard let s = a.pointee.ifa_addr, s.pointee.sa_family == UInt8(AF_INET), String(cString: a.pointee.ifa_name) == "en0" else { continue }
            var b = [CChar](repeating: 0, count: Int(NI_MAXHOST))
            if getnameinfo(s, socklen_t(s.pointee.sa_len), &b, socklen_t(b.count), nil, 0, NI_NUMERICHOST) == 0 { let v = String(cString: b); return isLocal(v) ? v : "" }
        }
        return ""
    }
}

/// الباسورد بيتحفظ في Keychain على الموبايل ده بس
enum Vault {
    private static func q(_ k: String) -> [CFString: Any] { [kSecClass: kSecClassGenericPassword, kSecAttrService: "eg.router.app", kSecAttrAccount: k] }
    static func get(_ k: String) -> String? {
        var o: CFTypeRef?; let x = q(k).merging([kSecReturnData: true, kSecMatchLimit: kSecMatchLimitOne]) { $1 }
        guard SecItemCopyMatching(x as CFDictionary, &o) == errSecSuccess, let d = o as? Data else { return nil }
        return String(data: d, encoding: .utf8)
    }
    static func set(_ k: String, _ v: String?) {
        SecItemDelete(q(k) as CFDictionary); guard let v else { return }
        let s = SecItemAdd(q(k).merging([kSecValueData: Data(v.utf8), kSecAttrAccessible: kSecAttrAccessibleAfterFirstUnlockThisDeviceOnly]) { $1 } as CFDictionary, nil)
        if s != errSecSuccess { print("KEYCHAIN", s) }
    }
}
