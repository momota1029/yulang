//! Control one disposable headless Chromium tab from Rust. The only
//! test inputs are local files or the disposable loopback server.
use anyhow::{Context, Result, bail, ensure};
use serde_json::{Value, json};
use std::path::Path;
use std::{
    env, fs,
    net::TcpStream,
    process::{Child, Command, Stdio},
    time::{Duration, Instant},
};
use tungstenite::{Message, WebSocket};

pub(super) struct Browser {
    socket: WebSocket<TcpStream>,
    process: Process,
    _profile: tempfile::TempDir,
    session: String,
    serial: u64,
    loaded: Option<String>,
    errors: Vec<String>,
    scripts: bool,
    pub scripts_requested: Vec<String>,
    pub response_errors: Vec<(u64, String)>,
}

struct Process(Child);
impl Drop for Process {
    fn drop(&mut self) {
        let _ = self.0.kill();
        let _ = self.0.wait();
    }
}

impl Browser {
    pub fn launch() -> Result<Self> {
        // A sandboxed Chromium may have a different /tmp. Put the fresh
        // profile under HOME and remove it when the child exits.
        let profile = tempfile::Builder::new()
            .prefix("yumark-chromium-")
            .tempdir_in(env::home_dir().context("home directory")?)?;
        let bin = env::var_os("CHROMIUM").unwrap_or_else(|| "chromium".into());
        let mut child = Process(
            Command::new(&bin)
                .args([
                    "--headless",
                    "--no-first-run",
                    "--no-default-browser-check",
                    "--disable-gpu",
                    "--disable-dev-shm-usage",
                    "--hide-scrollbars",
                    "--disable-background-networking",
                    "--disable-extensions",
                    "--disable-sync",
                    "--disable-component-update",
                    "--remote-debugging-address=127.0.0.1",
                    "--remote-debugging-port=0",
                    "--lang=ja-JP",
                ])
                .arg(format!("--user-data-dir={}", profile.path().display()))
                .arg("about:blank")
                .stdout(Stdio::null())
                .stderr(Stdio::null())
                .spawn()
                .context("start Chromium (set CHROMIUM)")?,
        );
        let deadline = Instant::now() + Duration::from_secs(30);
        let (port, path) = loop {
            if let Ok(text) = fs::read_to_string(profile.path().join("DevToolsActivePort"))
                && let Some((port, path)) = text.trim().split_once('\n')
                && path.starts_with("/devtools/browser/")
            {
                break (port.parse::<u16>()?, path.to_owned());
            }
            if let Some(status) = child.0.try_wait()? {
                bail!("Chromium exited during startup ({status})");
            }
            ensure!(Instant::now() < deadline, "waiting for local Chromium");
            std::thread::sleep(Duration::from_millis(30));
        };
        let tcp = TcpStream::connect(("127.0.0.1", port))?;
        tcp.set_read_timeout(Some(Duration::from_secs(90)))?;
        tcp.set_write_timeout(Some(Duration::from_secs(20)))?;
        tcp.set_nodelay(true)?;
        let url = format!("ws://127.0.0.1:{port}{path}");
        let (socket, _) = tungstenite::client(url.as_str(), tcp)
            .map_err(|e| anyhow::anyhow!("browser websocket: {e}"))?;
        let mut this = Self {
            socket,
            process: child,
            _profile: profile,
            session: String::new(),
            serial: 0,
            loaded: None,
            errors: Vec::new(),
            scripts: true,
            scripts_requested: vec![],
            response_errors: vec![],
        };
        let target = this.send("Target.createTarget", json!({"url":"about:blank"}))?;
        let reply = this.send(
            "Target.attachToTarget",
            json!({"targetId":target["targetId"],"flatten":true}),
        )?;
        this.session = reply["sessionId"].as_str().context("no tab")?.to_owned();
        this.send("Page.enable", json!({}))?;
        this.send("Runtime.enable", json!({}))?;
        this.send("Page.setLifecycleEventsEnabled", json!({"enabled":true}))?;
        this.send("Network.enable", json!({}))?;
        this.send(
            "Network.setBlockedURLs",
            json!({"urls":["http://*","https://*"]}),
        )?;
        Ok(this)
    }

    pub fn viewport(&mut self, w: u32, h: u32, scale: f64, theme: &str) -> Result<()> {
        self.send(
            "Emulation.setDeviceMetricsOverride",
            json!({"width":w,"height":h,"deviceScaleFactor":scale,"mobile":false}),
        )?;
        self.send(
            "Emulation.setEmulatedMedia",
            json!({"media":"screen","features":[{"name":"prefers-color-scheme","value":theme}]}),
        )?;
        Ok(())
    }

    pub fn open(&mut self, path: &Path, enabled: bool) -> Result<()> {
        self.scripts = enabled;
        self.send(
            "Emulation.setScriptExecutionDisabled",
            json!({"value":!enabled}),
        )?;
        self.send(
            "Network.setBlockedURLs",
            json!({"urls":["http://*","https://*"]}),
        )?;
        let url = url::Url::from_file_path(path.canonicalize()?)
            .map_err(|_| anyhow::anyhow!("not a file path: {}", path.display()))?;
        self.navigate(url.as_str())
    }

    pub fn picture(&mut self) -> Result<String> {
        self.ready()?;
        let dims = self.send("Page.getLayoutMetrics", json!({}))?;
        let mut rect = dims["cssContentSize"].clone();
        rect["scale"] = json!(1.);
        let reply = self.send(
            "Page.captureScreenshot",
            json!({"format":"png","captureBeyondViewport":true,"clip":rect}),
        )?;
        Ok(reply["data"]
            .as_str()
            .context("missing screenshot")?
            .to_owned())
    }
    pub fn open_local(&mut self, url: &str) -> Result<()> {
        ensure!(url.starts_with("http://127.0.0.1:"), "local URL required");
        self.scripts = true;
        self.send(
            "Emulation.setScriptExecutionDisabled",
            json!({"value":false}),
        )?;
        self.send("Network.setBlockedURLs", json!({"urls":["https://*"]}))?;
        self.navigate(url)
    }
    fn navigate(&mut self, url: &str) -> Result<()> {
        self.scripts_requested.clear();
        self.loaded = None;
        let reply = self.send("Page.navigate", json!({"url":url}))?;
        ensure!(reply["errorText"].is_null(), "navigation failed: {reply}");
        let id = reply["loaderId"].as_str().context("no loader")?;
        while self.loaded.as_deref() != Some(id) {
            self.receive()?;
        }
        self.ready()?;
        Ok(())
    }

    pub fn ready(&mut self) -> Result<()> {
        if !self.scripts {
            self.eval("document.body.getBoundingClientRect().width")?;
            return Ok(());
        }
        self.eval("(async()=>{await document.fonts.ready;await new Promise(r=>requestAnimationFrame(()=>requestAnimationFrame(r)));return true})()")?;
        Ok(())
    }

    pub fn eval(&mut self, expr: &str) -> Result<Value> {
        let reply = self.send(
            "Runtime.evaluate",
            json!({"expression":expr,"awaitPromise":true,"returnByValue":true,"timeout":60000}),
        )?;
        if !reply["exceptionDetails"].is_null() {
            bail!(
                "browser check failed: {}",
                reply["exceptionDetails"]["exception"]["description"]
            );
        }
        Ok(reply["result"]["value"].clone())
    }

    pub fn send(&mut self, method: &str, params: Value) -> Result<Value> {
        if method == "Emulation.setScriptExecutionDisabled" {
            self.scripts = params["value"] != true;
        }
        self.serial += 1;
        let mut request = json!({"method":method,"id":self.serial,"params":params});
        if !self.session.is_empty() {
            request["sessionId"] = json!(self.session);
        }
        self.socket
            .send(Message::Text(request.to_string().into()))?;
        loop {
            let reply = self.receive()?;
            if reply["id"] == self.serial {
                ensure!(reply["error"].is_null(), "{method}: {}", reply["error"]);
                return Ok(reply["result"].clone());
            }
        }
    }

    fn receive(&mut self) -> Result<Value> {
        let msg = self.socket.read()?;
        if msg.is_close() {
            bail!("Chromium disconnected");
        }
        if !msg.is_text() {
            return Ok(Value::Null);
        }
        let reply: Value = serde_json::from_str(msg.to_text()?)?;
        match reply["method"].as_str() {
            Some("Page.lifecycleEvent") if reply["params"]["name"] == "load" => {
                // Subframes also emit load events. Wait for the top-level
                // loader returned by Page.navigate.
                self.loaded = reply["params"]["loaderId"].as_str().map(str::to_owned);
            }
            Some("Runtime.exceptionThrown") => self
                .errors
                .push(reply["params"]["exceptionDetails"]["exception"]["description"].to_string()),
            Some("Network.requestWillBeSent") => {
                if reply["params"]["type"] == "Script"
                    && reply["params"]["request"]["url"]
                        .as_str()
                        .is_some_and(|url| !url.starts_with("blob:"))
                {
                    self.scripts_requested.push(
                        reply["params"]["request"]["url"]
                            .as_str()
                            .unwrap_or_default()
                            .to_owned(),
                    );
                }
                if let Some(url) = reply["params"]["request"]["url"].as_str()
                    && url.starts_with("http")
                    && !url.starts_with("http://127.0.0.1:")
                {
                    self.errors.push(format!("unexpected request to {url}"));
                }
            }
            Some("Network.responseReceived") => {
                let response = &reply["params"]["response"];
                if let Some(status @ 400..) = response["status"].as_u64() {
                    self.response_errors.push((
                        status,
                        response["url"].as_str().unwrap_or_default().to_owned(),
                    ));
                }
            }
            _ => {}
        }
        Ok(reply)
    }

    pub fn check_errors(&self) -> Result<()> {
        ensure!(
            self.response_errors.is_empty(),
            "failed responses: {:?}",
            self.response_errors
        );
        ensure!(self.errors.is_empty(), "browser errors: {:?}", self.errors);
        Ok(())
    }
}
impl Drop for Browser {
    fn drop(&mut self) {
        let _ = self
            .socket
            .send(Message::Text(r#"{"id":0,"method":"Browser.close"}"#.into()));
        for _ in 0..30 {
            if self.process.0.try_wait().ok().flatten().is_some() {
                break;
            }
            std::thread::sleep(Duration::from_millis(25));
        }
    }
}
