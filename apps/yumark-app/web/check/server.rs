//! Serve only the generated examples. Hold the first download to exercise
//! edits that arrive while a runtime or typeset alternatives are loading.
use anyhow::{Result, ensure};
use std::{
    fs,
    io::{BufRead, BufReader, Write},
    net::{SocketAddr, TcpListener, TcpStream},
    path::Path,
    sync::{
        Arc, Mutex,
        atomic::{AtomicBool, AtomicUsize, Ordering::SeqCst},
    },
    thread::{self, JoinHandle},
    time::{Duration, Instant},
};

#[derive(Default)]
struct State {
    seen: Mutex<Vec<String>>,
    released: AtomicUsize,
    fail: AtomicBool,
    stop: AtomicBool,
}

impl State {
    fn hold(&self, block: usize) {
        while self.released.load(SeqCst) <= block {
            thread::sleep(Duration::from_millis(10));
        }
    }
}

pub(super) struct Server {
    address: SocketAddr,
    state: Arc<State>,
    handle: Option<JoinHandle<()>>,
}

impl Server {
    pub fn start(dir: &Path) -> Result<Self> {
        Self::serve(dir, false, false)
    }

    pub fn partial_html(dir: &Path) -> Result<Self> {
        Self::serve(dir, false, true)
    }

    pub fn external_scripts(dir: &Path) -> Result<Self> {
        let host = Self::serve(dir, true, false)?;
        host.release();
        Ok(host)
    }

    fn serve(dir: &Path, csp: bool, partial: bool) -> Result<Self> {
        let listener = TcpListener::bind(("127.0.0.1", 0))?;
        let address = listener.local_addr()?;
        let state = Arc::new(State::default());
        let shared = state.clone();
        let root = dir.to_owned();
        let files = regex::Regex::new(
            r"^GET /docs/((?:latency|book|variance|buttons|slider|plain|response|projection|rectangle)\.html|yumark-(?:app|paper|code|events|worker|choices)-[a-f0-9]{24}\.js) HTTP/1\.[01]\r?$",
        )?;
        let handle = thread::spawn(move || {
            for stream in listener.incoming() {
                if shared.stop.load(SeqCst) {
                    break;
                }
                let Ok(mut conn) = stream else { break };
                let _ = conn.set_read_timeout(Some(Duration::from_millis(300)));
                let _ = conn.set_write_timeout(Some(Duration::from_secs(10)));
                let mut reader = BufReader::new(&conn);
                let mut line = String::new();
                if !matches!(reader.read_line(&mut line),Ok(n) if n>0) {
                    continue;
                }
                let mut header = String::new();
                while header.len() < 65536 && !header.ends_with("\r\n\r\n") {
                    if !matches!(reader.read_line(&mut header),Ok(n) if n>0) {
                        break;
                    }
                }
                let Some(request) = files.captures(line.trim_end()) else {
                    if partial {
                        shared.seen.lock().unwrap().push(line);
                    }
                    let _ = conn.write_all(b"HTTP/1.1 204 No Content\r\nConnection: close\r\n\r\n");
                    continue;
                };
                let file = &request[1];
                shared.seen.lock().unwrap().push(file.to_owned());
                let js = file.ends_with(".js");
                if js {
                    shared.hold(0);
                }
                if (file.starts_with("yumark-app-")
                    || file.starts_with("yumark-paper-")
                    || file.starts_with("yumark-choices-"))
                    && shared.fail.swap(false, SeqCst)
                {
                    let _=conn.write_all(b"HTTP/1.1 503 Unavailable\r\nCache-Control: no-store\r\nContent-Length: 0\r\nConnection: close\r\n\r\n");
                    continue;
                }
                let Ok(body) = fs::read(root.join(file)) else {
                    continue;
                };
                let (mime, cache) = if js {
                    ("text/javascript", "public, max-age=3600, immutable")
                } else {
                    ("text/html", "no-store")
                };
                let policy = if !csp {
                    ""
                } else if file.starts_with("yumark-worker-") {
                    "Content-Security-Policy: default-src 'none'; script-src 'wasm-unsafe-eval'\r\n"
                } else {
                    "Content-Security-Policy: default-src 'self'; style-src 'self' 'unsafe-inline'; img-src 'self'\r\n"
                };
                let _ = write!(
                    conn,
                    "HTTP/1.1 200 OK\r\nContent-Type: {mime}; charset=utf-8\r\n{policy}Cache-Control: {cache}\r\nContent-Length: {}\r\nConnection: close\r\n\r\n",
                    body.len()
                );
                let mut data = &body[..];
                if partial && !js {
                    for block in 0..2 {
                        let marker = format!(
                            r#"<script type="application/octet-stream" data-paper-rest="{block}">"#
                        );
                        let Some(i) = data
                            .windows(marker.len())
                            .position(|w| w == marker.as_bytes())
                        else {
                            break;
                        };
                        // Even an existing script element is not necessarily complete.
                        let split = (i + marker.len() + 16).min(data.len());
                        let _ = conn.write_all(&data[..split]);
                        shared.hold(block);
                        data = &data[split..];
                    }
                }
                let _ = conn.write_all(data);
            }
        });
        Ok(Self {
            address,
            state,
            handle: Some(handle),
        })
    }
    pub fn url(&self, name: &str) -> String {
        format!("http://{}/docs/{name}.html", self.address)
    }
    pub fn downloads(&self) -> Vec<String> {
        self.state.seen.lock().unwrap().clone()
    }
    pub fn wait_for_script(&self) -> Result<()> {
        let end = Instant::now() + Duration::from_secs(15);
        while !self.downloads().iter().any(|file| file.ends_with(".js")) {
            ensure!(Instant::now() < end, "no script request");
            thread::sleep(Duration::from_millis(10));
        }
        Ok(())
    }
    pub fn send_middle(&self) {
        self.state.released.store(1, SeqCst);
    }
    pub fn release(&self) {
        self.state.released.store(usize::MAX, SeqCst);
    }
    pub fn fail_next_payload(&self) {
        self.state.fail.store(true, SeqCst);
    }
}
impl Drop for Server {
    fn drop(&mut self) {
        self.state.stop.store(true, SeqCst);
        self.release();
        let _ = TcpStream::connect(self.address);
        if let Some(handle) = self.handle.take() {
            let _ = handle.join();
        }
    }
}
