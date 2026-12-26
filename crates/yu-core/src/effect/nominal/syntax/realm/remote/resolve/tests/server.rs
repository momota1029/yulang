//! Real loopback TLS with a per-test root. There is no trust override in
//! the product. All attempts are logged, including unexpected fallbacks.
use super::super::{Access, Client, Lock, Session};
use rustls::{ServerConfig, ServerConnection, StreamOwned, pki_types::PrivatePkcs8KeyDer};
use std::{
    fs,
    io::{BufRead, BufReader, Read, Write},
    net::{TcpListener, TcpStream},
    path::{Path, PathBuf},
    process::{Command, Stdio},
    sync::{
        Arc, Mutex,
        atomic::{AtomicBool, Ordering},
    },
    thread,
    time::Duration,
};
use ureq::tls::{Certificate, RootCerts, TlsConfig};

pub struct Server {
    pub dir: tempfile::TempDir,
    pub host: String,
    pub root: PathBuf,
    pub file: PathBuf,
    session: Session,
    calls: Arc<Mutex<Vec<String>>>,
    stop: Arc<AtomicBool>,
    thread: Option<thread::JoinHandle<()>>,
}

impl Server {
    pub fn new() -> Self {
        let dir = tempfile::tempdir().unwrap();
        let root = dir.path().join("public");
        let listener = TcpListener::bind(("127.0.0.1", 0)).unwrap();
        listener.set_nonblocking(true).unwrap();
        let host = listener.local_addr().unwrap().to_string();
        let rcgen::CertifiedKey { cert, signing_key } =
            rcgen::generate_simple_self_signed(vec!["127.0.0.1".to_owned()]).unwrap();
        let trust = Certificate::from_der(cert.der()).to_owned();
        let config = Arc::new(
            ServerConfig::builder()
                .with_no_client_auth()
                .with_single_cert(
                    vec![cert.der().clone()],
                    PrivatePkcs8KeyDer::from(signing_key.serialize_der()).into(),
                )
                .unwrap(),
        );
        let tls = TlsConfig::builder()
            .root_certs(RootCerts::new_with_certs(&[trust]))
            .build();
        let session = Session {
            registry: dir.path().join("installed"),
            agent: Client::transport(host.clone(), tls).into(),
        };
        let calls = Arc::new(Mutex::new(Vec::new()));
        let stop = Arc::new(AtomicBool::new(false));
        let server = thread::spawn({
            let root = root.clone();
            let calls = calls.clone();
            let stop = stop.clone();
            move || {
                while !stop.load(Ordering::Acquire) {
                    match listener.accept() {
                        Ok((tcp, _)) => {
                            tcp.set_nonblocking(false).unwrap();
                            tcp.set_read_timeout(Some(Duration::from_secs(5))).unwrap();
                            tcp.set_write_timeout(Some(Duration::from_secs(5))).unwrap();
                            let session = ServerConnection::new(config.clone()).unwrap();
                            serve(StreamOwned::new(session, tcp), &root, &calls);
                        }
                        Err(e) if e.kind() == std::io::ErrorKind::WouldBlock => {
                            thread::sleep(Duration::from_millis(2))
                        }
                        Err(e) => panic!("{e}"),
                    }
                }
            }
        });
        let file = dir.path().join("paper.yu");
        Self {
            dir,
            host,
            root,
            file,
            session,
            calls,
            stop,
            thread: Some(server),
        }
    }

    pub fn take(&self) -> Vec<String> {
        std::mem::take(&mut *self.calls.lock().unwrap())
    }
    pub fn plan(&self, access: Access) -> Lock {
        let mut lock = Lock::open(&self.file, access == Access::Refresh).unwrap();
        lock.access = access;
        assert!(lock.downloads.set(self.session.clone()).is_ok());
        lock
    }
    pub fn publish(&self, name: &str, version: &str, text: &str) {
        let dir = self.dir.path().join("sources").join(name);
        fs::create_dir_all(&dir).unwrap();
        fs::write(
            dir.join("realm.toml"),
            format!("[realm]\nname=\"theme\"\nversion=\"{version}\"\n"),
        )
        .unwrap();
        fs::write(dir.join("colors.yu"), text).unwrap();
        super::super::site::pack(&dir, &self.root.join(name)).unwrap();
    }
    pub fn evict(&self) {
        fs::remove_dir_all(&self.session.registry).unwrap();
    }
}

impl Drop for Server {
    fn drop(&mut self) {
        self.stop.store(true, Ordering::Release);
        let result = self.thread.take().unwrap().join();
        if !thread::panicking() {
            result.unwrap();
        }
    }
}

fn serve(mut s: StreamOwned<ServerConnection, TcpStream>, root: &Path, calls: &Mutex<Vec<String>>) {
    let mut reader = BufReader::new(&mut s);
    let mut start = String::new();
    reader.read_line(&mut start).unwrap();
    let path = start.split_whitespace().nth(1).unwrap();
    assert!(path.starts_with('/') && !path.contains(".."));
    calls.lock().unwrap().push(path.into());
    let mut len = 0;
    loop {
        let mut line = String::new();
        assert!(reader.read_line(&mut line).unwrap() > 0);
        if line == "\r\n" {
            break;
        }
        let line = line.to_ascii_lowercase();
        assert!(!line.starts_with("authorization:") && !line.starts_with("cookie:"));
        if let Some(v) = line.strip_prefix("content-length:") {
            len = v.trim().parse().unwrap();
        }
    }
    let mut body = vec![0; len];
    reader.read_exact(&mut body).unwrap();
    let target = root.join(&path[1..]);
    let (status, bytes) = match path {
        "/failure/yulang.json" => (500, vec![]),
        "/redirect/yulang.json" => (302, vec![]),
        "/git/info/refs?service=git-upload-pack" | "/git/git-upload-pack" => {
            let listing = body.is_empty();
            let mut git = Command::new("git");
            git.current_dir(root.join("git"))
                .args(["upload-pack", "--stateless-rpc"]);
            if listing {
                git.arg("--advertise-refs");
            }
            let mut child = git
                .arg(".")
                .env("GIT_CONFIG_NOSYSTEM", "1")
                .env("GIT_CONFIG_GLOBAL", root.join("no-config"))
                .stdin(Stdio::piped())
                .stdout(Stdio::piped())
                .stderr(Stdio::piped())
                .spawn()
                .unwrap();
            child.stdin.take().unwrap().write_all(&body).unwrap();
            let result = child.wait_with_output().unwrap();
            if !result.status.success() {
                // upload-pack can fail after sending an ERR packet if the
                // requested object has disappeared from the repository.
                assert!(
                    !listing && result.stdout.get(4..8) == Some(b"ERR "),
                    "{result:?}"
                );
            }
            let mut bytes = Vec::new();
            if listing {
                bytes.extend_from_slice(b"001e# service=git-upload-pack\n0000");
            }
            bytes.extend(result.stdout);
            (200, bytes)
        }
        _ if target.is_file() => (200, fs::read(target).unwrap()),
        _ => (404, vec![]),
    };
    let redirect = if status == 302 {
        "Location: /git/yulang.json\r\n"
    } else {
        ""
    };
    write!(
        s,
        "HTTP/1.1 {status} reply\r\n{redirect}Content-Length: {}\r\nConnection: close\r\n\r\n",
        bytes.len()
    )
    .unwrap();
    s.write_all(&bytes).unwrap();
    s.flush().unwrap();
}
