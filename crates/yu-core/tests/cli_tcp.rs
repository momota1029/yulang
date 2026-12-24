//! Public CLI running Y2's local, multi-shot TCP experiment.
#![cfg(all(feature = "syntax", not(target_family = "wasm")))]

use std::{
    io::{BufRead, BufReader, Read, Write},
    net::{Ipv4Addr, Shutdown, SocketAddr, TcpStream},
    process::{Child, Command, Stdio},
    sync::mpsc::{self, Receiver},
    time::Duration,
};

const WAIT: Duration = Duration::from_secs(15);

// Reap the listener even if a client assertion fails.
struct Server(Child);
impl Drop for Server {
    fn drop(&mut self) {
        let _ = self.0.kill();
        let _ = self.0.wait();
    }
}

fn launch(source: &str) -> (Server, SocketAddr, Receiver<String>) {
    let mut listener = Server(
        Command::new(env!("CARGO_BIN_EXE_yulang"))
            .args(["run", "-e", source])
            .env("YULANG_CACHE", "off")
            .stdin(Stdio::null())
            .stdout(Stdio::piped())
            .spawn()
            .unwrap(),
    );
    let stdout = listener.0.stdout.take().unwrap();
    let (tx, rx) = mpsc::channel();
    std::thread::spawn(move || {
        for line in BufReader::new(stdout).lines().map_while(Result::ok) {
            if tx.send(line).is_err() {
                break;
            }
        }
    });
    let port: u16 = rx.recv_timeout(WAIT).unwrap().parse().unwrap();
    assert_ne!(port, 0);
    (listener, (Ipv4Addr::LOCALHOST, port).into(), rx)
}

fn connect(addr: SocketAddr) -> TcpStream {
    let socket = TcpStream::connect_timeout(&addr, WAIT).unwrap();
    socket.set_read_timeout(Some(WAIT)).unwrap();
    socket.set_write_timeout(Some(WAIT)).unwrap();
    socket
}

fn exchange(mut socket: TcpStream, data: &[u8]) -> Vec<u8> {
    socket.write_all(data).unwrap();
    socket.shutdown(Shutdown::Write).unwrap();
    let mut reply = Vec::new();
    socket.read_to_end(&mut reply).unwrap();
    reply
}

#[test]
fn eof_delimits_each_binary_request_and_each_response_is_spent_once() {
    let source = r#"my l = net::listen 0
say l.port
my r = l.accept()
r.respond r.payload
case std::io::net::server::respond (r.slot, r.payload):
    result::err net_err::closed -> say "closed"
    _ -> say "unexpected""#;
    let (_server, addr, lines) = launch(source);
    let mut earlier = connect(addr);
    earlier.write_all(b"a").unwrap();
    // The first sender has not reached EOF yet. A later sender may finish.
    for request in [Vec::new(), vec![0, 0xff, 13, 10], vec![0xa5; 33_000]] {
        assert_eq!(exchange(connect(addr), &request), request);
        assert_eq!(lines.recv_timeout(WAIT).unwrap(), "closed");
    }
    assert_eq!(exchange(earlier, b"bc"), b"abc");
    assert_eq!(lines.recv_timeout(WAIT).unwrap(), "closed");
}

#[test]
fn a_branch_can_return_without_responding() {
    let source = r#"my l = net::listen 0
say l.port
my r = l.accept()
say r.payload.len"#;
    let (_server, addr, lines) = launch(source);
    for request in [b"abc".as_slice(), b"de"] {
        assert!(exchange(connect(addr), request).is_empty());
        assert_eq!(lines.recv_timeout(WAIT).unwrap(), request.len().to_string());
    }
}

#[test]
fn invalid_and_busy_ports_are_typed_errors() {
    let code = r#"my l = net::listen 0
case std::io::net::net::listen l.port:
    result::err (net_err::already_bound _) -> say "busy"
    _ -> say "unexpected"
case std::io::net::net::listen 65536:
    result::err (net_err::failed _) -> say "invalid"
    _ -> say "unexpected""#;
    let out = Command::new(env!("CARGO_BIN_EXE_yulang"))
        .args(["run", "-e", code])
        .output()
        .unwrap();
    assert!(out.status.success(), "{out:?}");
    assert_eq!(out.stdout, b"busy\ninvalid\n");
}
