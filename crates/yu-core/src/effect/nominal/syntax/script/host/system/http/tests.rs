use super::*;
use std::{
    io::Write,
    net::{TcpListener, TcpStream},
    thread,
};

const LIMITS: Limits = Limits {
    timeout: Duration::from_secs(4),
    body: 8 * 1024 * 1024,
    headers: 64 * 1024,
};

fn serve(handler: impl FnOnce(TcpStream) + Send + 'static) -> (String, thread::JoinHandle<()>) {
    let listener = TcpListener::bind(("127.0.0.1", 0)).unwrap();
    let url = format!("http://{}/test?q=one", listener.local_addr().unwrap());
    listener.set_nonblocking(true).unwrap();
    let task = thread::spawn(move || {
        let start = Instant::now();
        let socket = loop {
            match listener.accept() {
                Ok((s, _)) => break s,
                Err(e) if e.kind() == io::ErrorKind::WouldBlock => {
                    assert!(start.elapsed() < Duration::from_secs(6));
                    thread::sleep(Duration::from_millis(2));
                }
                Err(error) => panic!("{error}"),
            }
        };
        socket.set_nonblocking(false).unwrap();
        socket
            .set_read_timeout(Some(Duration::from_secs(4)))
            .unwrap();
        handler(socket);
    });
    (url, task)
}

fn receive(socket: &mut impl Read, body: &[u8]) -> String {
    let mut buf = Vec::new();
    while !buf.ends_with(b"\r\n\r\n") {
        let mut byte = [0];
        socket.read_exact(&mut byte).unwrap();
        buf.push(byte[0]);
        assert!(buf.len() < 128 * 1024);
    }
    let mut data = vec![0; body.len()];
    socket.read_exact(&mut data).unwrap();
    assert_eq!(data, body);
    String::from_utf8(buf).unwrap()
}

#[test]
fn get_preserves_non_success_status_and_repeated_fields_without_following() {
    let (url, thread) = serve(|mut s| {
        let head = receive(&mut s, b"");
        assert!(head.starts_with("GET /test?q=one HTTP/1.1\r\n"));
        let head = head.to_ascii_lowercase();
        assert!(head.contains("x-sample: one\r\n"));
        assert!(head.contains("x-sample: two\r\n"));
        s.write_all(b"HTTP/1.1 302 Found\r\nlocation: /again\r\nx-r: a\r\nx-r: b\r\ncontent-length: 3\r\n\r\n\0\xff!").unwrap();
    });
    let headers = [("X-Sample", &b"one"[..]), ("x-sample", &b"two"[..])];
    let response = send(&url, headers, None, LIMITS).unwrap();
    thread.join().unwrap();
    assert_eq!(response.status, 302);
    assert_eq!(response.body, b"\0\xff!");
    let entries: Vec<_> = response
        .headers
        .iter()
        .filter_map(|(k, v)| (k == "x-r").then_some(v.as_slice()))
        .collect();
    assert_eq!(entries, [b"a", b"b"]);
}

#[test]
fn fixed_length_zero_and_exact_length_limits_work_on_both_sides() {
    for data in [&b""[..], &b"\xff\0\x80"[..]] {
        let (url, handle) = serve(move |mut s| {
            let head = receive(&mut s, data);
            assert!(head.starts_with("POST /test?q=one HTTP/1.1\r\n"));
            assert!(
                head.to_ascii_lowercase()
                    .contains(&format!("content-length: {}\r\n", data.len()))
            );
            write!(
                s,
                "HTTP/1.1 404 Missing\r\ncontent-length: {}\r\n\r\n",
                data.len()
            )
            .unwrap();
            s.write_all(data).unwrap();
        });
        let response = send(
            &url,
            [],
            Some(data),
            Limits {
                body: data.len(),
                ..LIMITS
            },
        )
        .unwrap();
        handle.join().unwrap();
        assert_eq!(response.status, 404);
        assert_eq!(response.body, data);
    }
}

#[test]
fn input_failures_do_not_connect() {
    let listener = TcpListener::bind(("127.0.0.1", 0)).unwrap();
    let url = format!("http://{}/", listener.local_addr().unwrap());
    let small = Limits {
        body: 2,
        headers: 80,
        ..LIMITS
    };
    assert!(send(&url, [], Some(b"abc"), small).is_err());
    assert!(send(&url, [("x", &[b'x'; 80][..])], None, small).is_err());
    assert!(send(&url, [("a b", &b"v"[..])], None, small).is_err());
    assert!(send(&url, [("x", &b"a\nb"[..])], None, small).is_err());
    assert!(
        send(
            &url,
            [],
            None,
            Limits {
                timeout: Duration::ZERO,
                ..LIMITS
            }
        )
        .is_err()
    );
    assert!(send(&url, [("Content-Length", &b"1"[..])], Some(b"xy"), small).is_err());
    assert!(send("file:///path", [], None, LIMITS).is_err());
    listener.set_nonblocking(true).unwrap();
    assert_eq!(
        listener.accept().unwrap_err().kind(),
        io::ErrorKind::WouldBlock
    );
}

#[test]
fn oversized_response_headers_and_streamed_bodies_fail() {
    for response in [
        "HTTP/1.1 200 OK\r\nx-r: ".to_owned() + &"a".repeat(90) + "\r\ncontent-length: 0\r\n\r\n",
        "HTTP/1.1 200 OK\r\ntransfer-encoding: chunked\r\n\r\n2\r\nab\r\n2\r\ncd\r\n0\r\n\r\n"
            .to_owned(),
        "HTTP/1.1 200 OK\r\nconnection: close\r\n\r\nabcd".to_owned(),
    ] {
        let (url, thread) = serve(move |mut s| {
            receive(&mut s, b"");
            s.write_all(response.as_bytes()).unwrap();
        });
        assert!(
            send(
                &url,
                [],
                None,
                Limits {
                    body: 3,
                    headers: 80,
                    ..LIMITS
                }
            )
            .is_err()
        );
        thread.join().unwrap();
    }
}

#[test]
fn a_deadline_also_covers_the_response_body() {
    let (url, handle) = serve(|mut s| {
        receive(&mut s, b"");
        s.write_all(b"HTTP/1.1 200 OK\r\ncontent-length: 2\r\n\r\na")
            .unwrap();
        thread::sleep(Duration::from_millis(400));
        let _ = s.write_all(b"b");
    });
    let result = send(
        &url,
        [],
        None,
        Limits {
            timeout: Duration::from_millis(150),
            ..LIMITS
        },
    );
    handle.join().unwrap();
    assert!(result.is_err());
}

#[test]
fn a_private_https_endpoint_requires_its_own_root() {
    use rustls::{ServerConfig, ServerConnection, StreamOwned, pki_types::PrivatePkcs8KeyDer};
    use std::sync::Arc;
    use ureq::tls::{Certificate, RootCerts, TlsConfig};
    let rcgen::CertifiedKey { cert, signing_key } =
        rcgen::generate_simple_self_signed(vec!["127.0.0.1".to_owned()]).unwrap();
    let root = Certificate::from_der(cert.der()).to_owned();
    let config = Arc::new(
        ServerConfig::builder()
            .with_no_client_auth()
            .with_single_cert(
                vec![cert.der().clone()],
                PrivatePkcs8KeyDer::from(signing_key.serialize_der()).into(),
            )
            .unwrap(),
    );
    for trusted in [false, true] {
        let session = ServerConnection::new(config.clone()).unwrap();
        let (url, thread) = serve(move |socket| {
            let mut s = StreamOwned::new(session, socket);
            if trusted {
                receive(&mut s, b"");
                s.write_all(b"HTTP/1.1 200 OK\r\ncontent-length: 3\r\n\r\nyes")
                    .unwrap();
                s.flush().unwrap();
            } else {
                let mut byte = [0];
                assert!(matches!(s.read(&mut byte), Ok(0) | Err(_)));
            }
        });
        let url = url.replace("http://", "https://");
        if trusted {
            let tls = TlsConfig::builder()
                .root_certs(RootCerts::new_with_certs(std::slice::from_ref(&root)))
                .build();
            let reply = exchange(&url, [], None, LIMITS, tls).unwrap();
            assert_eq!(reply.body, b"yes");
        } else {
            assert!(send(&url, [], None, LIMITS).is_err());
        }
        thread.join().unwrap();
    }
}
