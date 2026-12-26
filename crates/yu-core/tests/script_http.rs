//! §8.5. Run the same operation through a script handler, a denied
//! provider and the native provider. The only server is on loopback.
#![cfg(all(feature = "syntax", not(target_family = "wasm")))]

use std::{
    io::{self, Read, Write},
    net::{TcpListener, TcpStream},
    process::Command,
    thread,
    time::{Duration, Instant},
};
use yu_core::effect::nominal::syntax::{
    Cause, Prelude,
    script::{Host, RunError},
};

fn run(src: &str, host: Host) -> String {
    let script = Prelude::standard()
        .unwrap()
        .compile_script(src.into())
        .unwrap_or_else(|err| panic!("{src}\n{err:?}"));
    let mut out = Vec::new();
    script.run_with_host(&mut out, 512, host).unwrap();
    String::from_utf8(out).unwrap()
}

#[test]
fn a_handler_observes_defaults_and_the_empty_header_shape() {
    let source = r#"my q = catch std::io::http::get "never" []:
    std::io::http::http::exchange (post,url,fields,body,ms,b,h), k ->
        say post
        say body.len
        say ms
        say b
        say h
        my a = std::text::str::to_bytes url
        k (result::ok (std::io::http::response {status:404, headers:fields, body:a}))
    x -> x
say q.status
say q.body.to_utf8_lossy
say: builtin::length q.headers"#;
    assert_eq!(
        run(source, Host::Preview),
        "false\n0\n30000\n8388608\n65536\n404\nnever\n0\n"
    );
}

#[test]
fn a_handler_receives_mapped_headers_in_order() {
    let source = r#"my q = catch std::io::http::post "never" (["one","two"].map (\v -> ("x",std::text::str::to_bytes v))) (std::text::str::to_bytes "body"):
    std::io::http::http::exchange (post,url,fields,body,ms,b,h), k ->
        say post
        say body.len
        say ms
        say b
        say h
        my a = std::text::str::to_bytes url
        k (result::ok (std::io::http::response {status:404, headers:fields, body:a}))
    x -> x
say q.status
say q.body.to_utf8_lossy
say: builtin::length q.headers
say: q.headers.map (\(key,x) -> (key,x.to_utf8_lossy))"#;
    assert_eq!(
        run(source, Host::Native),
        "true\n4\n30000\n8388608\n65536\n404\nnever\n2\n[(x, one), (x, two)]\n"
    );
}

#[test]
fn a_named_import_can_be_used_as_a_constructor_and_in_annotations() {
    let source = r#"use std::io::http::limits as cap
my read (c:cap) = c.timeout_ms
my c = cap {timeout_ms:123, body_bytes:25, header_bytes:80}
say: read c
my q = catch std::io::http::get_with_limits "never" [] c:
    std::io::http::http::exchange (post,url,fields,body,ms,b,h), k ->
        say post
        say body.len
        say ms
        say b
        say h
        my a = std::text::str::to_bytes url
        k (result::ok (std::io::http::response {status:404, headers:fields, body:a}))
    x -> x
say q.status
say q.body.to_utf8_lossy
say: builtin::length q.headers"#;
    assert_eq!(
        run(source, Host::Preview),
        "123\nfalse\n0\n123\n25\n80\n404\nnever\n0\n"
    );
}

#[test]
fn two_resumptions_can_return_distinct_headers_and_codes() {
    let src = r#"use std::io::http::*
my total url =
    my r = get url []
    r.status + (builtin::length r.headers) + r.body.len
say: catch total "abcd":
    std::io::http::http::exchange (_,url,_,empty,_,_,_), k ->
        my a = std::text::str::to_bytes url
        my x = response {body:empty, headers:[], status:201}
        my y = response {body:a, headers:[("x",a)], status:404}
        k (result::ok x) + k (result::ok y)
    n -> n"#;
    assert_eq!(run(src, Host::Preview), "610\n");
}

#[test]
fn a_mock_error_reaches_the_outer_handler() {
    let source = r#"my s = catch (catch std::io::http::get "bad" []:
    std::io::http::http::exchange _, k -> k (result::err (http_err::failed "stopped"))
    x -> x):
    http_err::failed why, _ -> why
    _ -> "unexpected"
say s"#;
    assert_eq!(run(source, Host::Preview), "stopped\n");
}

#[test]
fn neither_direction_accepts_mistyped_or_unwrapped_columns() {
    let lib = Prelude::standard().unwrap();
    let good = r#"my q = catch std::io::http::get "never" [("x",std::text::str::to_bytes "a")]:
    std::io::http::http::exchange (post,url,fields,body,ms,b,h), k ->
        say post
        say body.len
        say ms
        say b
        say h
        my a = std::text::str::to_bytes url
        k (result::ok (std::io::http::response {status:404, headers:fields, body:a}))
    x -> x
say q.status
say q.body.to_utf8_lossy
say: builtin::length q.headers"#;
    assert!(lib.compile_script(good.into()).is_ok());
    for broken in [
        good.replace("std::text::str::to_bytes \"a\"", "\"a\""),
        good.replace("headers:fields", "headers:[(0,a)]"),
        good.replace("headers:fields", "headers:[(\"x\",1)]"),
        good.replace("body:a", "body:url"),
        good.replace("status:404", "status:true"),
        good.replace("std::io::http::response ", ""),
        good.replace("say body.len", "say body.data"),
        good.replace("say q.status", "say q.body.data"),
    ] {
        assert!(
            lib.compile_script(broken.clone().into()).is_err(),
            "{broken}"
        );
    }
}

#[test]
fn an_unsupported_host_does_not_open_a_socket() {
    let listener = TcpListener::bind(("127.0.0.1", 0)).unwrap();
    listener.set_nonblocking(true).unwrap();
    let src = format!(
        "my r = std::io::http::get \"http://{}/\" []\nsay r.status",
        listener.local_addr().unwrap()
    );
    let script = Prelude::standard()
        .unwrap()
        .compile_script(src.into())
        .unwrap();
    for host in [Host::Preview, Host::Unsupported, Host::MockServer] {
        let mut out = Vec::new();
        let err = script.run_with_host(&mut out, 512, host).unwrap_err();
        assert!(
            matches!(err, RunError::Abort(msg) if msg.contains("yulang.unsupported-host-capability") && msg.contains("std::io::http"))
        );
        assert!(out.is_empty());
    }
    assert_eq!(
        listener.accept().unwrap_err().kind(),
        io::ErrorKind::WouldBlock
    );
}

#[test]
fn limits_and_bad_inputs_are_catchable_before_connecting() {
    let listener = TcpListener::bind(("127.0.0.1", 0)).unwrap();
    listener.set_nonblocking(true).unwrap();
    let base = format!("http://{}/", listener.local_addr().unwrap());
    let src = r#"use std::io::http::*
my b = std::text::str::to_bytes "123"
my attempt url h ms size cap =
    my l = limits {timeout_ms:ms,body_bytes:size,header_bytes:cap}
    catch post_with_limits url h b l:
        http_err::failed _, _ -> true
        _ -> false
say: attempt "URL" [] 5000 2 1024
say: attempt "URL" [("x",b)] 5000 3 8
say: attempt "URL" [("bad key",b)] 5000 3 1024
say: attempt "URL" [] 0 3 1024
say: attempt "URL" [] 5000 (-1) 1024
say: attempt "URL" [] 5000 3 9999999999999999999999999
say: attempt "file:///missing" [] 5000 3 1024"#
        .replace("URL", &base);
    assert_eq!(run(&src, Host::Native), "true\n".repeat(7));
    assert_eq!(
        listener.accept().unwrap_err().kind(),
        io::ErrorKind::WouldBlock
    );
}

fn accept(listener: &TcpListener) -> TcpStream {
    let deadline = Instant::now() + Duration::from_secs(15);
    loop {
        match listener.accept() {
            Ok((stream, _)) => {
                stream.set_nonblocking(false).unwrap();
                stream
                    .set_read_timeout(Some(Duration::from_secs(4)))
                    .unwrap();
                stream
                    .set_write_timeout(Some(Duration::from_secs(4)))
                    .unwrap();
                return stream;
            }
            Err(e) if e.kind() == io::ErrorKind::WouldBlock && Instant::now() < deadline => {
                thread::sleep(Duration::from_millis(5))
            }
            Err(err) => panic!("loopback accept failed: {err}"),
        }
    }
}

fn receive(stream: &mut TcpStream) -> Vec<u8> {
    let mut head = Vec::new();
    while !head.ends_with(b"\r\n\r\n") {
        let mut byte = [0];
        stream.read_exact(&mut byte).unwrap();
        head.push(byte[0]);
        assert!(head.len() <= 1024);
    }
    head.make_ascii_lowercase();
    head
}

#[test]
fn the_cli_round_trips_opaque_octets_and_does_not_follow_redirects() {
    let listener = TcpListener::bind(("127.0.0.1", 0)).unwrap();
    listener.set_nonblocking(true).unwrap();
    let url = format!("http://{}", listener.local_addr().unwrap());
    let server = thread::spawn(move || {
        let mut get = accept(&listener);
        assert!(receive(&mut get).starts_with(b"get /read http/1.1\r\n"));
        get.write_all(b"HTTP/1.1 302 Found\r\nX-Bin: \xff\r\nLocation: /wrong\r\nx-bin: \x80\r\nContent-Length: 3\r\n\r\n\0\xff!").unwrap();
        drop(get);
        let mut post = accept(&listener);
        let head = receive(&mut post);
        assert!(head.starts_with(b"post /write http/1.1\r\n"));
        let values: Vec<_> = head
            .split(|b| *b == b'\n')
            .filter_map(|line| line.strip_prefix(b"x-bin: "))
            .collect();
        assert_eq!(values, [b"\xff\r", b"\x80\r"]);
        let mut body = [0; 3];
        post.read_exact(&mut body).unwrap();
        assert_eq!(body, *b"\0\xff!");
        post.write_all(b"HTTP/1.1 503 Error\r\nContent-Length: 3\r\n\r\n\0\xff!")
            .unwrap();
    });
    let source = r#"use std::io::http::*
my x = get "URL/read" []
say x.status
my keep acc (name,v) =
    if name == "x-bin": acc + [(name,v)]
    else: acc
my names = x.headers.fold [] keep
say: names.map (\(key,value) -> (key, std::text::bytes::index_raw value 0))
my bounds = limits {timeout_ms:5000, body_bytes:3, header_bytes:1024}
my y = post_with_limits "URL/write" names x.body bounds
say y.status
say y.body.len
say: std::text::bytes::index_raw y.body 1"#
        .replace("URL", &url);
    let result = Command::new(env!("CARGO_BIN_EXE_yulang"))
        .args(["run", "-e", &source])
        .env("YULANG_CACHE", "off")
        .output()
        .unwrap();
    assert!(
        result.status.success() && result.stderr.is_empty(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
    server.join().unwrap();
    assert_eq!(
        result.stdout,
        b"302\n[(x-bin, 255), (x-bin, 128)]\n503\n3\n255\n"
    );
}

#[test]
fn a_public_record_keeps_its_identity_through_reexports_and_shadowing() {
    for (source, output) in [
        (
            r#"pub mod client:
    use std::io::http::limits as cap
    pub limit = cap {timeout_ms:7, body_bytes:1, header_bytes:2}
say client::limit.timeout_ms"#,
            "7\n",
        ),
        (
            r#"pub mod client:
    pub use std::io::http::limits as cap
use client::cap
my v = cap {timeout_ms:7, body_bytes:1, header_bytes:2}
say v.timeout_ms"#,
            "7\n",
        ),
        (
            r#"use std::io::http::*
struct limits { v:int }
my x = limits {v:10}
say x.v
my bounds = std::io::http::limits {timeout_ms:1,body_bytes:2,header_bytes:3}
say bounds.body_bytes"#,
            "10\n2\n",
        ),
        (
            r#"use std::io::http::*
my limits n = n + 1
say: limits 3"#,
            "4\n",
        ),
    ] {
        assert_eq!(run(source, Host::Preview), output, "{source}");
    }
    let conflict = r#"use std::io::http::limits
struct limits { v:int }
my x = limits {v:10}
say x.v"#;
    let lib = Prelude::standard().unwrap();
    let error = lib.compile_script(conflict.into()).err().unwrap();
    assert_eq!(error.cause, Cause::Duplicate("limits".into()));
    assert!(conflict[error.range].trim().starts_with("struct limits"));
    let missing = r#"my bad () = limits {timeout_ms:7, body_bytes:1, header_bytes:2}
my g x = std::io::http::get x []
say 3"#;
    assert_eq!(
        lib.compile_script(missing.into()).err().unwrap().cause,
        Cause::Unknown("limits".into())
    );
}

#[test]
fn unused_functions_still_check_the_header_and_limit_types() {
    let lib = Prelude::standard().unwrap();
    for bad in [
        r#"post "never" [("x", "wrong")] (std::text::str::to_bytes "")"#,
        r#"get "never" [(0, std::text::str::to_bytes "")]"#,
        r#"get "never" [("key", std::text::path::of_bytes (std::text::str::to_bytes ""))]"#,
        r#"get_with_limits "never" [] {timeout_ms:1, header_bytes:1, body_bytes:1}"#,
        r#"get_with_limits "never" [] (limits {timeout_ms:"abc", header_bytes:1, body_bytes:1})"#,
        r#"get_with_limits "never" [] (limits {timeout_ms:1, header_bytes:1})"#,
        r#"get "never" [("x",1)]"#,
    ] {
        let src = format!("use std::io::http::*\nmy bad () = {bad}\nsay 3");
        assert_eq!(
            lib.compile_script(src.into()).err().unwrap().cause,
            Cause::InconsistentTypes,
            "{bad}"
        );
    }
}

#[test]
fn one_buffer_can_occupy_both_the_header_and_body_slots() {
    let listener = TcpListener::bind(("127.0.0.1", 0)).unwrap();
    listener.set_nonblocking(true).unwrap();
    let url = format!("http://{}/", listener.local_addr().unwrap());
    let server = thread::spawn(move || {
        let mut stream = accept(&listener);
        let head = receive(&mut stream);
        assert!(
            head.split(|x| *x == b'\n')
                .any(|line| line == b"x-value: shared\r")
        );
        let mut body = [0; 6];
        stream.read_exact(&mut body).unwrap();
        assert_eq!(&body, b"shared");
        stream
            .write_all(b"HTTP/1.1 200 OK\r\nContent-Length: 0\r\n\r\n")
            .unwrap();
    });
    let src = r#"use std::io::http::*
my data = std::text::str::to_bytes "shared"
my r = post "URL" [("X-Value",data)] data
say r.status"#
        .replace("URL", &url);
    assert_eq!(run(&src, Host::Native), "200\n");
    server.join().unwrap();
}

#[test]
fn a_response_over_the_limit_is_catchable_and_is_not_cached() {
    let listener = TcpListener::bind(("127.0.0.1", 0)).unwrap();
    listener.set_nonblocking(true).unwrap();
    let url = format!("http://{}/", listener.local_addr().unwrap());
    let server = thread::spawn(move || {
        for body in ["long", "ok"] {
            let mut stream = accept(&listener);
            assert!(receive(&mut stream).starts_with(b"get / http/1.1\r\n"));
            write!(stream, "HTTP/1.1 200 OK\r\nConnection: close\r\n\r\n{body}").unwrap();
        }
    });
    let src = r#"use std::io::http::*
my bounds = limits {timeout_ms:5000,body_bytes:2,header_bytes:1024}
my value = catch get_with_limits "URL" [] bounds:
    http_err::failed _, _ -> "failed"
    r -> r.body.to_utf8_lossy
say value"#
        .replace("URL", &url);
    let script = Prelude::standard()
        .unwrap()
        .compile_script(src.into())
        .unwrap();
    for expected in ["failed\n", "ok\n"] {
        let mut out = Vec::new();
        script.run_with_host(&mut out, 512, Host::Native).unwrap();
        assert_eq!(out, expected.as_bytes());
    }
    server.join().unwrap();
}
