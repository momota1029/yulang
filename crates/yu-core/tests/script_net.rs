#![cfg(feature = "syntax")]
//! A mock server is an outermost handler. The prefix and the host state
//! are shared, the user's continuation runs separately for each event.
use yu_core::effect::nominal::syntax::{
    Prelude,
    script::{Host, RunError},
};

#[test]
fn raw_operations_return_results_and_the_helpers_can_throw() {
    let src = r#"our listen p = std::io::net::net::listen p
our send r = std::io::net::server::respond (r.slot,r.payload)
our go p = net::serve p
()"#;
    let lib = Prelude::standard().unwrap();
    let (_, types) = lib.inspect_script(src.into()).unwrap();
    let actual: Vec<_> = types.iter().map(|(_, t)| t.as_deref().unwrap()).collect();
    assert_eq!(
        actual,
        [
            "int -> [net] result (std::io::net::listener) std::io::net::net_err",
            "{payload: std::text::bytes::bytes, slot: std::io::net::respond_slot} -> [server] result () std::io::net::net_err",
            "int -> [net, server, std::io::net::net_err] std::io::net::request",
        ]
    );
    for invalid in [
        "{ my req = net::serve 42; req.respond \"bad\" }",
        "{ my req = net::serve 42; req.slot.handle }",
        "{ my r = net::serve 42; std::io::net::server::respond (r.meta, r.payload) }",
        "std::io::net::server::accept {handle: 1}",
    ] {
        assert!(lib.compile_script(invalid.into()).is_err(), "{invalid}");
    }
}

#[test]
fn one_prefix_two_separate_resumptions_and_a_fresh_host_per_run() {
    let code = Prelude::standard()
        .unwrap()
        .compile_script(
            r#"{
    say "start"
    my l = net::listen 42
    my r = l.accept()
    r.respond (std::text::str::to_bytes ("[" + r.payload.to_utf8_lossy + "]"))
    l.port
}"#
            .into(),
        )
        .unwrap();
    for _ in 0..2 {
        let mut out = Vec::new();
        assert_eq!(
            code.run_with_host(&mut out, 1000, Host::MockServer)
                .unwrap(),
            ["42", "42"]
        );
        assert_eq!(
            out,
            b"start\nmock-server respond 1: [first]\nmock-server respond 2: [second]\n"
        );
    }
}

#[test]
fn a_spent_slot_returns_closed_without_publishing_twice() {
    let code = Prelude::standard()
        .unwrap()
        .compile_script(
            r#"{
    my req = std::io::net::serve 8080
    my first = std::io::net::server::respond (req.slot, req.payload)
    my second = std::io::net::server::respond (req.slot, req.payload)
    case (first, second):
        (result::ok (), result::err net_err::closed) -> "typed:" + req.payload.to_utf8_lossy
        _ -> "unexpected"
}"#
            .into(),
        )
        .unwrap();
    let mut out = Vec::new();
    assert_eq!(
        code.run_with_host(&mut out, 1000, Host::MockServer)
            .unwrap(),
        [r#""typed:first""#, r#""typed:second""#]
    );
    assert_eq!(
        out,
        b"mock-server respond 1: first\nmock-server respond 2: second\n"
    );
}

#[test]
fn user_handlers_get_the_operation_before_the_host() {
    let lib = Prelude::standard().unwrap();
    let code = lib
        .compile_script(
            r#"catch std::io::net::serve 42:
    std::io::net::server::accept l, k -> l.port
    _ -> 12"#
                .into(),
        )
        .unwrap();
    assert_eq!(
        code.run_with_host(&mut Vec::new(), 1000, Host::MockServer)
            .unwrap(),
        ["42"]
    );
    assert!(
        matches!(code.run_with_host(&mut Vec::new(),1000,Host::Unsupported),Err(RunError::Abort(e)) if e.contains("std::io::net::net"))
    );
    let code = lib
        .compile_script(
            r#"my x=std::io::net::net_err::wrap:
    catch net::listen 42:
        std::io::net::net::listen port, k -> k (result::err net_err::closed)
        v -> v
case x:
    result::err net_err::closed -> 33
    _ -> 0"#
                .into(),
        )
        .unwrap();
    assert_eq!(
        code.run_with_host(&mut Vec::new(), 1000, Host::Unsupported)
            .unwrap(),
        ["33"]
    );
    let code = lib
        .compile_script(
            r#"{ my req = net::serve 42; catch req.respond req.payload:
    std::io::net::server::respond p, k -> k (result::ok ())
    v -> v }"#
                .into(),
        )
        .unwrap();
    let mut out = Vec::new();
    assert_eq!(
        code.run_with_host(&mut out, 1000, Host::MockServer)
            .unwrap(),
        ["()", "()"]
    );
    assert!(out.is_empty());
}
