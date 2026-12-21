//! Actual host selection is part of each case. Fallback would mask a missing lowering.
use yu_core::effect::nominal::syntax::{
    Prelude,
    script::{Host, RunError, RunTarget, ScriptError},
};

fn run_host(text: &str, host: Host, args: &[String]) -> (Vec<u8>, Result<(), ScriptError>) {
    let lib = Prelude::standard().unwrap();
    let mut output = Vec::new();
    let result = lib.run_selected(text.into(), None, false, true, |target| {
        let RunTarget::Registers(program) = target else {
            panic!("required the register interpreter for {text}")
        };
        program.run_with_args(&mut output, 1000, host, args)?;
        Ok(Vec::new())
    });
    (output, result.map(drop))
}

fn same_host(text: &str, host: Host, args: &[String]) -> Vec<u8> {
    let mut old = Vec::new();
    let expected = Prelude::standard()
        .unwrap()
        .run_at(text.into(), None, &mut old, 1000, host, args)
        .map(drop);
    let (new, result) = run_host(text, host, args);
    assert_eq!(format!("{result:?}"), format!("{expected:?}"), "{text}");
    assert_eq!(new, old, "{text}");
    assert!(
        !matches!(expected, Err(ScriptError::Compile(_))),
        "{text}: {expected:?}"
    );
    new
}

#[test]
fn host_arguments_belong_to_each_invocation() {
    let text = "my argv() = std::io::args::get()\nsay (argv())\nsay (args::get())";
    let lib = Prelude::standard().unwrap();
    lib.run_selected(text.into(), None, false, true, |target| {
        let RunTarget::Registers(program) = target else {
            panic!("arguments")
        };
        let mut buf = Vec::new();
        program.run_to(&mut buf, 100)?;
        assert_eq!(buf, b"[]\n[]\n");
        let mut output = Vec::new();
        program.run_with_args(
            &mut output,
            100,
            Host::Native,
            &["--".into(), "a b".into(), "猫".into()],
        )?;
        assert_eq!(output, "[--, a b, 猫]\n[--, a b, 猫]\n".as_bytes());
        Ok(Vec::new())
    })
    .unwrap();
}

#[test]
fn an_argument_handler_precedes_the_host() {
    let code = "my run (x: [args] _) = catch x: args::get(), k -> k [\"mock\"]\nsay (run (std::io::args::get()))";
    assert_eq!(
        same_host(code, Host::Preview, &["external".into()]),
        b"[mock]\n"
    );
    same_host("args::get()", Host::Unsupported, &[]);
}

#[test]
fn clock_is_read_at_the_visible_request() {
    let code = "say 1\nsay ((std::time::clock::now()).epoch_nanos > 0)";
    let (bytes, result) = run_host(code, Host::Native, &[]);
    result.unwrap();
    assert_eq!(bytes, b"1\ntrue\n");
    assert_eq!(same_host(code, Host::Preview, &[]), b"1\n");
    let intercepted = r#"my fake(x: [std::time::clock] _) = catch x:
    std::time::clock::now(), k -> k (std::time::instant { epoch_nanos: 123 })
    value -> value
say ((fake (std::time::clock::now())).epoch_nanos)"#;
    assert_eq!(same_host(intercepted, Host::Preview, &[]), b"123\n");
}

#[test]
fn argument_requests_use_the_explicit_register_host() {
    let lib = Prelude::standard().unwrap();
    let mut output = Vec::new();
    lib.run_selected(
        "say 1\nsay (args::get())".into(),
        None,
        false,
        true,
        |target| {
            let RunTarget::Registers(script) = target else {
                panic!("expected argument support")
            };
            script.run_with_args(&mut output, 20, Host::Preview, &["--x".into()])?;
            Ok(Vec::new())
        },
    )
    .unwrap();
    assert_eq!(output, b"1\n[--x]\n");
}

#[test]
fn the_application_owns_the_diagnostic_even_for_a_first_class_operation() {
    for text in [
        "my read = std::time::clock::now\nsay ((read()).epoch_nanos)",
        "my invoke f = f()\nsay ((invoke std::time::clock::now).epoch_nanos)",
    ] {
        assert_eq!(same_host(text, Host::Preview, &[]), b"");
        let (_, error) = run_host(text, Host::Preview, &[]);
        let Err(ScriptError::Runtime(RunError::Abort(message))) = error else {
            panic!("{error:?}")
        };
        assert!(
            message.contains("std::time::clock") && message.contains("^^\n"),
            "{message}"
        );
    }
}

#[test]
fn shadowing_and_replaying_an_argument_request_do_not_invoke_the_host() {
    let local = "act args:\n    our get: () -> int\nsay (catch args::get(): args::get(), k -> 3)";
    assert_eq!(same_host(local, Host::Native, &[]), b"3\n");
    let twice = r#"my run (x: [args] _) = catch x:
    args::get(), k -> k ["first"] + k ["second"]
    y -> y
say (run (args::get()))"#;
    assert_eq!(
        same_host(twice, Host::Preview, &["outer".into()]),
        b"[first, second]\n"
    );
}
