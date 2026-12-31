use super::*;
use std::cell::Cell;

thread_local! {
    pub(super) static EAGER: Cell<bool> = const { Cell::new(false) };
    pub(super) static SAVED: Cell<usize> = const { Cell::new(0) };
}

#[test]
fn collect_complete_signatures_without_retaining_their_argument_lists() {
    let lib = Prelude::standard().unwrap();
    let source: String = (0..128)
        .map(|i| format!("pub f{i} x = (x,{i},x)\n"))
        .collect();
    let run = |eager| {
        EAGER.set(eager);
        SAVED.set(0);
        let report = lib.check_at(source.clone().into(), None, true).unwrap();
        (report, SAVED.get())
    };
    let (expected, eager) = run(true);
    let (report, delayed) = run(false);
    assert_eq!(report, expected);
    assert_eq!(report.1.len(), 128);
    assert!(report.1.iter().all(|(_, t)| t.is_some()));
    assert!(eager >= 128);
    assert_eq!(delayed, 0);
}

#[test]
fn calls_still_read_each_environment_and_report_the_same_failures() {
    let lib = Prelude::standard().unwrap();
    for src in [
        "pub pass f x = f x\nmy inc x = x + 1\nsay: (pass inc 1, pass inc 2.0)",
        "pub square x = x*x\nsay: (square 2, square 2.0)",
        "pub twice f x = f(f x)\nsay: twice (\\v -> v+2) 3",
        "pub pick x = if x.0 < 0: x.0 else: x.1\nsay: pick (2,3)",
        "pub f x = if x == 1: x else: x+true\nsay: 0",
        "pub f x = builtin::str_decimal x\nsay: (f \"12\",f \"23\")",
        "pub get x = x.a\nsay: (get {a:3,},get {a:false,})",
        "pub f x = x + true\nsay: 0",
    ] {
        let run = |eager| {
            EAGER.set(eager);
            let checked = lib.check_at(src.into(), None, true);
            let executed = lib.inspect_at(src.into(), None).map(|(script, types)| {
                let mut out = Vec::new();
                let result = script.run(&mut out, 1024);
                (types, format!("{result:?}"), out)
            });
            (checked, executed)
        };
        assert_eq!(run(true), run(false), "{src}");
    }
}

#[test]
fn cps_still_receives_operand_lists() {
    let lib = Prelude::standard().unwrap();
    SAVED.set(0);
    let source = "pub f x = (x,x)\nsay: f 3";
    let _ = lib.compile_cps_at(source.into(), None).unwrap();
    assert!(SAVED.get() > 0);
}
