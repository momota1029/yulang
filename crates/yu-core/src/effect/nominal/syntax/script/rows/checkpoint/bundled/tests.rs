use super::*;
use std::cell::Cell;

thread_local! {
    static HIT: Cell<(usize, usize)> = const { Cell::new((0, 0)) };
    pub(super) static DISABLED: Cell<bool> = const { Cell::new(false) };
}

pub(super) fn restored(headers: &[Header]) {
    let mut solved = 0;
    let mut recursive = 0;
    for h in headers.iter().filter(|h| h.scheme.is_some()) {
        solved += 1;
        recursive += usize::from(h.recursive);
    }
    HIT.set((solved, recursive));
}

fn run(script: &Script) -> Vec<u8> {
    let mut out = Vec::new();
    script.run(&mut out, 65536).unwrap();
    out
}

#[test]
fn statistical_functions_recheck_the_client_and_keep_the_last_good_prefix() {
    let lib = Prelude::standard().unwrap();
    let check = |body: &str, arg: &str| {
        lib.compile_script(format!("use std::stats::*\nmy f x = {body}\nsay: f {arg}").into())
    };
    let first = check("mean [x,2]", "4").unwrap();
    assert_eq!(HIT.take(), (0, 0));
    assert_eq!(run(&first), b"3.0\n");
    let edited = check("mean [x,6]", "8").unwrap();
    assert!(HIT.take().0 > 0);
    assert_eq!(run(&edited), b"7.0\n");
    assert_eq!(run(&first), b"3.0\n");
    let wrong = || {
        check("mean [x,6]", "\"bad\"")
            .err()
            .expect("number required")
    };
    let warm = wrong();
    assert!(HIT.take().0 > 0);
    // A different set of imports and a failed initializer cannot evict the old group.
    assert!(
        lib.compile_script("use std::stats::series::*\nsay: rolling_mean 2 [false]".into())
            .is_err()
    );
    assert_eq!(HIT.take(), (0, 0));
    assert_eq!(run(&check("mean [x,6]", "2").unwrap()), b"4.0\n");
    assert!(HIT.take().0 > 0);
    RECENT.take();
    let cold = wrong();
    assert_eq!(format!("{warm:?}"), format!("{cold:?}"));
    assert!(RECENT.with_borrow(Vec::is_empty));
}

#[cfg(not(target_family = "wasm"))]
#[test]
fn alternating_imports_recheck_clients_and_evict_only_after_success() {
    let lib = Prelude::standard().unwrap();
    let stats = |v| lib.compile_script(format!("use std::stats::*\nsay: mean [2,{v}]").into());
    let series = || {
        lib.compile_script("use std::stats::series::*\nsay: rolling_mean 2 [1,3]".into())
            .unwrap()
    };
    let other = |body| lib.compile_script(format!("use std::stats::dataframe::*\n{body}").into());

    assert_eq!(run(&stats("4").unwrap()), b"3.0\n");
    series();
    assert_eq!(HIT.take(), (0, 0));
    let newest = RECENT.with_borrow(|slots| slots[0].1.clone());
    let wrong = stats("true").err().unwrap();
    assert!(HIT.take().0 > 0);
    RECENT.with_borrow(|slots| assert!(Rc::ptr_eq(&newest, &slots[0].1)));
    drop(newest);
    assert!(other("my bad:bool = 123").is_err());
    assert_eq!(HIT.take(), (0, 0));
    assert_eq!(run(&stats("8").unwrap()), b"5.0\n");
    assert!(HIT.take().0 > 0);
    other("say 1").unwrap();
    assert_eq!(HIT.take(), (0, 0));
    assert_eq!(RECENT.with_borrow(Vec::len), 2);
    assert_eq!(run(&stats("6").unwrap()), b"4.0\n");
    assert!(HIT.take().0 > 0);
    series();
    assert_eq!(HIT.take(), (0, 0));
    RECENT.take();
    assert_eq!(stats("true").err().unwrap(), wrong);
}

#[test]
fn only_the_library_survives_a_change_of_imports_and_client_headers() {
    let lib = Prelude::standard().unwrap();
    let compile = |source: &str| lib.compile_script(source.into());
    let old = compile("use std::stats::*\nmy old x = mean [x,2]\nsay: old 4").unwrap();
    assert_eq!(HIT.take().0, 0);
    let new =
        compile("use std::stats::mean\nmy g (x:float) = mean [x,6.0]\nmy h x = g x\nsay: h 8")
            .unwrap();
    assert!(HIT.take().0 > 0);
    assert_eq!(run(&new), b"7.0\n");
    assert_eq!(run(&old), b"3.0\n");
    // The old entry is not a provider in the current one.
    let wrong = || {
        compile("use std::stats::*\nmy fresh x = old x\nsay: fresh 1")
            .err()
            .unwrap()
    };
    let warm = wrong();
    assert!(HIT.take().0 > 0);
    RECENT.take();
    DISABLED.set(true);
    assert_eq!(format!("{warm:?}"), format!("{:?}", wrong()));
    DISABLED.set(false);
}

pub(super) fn paper(number: usize) -> Arc<str> {
    format!(
        r#"use std::mark::format::*
use std::mark::typeset::*
use std::mark::ams::article::*
say {number}
amsart(manuscript::get())

...

\title: Notes on intervals

# Introduction

Revision {number}."#
    )
    .into()
}

#[test]
fn editing_manuscript_code_restores_recursive_groups_and_reruns_the_entry() {
    let mut session = ManuscriptSession::new(std::path::Path::new("main.yu"), "paper", "site");
    for number in [91, 92] {
        let (image, rebound) = session.compile(paper(number), |_| {}).unwrap();
        assert!(!rebound);
        let (solved, recursive) = HIT.take();
        assert_eq!(solved > 0, number == 92);
        assert_eq!(recursive > 0, number == 92);
        let mut output = Vec::new();
        image
            .run_with_args(&mut output, 65536, Host::Native, &["--html".into()])
            .unwrap();
        assert!(output.starts_with(format!("{number}\n").as_bytes()));
    }
}

#[test]
fn user_types_and_child_scopes_do_not_enter_the_standard_snapshot() {
    let lib = Prelude::standard().unwrap();
    for declaration in ["struct Point {x:int}", "mod child:\n    pub f x=x"] {
        let src = format!("use std::stats::*\n{declaration}\nsay: mean [2.0,4.0]");
        let script = lib.compile_script(src.into()).unwrap();
        assert_eq!(run(&script), b"3.0\n");
        assert!(RECENT.with_borrow(Vec::is_empty));
    }
}

// Every pair checks the same new client. Disable just the prefix shortcut,
// leaving the shared parser and standard primitive schemes warm on both sides.
#[test]
#[ignore = "paired inference cost measurement"]
fn measure_changed_clients() {
    let lib = Prelude::standard().unwrap();
    let stats = include_str!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../examples/stats/queue_lengths.yu"
    ));
    for label in ["queue", "ams"] {
        let mut manuscript =
            ManuscriptSession::new(std::path::Path::new("main.yu"), "paper", "site");
        for i in 0..4 {
            let source: Arc<str> = if label == "queue" {
                stats
                    .replace("[2,5,5,0", &format!("[{},5,5,0", i + 2))
                    .into()
            } else {
                paper(i + 91)
            };
            for off in [i % 2 == 0, i % 2 != 0] {
                DISABLED.set(off);
                // A fresh document session forces both sides through the
                // checker, even when the second sample repeats this edit.
                if label == "ams" {
                    manuscript =
                        ManuscriptSession::new(std::path::Path::new("main.yu"), "paper", "site");
                }
                let start = std::time::Instant::now();
                if label == "queue" {
                    std::hint::black_box(lib.compile_script(source.clone()).unwrap());
                } else {
                    let (script, rebound) = manuscript.compile(source.clone(), |_| {}).unwrap();
                    assert!(!rebound);
                    std::hint::black_box(script);
                }
                let elapsed = start.elapsed().as_micros();
                let (solved, recursive) = HIT.take();
                assert_eq!(solved > 0, !off && i > 0);
                eprintln!(
                    "{label} {i} disabled={off} us={elapsed} reused={solved} recursive={recursive}"
                );
            }
        }
    }
    DISABLED.set(false);
}

#[test]
fn the_manuscript_reader_changes_the_operation_numbers() {
    let lib = Prelude::standard().unwrap();
    for tail in ["", "\n...\nA paragraph.", ""] {
        let source = format!("use std::mark::typeset::*\nsay 1{tail}");
        let image = lib.compile_script(source.into()).unwrap();
        assert_eq!(run(&image), b"1\n");
        assert_eq!(HIT.take(), (0, 0));
        assert_eq!(
            RECENT.with_borrow(|slots| slots.first().map(|(key, _)| key.manuscript)),
            Some(!tail.is_empty())
        );
    }
}

#[test]
fn a_register_run_keeps_current_statistics_arguments() {
    for n in [3, 5] {
        let source = format!("use std::stats::*\nsay: mean [1.0,{n}.0]");
        RunInput::standard(&source.into(), None, true, true)
            .unwrap()
            .execute(|target| {
                let out = match target {
                    RunTarget::Registers(program) => program.run(4096).unwrap(),
                    RunTarget::Script(image, _) => run(image),
                };
                assert_eq!(out, format!("{}.0\n", (n + 1) / 2).as_bytes());
                Ok(Vec::new())
            })
            .unwrap();
        assert_eq!(HIT.take().0 > 0, n == 5);
    }
}
