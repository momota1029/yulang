use super::*;

fn install(source: &str, run: bool) {
    let lib = Prelude::standard().unwrap();
    let data = generate::record(lib, source.into(), run).unwrap();
    assert!(RECENT.with_borrow(Vec::is_empty));
    generate::TEST.replace(Some(data.into()));
}

#[test]
fn a_fresh_client_can_use_a_checked_stats_import() {
    install("use std::stats::*\nsay 1", false);
    let lib = Prelude::standard().unwrap();
    let compile = |v: &str| {
        lib.compile_script(format!("use std::stats::mean\nmy f x = mean [x,2]\nsay: f {v}").into())
    };
    let image = compile("4").unwrap();
    assert!(INSTALLED.take() > 0);
    let mut out = Vec::new();
    image.run(&mut out, 65536).unwrap();
    assert_eq!(out, b"3.0\n");
    RECENT.take();
    let annotated = lib
        .compile_script("use std::stats::*\nmy g (x:float) = mean [x,2.0]\nsay: g 6".into())
        .unwrap();
    assert!(INSTALLED.take() > 0);
    out.clear();
    annotated.run(&mut out, 65536).unwrap();
    assert_eq!(out, b"4.0\n");
    RECENT.take();
    let wrong = || compile("\"bad\"").err().expect("number required");
    let restored = wrong();
    assert!(INSTALLED.take() > 0);
    assert!(RECENT.with_borrow(Vec::is_empty));
    super::super::tests::DISABLED.set(true);
    let checked = wrong();
    assert_eq!(format!("{restored:?}"), format!("{checked:?}"));
}

#[test]
fn a_new_print_job_restores_only_the_library() {
    install(
        "use std::mark::format::*\nuse std::mark::typeset::*\nuse std::mark::ams::article::*\nsay 1\n...\nTest.",
        true,
    );
    let mut session = ManuscriptSession::new(std::path::Path::new("main.yu"), "paper", "site");
    let (image, _) = session
        .compile(super::super::tests::paper(87), |_| {})
        .unwrap();
    assert!(INSTALLED.take() > 0);
    let mut out = Vec::new();
    image
        .run_with_args(&mut out, 65536, Host::Native, &["--html".into()])
        .unwrap();
    assert!(out.starts_with(b"87\n"));
}

#[test]
fn a_different_environment_or_an_incomplete_record_uses_normal_inference() {
    install("use std::stats::*\nsay 1", false);
    let lib = Prelude::standard().unwrap();
    let fresh = |source: &str| {
        lib.compile_script(source.into()).unwrap();
        assert_eq!(INSTALLED.take(), 0);
        RECENT.take();
    };
    fresh("use std::stats::series::*\nsay: rolling_mean 2 [1.0,2.0]");
    fresh(
        "use std::stats::*\nuse std::mark::format::*\nuse std::mark::html::*\nuse std::mark::math::*\nsay: mean [1,3]",
    );
    fresh("use std::stats::*\nstruct A {x:int}\nsay: mean [1,3]");
    generate::TEST.with_borrow_mut(|v| {
        let bytes = v.take().unwrap();
        *v = Some(bytes[..bytes.len() - 1].into());
    });
    fresh("use std::stats::*\nsay: mean [1,3]");
}

#[test]
fn delayed_stats_checks_keep_initializers_and_client_diagnostics() {
    install("use std::stats::*\nsay 1", false);
    let lib = Prelude::standard().unwrap();
    let solve = |arg: &str| {
        lib.compile_script(format!("use std::stats::*\nmy read x = mean [x,seed]\nmy seed = {{say 37; 2+4}}\nsay: read {arg}").into())
    };
    let script = solve("2").unwrap();
    let mut out = Vec::new();
    script.run(&mut out, 65536).unwrap();
    assert_eq!(out, b"37\n4.0\n");
    assert!(INSTALLED.take() > 0);
    assert!(delayed::REPLAYED.take().1 > 0);
    RECENT.take();
    let wrong = || solve("\"bad\"").err().expect("numeric argument required");
    let restored = wrong();
    assert!(delayed::REPLAYED.take().1 > 0);
    super::super::tests::DISABLED.set(true);
    let ordinary = wrong();
    assert_eq!(format!("{restored:?}"), format!("{ordinary:?}"));
}

#[test]
fn a_warm_prefix_restarts_delayed_checks_without_decoding_another_image() {
    install("use std::stats::*\nsay 1", false);
    let lib = Prelude::standard().unwrap();
    let compile =
        |arg: &str| lib.compile_script(format!("use std::stats::*\nsay: mean [2,{arg}]").into());
    let first = compile("4").unwrap();
    assert!(INSTALLED.take() > 0);
    let replay = delayed::REPLAYED.take();
    assert!(replay.1 > 0);

    // A fresh decode could not use the original owners. A client error
    // must neither evict the record nor advance the next client's cursor.
    generate::TEST.replace(Some(Rc::from(&[][..])));
    assert!(compile("\"bad\"").is_err());
    assert!(delayed::REPLAYED.take().1 > 0);
    let next = compile("8").unwrap();
    assert_eq!(delayed::REPLAYED.take(), replay);
    assert_eq!(INSTALLED.take(), 0);
    for (program, expected) in [(first, b"3.0\n"), (next, b"5.0\n")] {
        let mut out = Vec::new();
        program.run(&mut out, 65536).unwrap();
        assert_eq!(&out[..], expected);
    }
}

#[test]
fn new_client_reference_keys_do_not_reuse_old_binder_numbers() {
    install("use std::stats::*\nsay: {my $x = 1; &x = $x+1; $x}", false);
    let lib = Prelude::standard().unwrap();
    let text = "use std::stats::*\nmy bump n = {my $x = n; &x = $x+1; $x}\nsay: mean [bump 3, 6]";
    let script = lib.compile_script(text.into()).unwrap();
    assert!(INSTALLED.take() > 0);
    assert_eq!(delayed::REPLAYED.take(), (0, 0));
    let mut out = Vec::new();
    script.run(&mut out, 65536).unwrap();
    assert_eq!(out, b"5.0\n");
}

// Run with the same YUAMI_STANDARD_HEADERS, features and profile used
// to build the CLI. None of these checks writes to the on-disk cache.
#[test]
#[ignore = "needs the second stage of scripts/release/build-checked.sh"]
fn prechecked_distribution_reads_real_clients_from_an_empty_cache() {
    assert!(!IMAGE.is_empty());
    let lib = Prelude::standard().unwrap();
    let queue = include_str!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../examples/stats/queue_lengths.yu"
    ));
    let stationarity = include_str!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../examples/stats/stationarity.yu"
    ));
    let paper = super::super::tests::paper(47);
    let equation = paper.replace("Revision 47.", "The equation is $x=1$.");
    let report = format!(
        "use std::stats::*\n{}",
        paper.replace("say 47", "say: mean [1.0,3.0]")
    );
    for (name, source) in [
        ("queue", queue),
        ("stationarity", stationarity),
        ("paper", &*paper),
        ("math", &*equation),
        ("report", &*report),
    ] {
        for run in [false, true] {
            RECENT.take();
            let compile = || {
                if run {
                    lib.run_selected(source.into(), None, true, true, |_| Ok(Vec::new()))
                        .unwrap();
                } else {
                    lib.compile_script(source.into()).unwrap();
                }
            };
            compile();
            assert!(INSTALLED.take() > 0, "{name} run={run}");
            let (components, functions) = delayed::REPLAYED.take();
            eprintln!("{name} run={run}: {components} delayed components, {functions} functions");
            assert!(functions > 0, "{name} run={run}");
            if name == "stationarity" {
                compile();
                assert_eq!(INSTALLED.take(), 0, "warm run={run}");
                assert_eq!(
                    delayed::REPLAYED.take(),
                    (components, functions),
                    "warm run={run}"
                );
            }
        }
    }
}
