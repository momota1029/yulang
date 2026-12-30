use super::*;

fn install(source: &str, run: bool) {
    let lib = Prelude::standard().unwrap();
    let data = generate::record(lib, source.into(), run).unwrap();
    assert!(LAST.with_borrow(Option::is_none));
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
    LAST.take();
    let wrong = || compile("\"bad\"").err().expect("number required");
    let restored = wrong();
    assert!(INSTALLED.take() > 0);
    assert!(LAST.with_borrow(Option::is_none));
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
        LAST.take();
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
            LAST.take();
            if run {
                lib.run_selected(source.into(), None, true, true, |_| Ok(Vec::new()))
                    .unwrap();
            } else {
                lib.compile_script(source.into()).unwrap();
            }
            assert!(INSTALLED.take() > 0, "{name} run={run}");
        }
    }
}
