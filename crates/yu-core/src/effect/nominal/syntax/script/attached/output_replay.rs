//! Emit concrete decisions for Yulang.OutputReplay, including the reads
//! made before an invalid dictionary is rejected.
use super::{
    evidence::{Inputs, Row},
    rows::Operation,
};
use crate::recursive::branch::handlers::observations::Report;
use std::{cell::RefCell, collections::BTreeMap};

thread_local! {
    static REPORT: RefCell<Option<Report>> = const { RefCell::new(None) };
}

pub(in super::super) fn observe(record: impl FnOnce(&mut Report)) {
    REPORT.with_borrow_mut(|report| {
        if let Some(log) = report {
            record(log);
        }
    });
}

// The checker validates order. Do not sort or deduplicate here.
fn keys(xs: &[Operation]) -> Vec<u128> {
    xs.iter()
        .map(|x| (u128::from(x.parent) << 64) | u128::from(x.op))
        .collect()
}

pub(super) fn equal<T: Copy>(x: &Row, y: &Row, env: &impl Inputs<T>, result: bool) {
    observe(|log| {
        let mut limits = BTreeMap::new();
        let mut term = |r: &Row| match r {
            Row::Fixed(xs) => format!("(.fixed {:?})", keys(xs)),
            Row::Child(i, k) => {
                if let Some(xs) = env.row_cap(*i, *k) {
                    limits.insert((*i, *k), keys(xs));
                }
                format!("(.child ({i},{k}))")
            }
        };
        let (a, b) = (term(x), term(y));
        let caps = limits.iter().collect::<Vec<_>>();
        log.cover(
            "distinct slots under equal nonempty caps",
            !result && matches!(caps.as_slice(), [(_, l), (_, r)] if l == r && !l.is_empty()),
        );
        log.cover("equal rows", result);
        let check = format!("Rows.equal {caps:?} {a} {b}");
        log.insert(format!("{check} {result} = true"));
        if !result {
            log.insert(format!("{check} true = false"));
        }
    });
}

pub(super) fn included(sent: &[Operation], upper: &[Operation], result: bool) {
    observe(|log| {
        let check = format!("Rows.included {:?} {:?}", keys(sent), keys(upper));
        log.cover("included", result && !sent.is_empty());
        log.cover("exceeds bound", !result);
        log.insert(format!("{check} {result} = true"));
        if !result {
            log.insert(format!("{check} true = false"));
        }
    });
}

pub(super) fn intersection(left: &[Operation], right: &[Operation], common: &[Operation]) {
    observe(|log| {
        let check = format!("Rows.intersection {:?} {:?}", keys(left), keys(right));
        log.insert(format!("{check} {:?} = true", keys(common)));
        if !common.is_empty() {
            log.cover("nonempty intersection", true);
            log.insert(format!("{check} [] = false"));
        }
    });
}

#[test]
fn check_output_reads() {
    use crate::effect::nominal::syntax::{Cause, Prelude};
    use std::fmt::Write;

    let prelude = Prelude::standard().unwrap();
    REPORT.set(Some(Report::default()));
    for (source, expected) in cases::programs() {
        grounded::clear();
        match prelude.compile_script(source.as_str().into()) {
            Ok(script) => assert_eq!(
                script.run(&mut Vec::new(), 64).unwrap(),
                [expected.expect(&source)],
                "{source}"
            ),
            Err(e) => {
                assert!(expected.is_none(), "{e:?}\n{source}");
                assert_eq!(e.cause, Cause::InconsistentTypes, "{source}");
            }
        }
    }
    let err = prelude
        .compile_script(cases::unbound_weak().into())
        .err()
        .unwrap();
    assert_eq!(err.cause, Cause::Ambiguous("F".into()));
    let log = REPORT.take().unwrap();
    log.require(&[
        "integer receiver",
        "integer key",
        "boolean receiver",
        "string receiver",
        "varying",
        "paired",
        "resolved",
        "pending",
        "rigid",
        "annotated",
        "distinct slots under equal nonempty caps",
        "equal rows",
        "included",
        "exceeds bound",
        "nonempty intersection",
        "missing position",
        "weak tuple coordinates",
        "declared weak record field",
        "later weak product",
        "supplied weak role",
        "unsupplied weak role",
        "distinct weak terminal slots",
        "projected tuple default",
        "independent tuple default",
        "present optional payload",
        "late row rejected",
        "binding argument",
        "stored callback argument",
        "unrelated sibling positions",
    ]);
    if let Some(path) = std::env::var_os("YULANG_OUTPUT_REPORT") {
        let mut proof = String::from(
            "import Yulang.GroundedDispatch\nimport Yulang.PendingTuple\nimport Yulang.InitializerInputs\nimport Yulang.WeakKeys\nimport Yulang.WeakTail\nimport Yulang.DefaultTuple\nimport Yulang.WeakFields\nopen Yulang.UnifiedInference.OutputReplay\n",
        );
        for line in log.finish() {
            writeln!(proof, "example : {line} := by decide +kernel").unwrap();
        }
        std::fs::write(path, proof).unwrap();
    }
}

mod cases;
pub(in super::super) mod grounded;
