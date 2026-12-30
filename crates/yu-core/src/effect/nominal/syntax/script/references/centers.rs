//! Replay the published storage type and the required callback type at
//! successful crossings of a reference to a homogeneous sequence.
use super::Center;
use crate::effect::nominal::syntax::Prelude;
use std::{cell::RefCell, collections::BTreeSet, fmt::Write};

type Head = (&'static str, &'static str);
thread_local! {
    static REPORTS: RefCell<Option<BTreeSet<(Head, Head)>>> = const { RefCell::new(None) };
}

pub(super) fn observe(actual: &Center, required: &Center) {
    fn head(c: &Center) -> Option<Head> {
        let Center::Sequence(kind, item) = c else {
            return None;
        };
        let Center::Scalar(base) = &**item else {
            return None;
        };
        Some((kind.name(), base.name()))
    }
    REPORTS.with_borrow_mut(|reports| {
        if let Some(rows) = reports
            && let (Some(s), Some(t)) = (head(actual), head(required))
        {
            rows.insert((s, t));
        }
    });
}

#[test]
fn check_reference_centers() {
    let lib = Prelude::standard().unwrap();
    let mut expected = BTreeSet::new();
    REPORTS.set(Some(BTreeSet::new()));
    for kind in ["list", "array"] {
        for (base, x) in [
            ("int", "1"),
            ("str", r#""a""#),
            ("float", "1.0"),
            ("rat", "1/3"),
            ("bool", "true"),
        ] {
            let source = format!(
                "my read (r:ref _ ({kind} {base}))=r.get()\nmy $xs:{kind} {base}=[{x}]\nread &xs"
            );
            lib.compile_script(source.clone().into())
                .unwrap_or_else(|e| panic!("{source}: {e:?}"));
            expected.insert(((kind, base), (kind, base)));
        }
    }
    let rows = REPORTS.take().unwrap();
    assert_eq!(rows, expected);
    let mut proof =
        String::from("import Yulang.ReferenceCenters\nopen Yulang.ReferenceCenters.Replay\n");
    for ((s, a), (t, b)) in rows {
        writeln!(
            proof,
            "example : check .{s} .{t} .{a} .{b} = true := by decide +kernel"
        )
        .unwrap();
        if s == "array" && a == "int" {
            for (i, j, k, l) in [(s, "list", a, b), ("list", t, a, b), (s, t, a, "float")] {
                writeln!(
                    proof,
                    "example : check .{i} .{j} .{k} .{l} = false := by decide +kernel"
                )
                .unwrap();
            }
        }
    }
    if let Ok(path) = std::env::var("YULANG_REFERENCE_CENTERS") {
        std::fs::write(path, proof).unwrap();
    }
}
