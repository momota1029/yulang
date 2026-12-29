//! Re-read supplied product heads before committing a join. Include
//! demands in the solve but not in the exported evidence.
use super::*;
use crate::effect::nominal::syntax::Prelude;
use std::{cell::RefCell, collections::BTreeSet, fmt::Write};

type Row = (Id, bool, Vec<(usize, Id)>);

#[derive(PartialEq, Eq, PartialOrd, Ord)]
struct Report {
    rows: Vec<Row>,
    x: Id,
    y: Id,
    result: &'static str,
}

thread_local! {
    static REPORTS: RefCell<Option<BTreeSet<Report>>> = const { RefCell::new(None) };
}

pub(super) fn capture(
    shapes: &shape::JoinProbe<'_>,
    supplied: &[bool],
    x: Id,
    y: Id,
    result: Relation,
) {
    REPORTS.with_borrow_mut(|r| {
        let Some(out) = r else { return };
        let mut keys = rustc_hash::FxHashMap::default();
        let mut rows = Vec::new();
        for (id, _) in supplied.iter().enumerate().filter(|(_, known)| **known) {
            let product = shapes.product(id).unwrap();
            let fields = product
                .iter()
                .map(|(key, &child)| {
                    let next = keys.len();
                    (
                        *keys.entry(key).or_insert(next),
                        shapes.representative(child),
                    )
                })
                .collect();
            rows.push((id, product::tuple(product), fields));
        }
        let result = match result {
            Relation::Same => "equal",
            Relation::Compatible => "compatible",
            Relation::Disagree => "disagree",
        };
        out.insert(Report { rows, x, y, result });
    });
}

#[test]
fn check_product_witnesses() {
    let lib = Prelude::standard().unwrap();
    REPORTS.with_borrow_mut(|r| *r = Some(BTreeSet::new()));
    for (left, right) in [
        ("(i,2)", "(i,4,5)"),
        ("(i,2)", "(i,4)"),
        ("(1,i)", "({n:1,},i)"),
        ("({n:i,})", "({n:i,t:2})"),
        ("({n:(i,2),})", "({n:(i,4,5),})"),
        ("({n:(i,2),})", "(i,4,5)"),
    ] {
        let src = format!(
            r"pub f(b:bool) xs=
    xs.map (\i -> if b: ({{a:{left},b:i.k}}) else: ({{a:{right},b:i.k}}))
0"
        );
        lib.inspect_script(src.into()).unwrap();
    }
    let reports = REPORTS.with_borrow_mut(|r| r.take().unwrap());
    let find = |name: &str| {
        reports
            .iter()
            .position(|r| r.result == name)
            .expect("missing a comparison kind")
    };
    let diff = find("disagree");
    let same = find("equal");
    let width = find("compatible");
    let Ok(path) = std::env::var("YULANG_PRODUCT_WITNESSES") else {
        return;
    };
    let mut text = String::from("import Yulang.ProductWitness\nopen Yulang.ProductWitness\n");
    for (k, r) in reports.iter().enumerate() {
        let rows = r
            .rows
            .iter()
            .map(|(id, t, fields)| format!("({id},{t},{fields:?})"))
            .collect::<Vec<_>>()
            .join(",");
        writeln!(
            text,
            "def rows{k} : Rows := [{rows}]
def x{k} := {}
def y{k} := {}
example : check rows{k} {FIELD_DEPTH} x{k} y{k} .{} = true := by decide +kernel",
            r.x, r.y, r.result
        )
        .unwrap();
    }
    writeln!(
        text,
        "example : check [] {FIELD_DEPTH} x{diff} y{diff} .disagree = false := by decide +kernel
example : check rows{diff} 0 x{diff} y{diff} .disagree = false := by decide +kernel
example : check rows{diff} {FIELD_DEPTH} x{diff} x{diff} .disagree = false := by decide +kernel
example : check rows{same} {FIELD_DEPTH} x{same} y{same} .compatible = false := by decide +kernel
example : check rows{width} {FIELD_DEPTH} x{width} y{width} .equal = false := by decide +kernel"
    )
    .unwrap();
    std::fs::write(path, text).unwrap();
}
