//! Record the equality pattern of the concrete columns. A layout with
//! no representation stays absent. Assign ids only to known layouts,
//! including the result actually chosen by the mapper.
use super::*;
use crate::effect::nominal::syntax::Prelude;
use std::{cell::RefCell, collections::BTreeSet, fmt::Write};

thread_local! {
    static REPORTS: RefCell<Option<BTreeSet<Report>>> = const { RefCell::new(None) };
}

#[derive(PartialEq, Eq, PartialOrd, Ord)]
struct Report {
    vars: Vec<Id>,
    rigid: bool,
    base: Option<usize>,
    env: Vec<(Id, Option<usize>)>,
    chosen: Option<usize>,
}

pub(super) fn record(
    vars: &[Id],
    b: Bound,
    value: &impl Fn(Id) -> Option<ItemCenter<RowShape>>,
    chosen: Option<&Agreement>,
) {
    REPORTS.with_borrow_mut(|reports| {
        let Some(reports) = reports else { return };
        let mut slots = Vec::new();
        let mut label = |row: ItemCenter<RowShape>| {
            if let Some(i) = slots.iter().position(|x| x == &row) {
                return i;
            }
            slots.push(row);
            slots.len() - 1
        };
        let rigid = b != Bound::NEVER;
        let base = rigid
            .then(|| b.shape())
            .flatten()
            .map(|row| label(ItemCenter::Fixed(row)));
        let env = vars
            .iter()
            .map(|&id| (id, value(id).map(&mut label)))
            .collect();
        reports.insert(Report {
            vars: vars.to_vec(),
            rigid,
            base,
            env,
            // Partial agreement has a separate path witness.
            chosen: match chosen {
                Some(Agreement::Whole(row)) => Some(label(row.clone())),
                _ => None,
            },
        });
    });
}

fn opt(n: Option<usize>) -> String {
    n.map_or_else(|| "none".into(), |k| format!("(some {k})"))
}

#[test]
fn check_column_applications() {
    let lib = Prelude::standard().unwrap();
    REPORTS.with_borrow_mut(|r| *r = Some(BTreeSet::new()));
    for (a, b, x, y) in [
        ("n", "m", "41", "13"),
        ("n", "m", "(41,42)", "(13,14)"),
        ("n", "m", "41", "(13,14)"),
        ("n", "i", "41", "0"),
        ("n", "1", "41", "0"),
        ("n", "1", "(41,42)", "0"),
        ("n.0", "n.1", "(41,42)", "0"),
        ("n[0]", "m[1]", "[41,42]", "[13,14]"),
    ] {
        let src = format!(
            r"pub f(b:bool) n m xs=
    xs.map (\i -> if b: ({{a:(i,2),b:{a}}}) else: ({{a:(i,4,5),b:{b}}}))
my z=f false {x} {y} [1,2]
z.map (\r -> r.b)"
        );
        lib.compile_script(src.into()).unwrap();
    }
    // Before a call supplies its closure there may be no layout
    // for one of the variables. Never discard that contributor.
    let partial = |id| (id == 0).then_some(ItemCenter::Fixed(RowShape::Leaf));
    for vars in [[0, 1], [1, 0]] {
        let result = specialize(&vars, Bound::NEVER, &partial);
        assert!(result.is_none());
        record(&vars, Bound::NEVER, &partial, result.as_ref());
    }
    let reports = REPORTS.with_borrow_mut(|r| r.take().unwrap());
    let multi = |r: &Report| r.vars.len() > 1 && r.env.iter().all(|(_, v)| v.is_some());
    let same = reports
        .iter()
        .find(|r| multi(r) && r.chosen.is_some())
        .expect("equal layouts");
    let different = reports
        .iter()
        .find(|r| multi(r) && r.chosen.is_none())
        .expect("distinct layouts");
    let pinned = reports
        .iter()
        .find(|r| r.rigid && r.chosen.is_some() && !r.vars.is_empty())
        .expect("constant and variable");
    let Ok(path) = std::env::var("YULANG_COLUMN_APPLICATIONS") else {
        return;
    };
    let mut text = String::from(
        "import Yulang.ColumnApplications\nopen Yulang.ColumnApplications\n\
def check (ids : List Nat) (rigid : Bool) (base : Option Nat)\n\
    (env : List (Nat × Option Nat)) (out : Option Nat) : Bool :=\n\
  specialize ids rigid base (fun i => (env.lookup i).join) == out\n",
    );
    let mut report = |r: &Report, chosen, success| {
        let env = r
            .env
            .iter()
            .map(|(i, v)| format!("({i}, {})", opt(*v)))
            .collect::<Vec<_>>()
            .join(",");
        writeln!(
            text,
            "example : check {:?} {} {} [{env}] {} = {success} := by decide +kernel",
            r.vars,
            r.rigid,
            opt(r.base),
            opt(chosen)
        )
        .unwrap();
    };
    for r in &reports {
        report(r, r.chosen, true);
    }
    report(same, None, false);
    report(different, different.env[0].1, false);
    report(pinned, None, false);
    let incomplete = reports
        .iter()
        .find(|r| r.env.iter().any(|(_, v)| v.is_none()))
        .unwrap();
    report(incomplete, Some(0), false);
    std::fs::write(path, text).unwrap();
}
