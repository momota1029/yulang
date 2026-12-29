//! Check partial column agreement against the original per-call layouts.
use super::*;
use crate::effect::nominal::syntax::Prelude;
use std::{cell::RefCell, collections::BTreeSet, fmt::Write};

type Slot = ItemCenter<RowShape>;
type Row = Vec<(Vec<usize>, usize)>;
type Report = (Vec<Option<Row>>, Option<Row>);
thread_local! {
    static REPORTS: RefCell<Option<BTreeSet<Report>>> = const { RefCell::new(None) };
}

pub(super) fn record(
    vars: &[Id],
    bound: Bound,
    value: &impl Fn(Id) -> Option<Slot>,
    chosen: Option<&Agreement>,
) {
    REPORTS.with_borrow_mut(|reports| {
        let Some(reports) = reports else { return };
        if vars.len() < 2 || bound != Bound::NEVER {
            return;
        }
        let mut labels = Vec::new();
        let mut read = |slot: Option<Slot>| {
            let mut row = Vec::new();
            visit(slot?, &mut Vec::new(), &mut labels, &mut row);
            Some(row)
        };
        let inputs = vars.iter().map(|&id| read(value(id))).collect();
        let out = read(chosen.map(|x| match x {
            Agreement::Whole(v) | Agreement::Columns(v) => v.clone(),
        }));
        reports.insert((inputs, out));
    })
}

#[derive(PartialEq)]
enum Label {
    Product(Vec<(Field, bool)>),
    Closed(Slot),
}

fn visit(slot: Slot, path: &mut Vec<usize>, labels: &mut Vec<Label>, row: &mut Row) {
    // Read fixed fields and open fields independently of product_columns.
    let parts: Vec<(Field, bool, Slot)> = match slot {
        Slot::Fixed(RowShape::Tuple(xs)) => xs
            .iter()
            .enumerate()
            .map(|(i, x)| (Field::Index(i), false, Slot::Fixed(x.clone())))
            .collect(),
        Slot::Fixed(RowShape::Record(None, xs)) => xs
            .iter()
            .map(|(name, v)| {
                let field = Field::Name(name.clone());
                match v {
                    RowShape::OptionalField(inner) => {
                        (field, true, Slot::Fixed(inner.as_ref().clone()))
                    }
                    _ => (field, false, Slot::Fixed(v.clone())),
                }
            })
            .collect(),
        Slot::Product(xs, optional) => xs
            .into_iter()
            .map(|(k, v)| {
                let opt = optional.contains(&k);
                (k, opt, v)
            })
            .collect(),
        Slot::Any | Slot::Union(_) => return,
        other => {
            push(Label::Closed(other), path, labels, row);
            return;
        }
    };
    push(
        Label::Product(parts.iter().map(|(k, opt, _)| (k.clone(), *opt)).collect()),
        path,
        labels,
        row,
    );
    for (i, (_, _, child)) in parts.into_iter().enumerate() {
        path.push(i);
        visit(child, path, labels, row);
        path.pop();
    }
}

fn push(label: Label, path: &[usize], labels: &mut Vec<Label>, row: &mut Row) {
    let id = labels.iter().position(|x| x == &label).unwrap_or_else(|| {
        labels.push(label);
        labels.len() - 1
    });
    row.push((path.to_vec(), id));
}

#[test]
fn check_column_paths() {
    let lib = Prelude::standard().unwrap();
    REPORTS.with_borrow_mut(|r| *r = Some(BTreeSet::new()));
    for (n, m) in [
        ("(41,42)", "(13,(14,15))"),
        ("(41,42)", "(13,14,15)"),
        ("(41,42)", "(13,14)"),
        ("({x:41,y:42})", "({x:13,y:(14,15)})"),
        ("({x:(41,42),})", "({x:(13,(14,15)),})"),
    ] {
        let src = format!(
            r"pub f(b:bool) n xs=
    xs.map (\i -> if b: ({{a:(i,2),b:n}}) else: ({{a:(i,4,5),b:i}}))
my z=f false {n} [{m}]
z.map (\r -> r.b)"
        );
        lib.compile_script(src.into()).unwrap();
    }
    // A generic reply with no other choice to force a packet.
    lib.compile_script(
        r"pub f(b:bool) n xs=xs.map (\i -> if b: n else: i)
my z=f true (41,42) [(13,(14,15))]
z.map (\r -> r.0)"
            .into(),
    )
    .unwrap();
    // Exercise a missing input after a disagreement as well as before it.
    let incomplete = |id| match id {
        0 => Some(Slot::Fixed(RowShape::Leaf)),
        1 => Some(Slot::Fixed(RowShape::Unit)),
        _ => None,
    };
    for vars in [[0, 1, 2], [2, 0, 1]] {
        let chosen = specialize(&vars, Bound::NEVER, &incomplete);
        assert!(chosen.is_none());
        record(&vars, Bound::NEVER, &incomplete, chosen.as_ref());
    }
    let reports = REPORTS.with_borrow_mut(|r| r.take().unwrap());
    let partial = reports
        .iter()
        .position(|(inputs, out)| {
            out.as_ref().is_some_and(|r| {
                r.len() > 1
                    && inputs
                        .iter()
                        .all(|v| v.as_ref().is_some_and(|t| t.len() > r.len()))
            })
        })
        .expect("shared prefix");
    let blocked = reports
        .iter()
        .position(|(inputs, out)| {
            out.as_ref().is_some_and(Vec::is_empty)
                && inputs
                    .iter()
                    .all(|v| v.as_ref().is_some_and(|row| !row.is_empty()))
        })
        .expect("different roots");
    let missing = reports
        .iter()
        .position(|(inputs, _)| matches!(inputs.as_slice(), [Some(_), Some(_), None]))
        .expect("incomplete after a disagreement");
    let Ok(path) = std::env::var("YULANG_COLUMN_PATHS") else {
        return;
    };
    let mut text = String::from(
        "import Yulang.ColumnPaths\nopen Yulang.ColumnPaths (Row replay)\nabbrev check := replay\n",
    );
    let opt = |v: &Option<Row>| {
        v.as_ref()
            .map_or_else(|| "none".to_string(), |x| format!("(some {x:?})"))
    };
    for (k, (inputs, out)) in reports.iter().enumerate() {
        let inputs = inputs.iter().map(opt).collect::<Vec<_>>().join(",");
        let out = opt(out);
        writeln!(
            text,
            "def vs{k} : List (Option Row) := [{inputs}]
def r{k} : Option Row := {out}
example : check vs{k} r{k} = true := by decide +kernel"
        )
        .unwrap();
    }
    writeln!(
        text,
        "example : check vs{partial} (some []) = false := by decide +kernel
example : check vs{partial} vs{partial}.head! = false := by decide +kernel
example : check (vs{partial}.take 1) r{partial} = false := by decide +kernel
example : check vs{partial} (r{partial}.map (·.take 1)) = false := by decide +kernel
example : check vs{missing} (some []) = false := by decide +kernel
example : check vs{blocked} none = false := by decide +kernel
example : check vs{blocked} vs{blocked}.head! = false := by decide +kernel"
    )
    .unwrap();
    std::fs::write(path, text).unwrap();
}
