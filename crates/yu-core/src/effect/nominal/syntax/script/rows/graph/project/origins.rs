//! Compare the source of an open mapper column with the reverse
//! value graph, before dropping the graph that resolved the callback.
use super::*;
use crate::effect::nominal::syntax::Prelude;
use std::{cell::RefCell, collections::BTreeSet, fmt::Write};

thread_local! {
    static REPORTS: RefCell<Option<BTreeSet<Report>>> = const { RefCell::new(None) };
}

#[derive(PartialEq, Eq, PartialOrd, Ord)]
struct Report {
    root: Id,
    edges: Vec<(Id, Id)>,
    inputs: Vec<(Id, Id)>,
    fixed: Vec<Id>,
    stops: Vec<Id>,
    vars: Vec<Id>,
    rigid: bool,
    selected: Option<Id>,
}

pub(super) fn capture(
    g: &Graph,
    i: Id,
    values: &HashMap<Id, Vec<Id>>,
    stops: Option<&PortSet>,
    vars: &[Id],
    lower: Bound,
) {
    REPORTS.with_borrow_mut(|rs| {
        let Some(rs) = rs else { return };
        let mut inputs: Vec<_> = values
            .iter()
            .filter(|(p, _)| stops.is_none_or(|xs| !xs.contains(p)))
            .flat_map(|(&p, vars)| vars.iter().map(move |&v| (p, v)))
            .collect();
        let mut stops: Vec<_> = stops.into_iter().flatten().copied().collect();
        stops.sort_unstable();
        inputs.sort_unstable();
        let mut fixed = Vec::new();
        let mut edges = Vec::new();
        for (slot, p) in g.ports.iter().enumerate() {
            edges.extend(g.before[slot].iter().map(|&source| (slot, source)));
            if p.lower != Bound::NEVER {
                fixed.push(slot);
            }
        }
        edges.sort_unstable();
        rs.insert(Report {
            root: g.value_root(i),
            edges,
            inputs,
            fixed,
            stops,
            vars: vars.to_vec(),
            rigid: lower != Bound::NEVER,
            selected: columns::layout_input(vars, lower),
        });
    });
}

fn selection(x: Option<Id>) -> String {
    x.map_or_else(|| "none".into(), |id| format!("(some {id})"))
}

#[test]
fn check_column_origins() {
    let lib = Prelude::standard().unwrap();
    REPORTS.with_borrow_mut(|r| *r = Some(BTreeSet::new()));
    for (left, right) in [
        ("n", "n"),
        ("i", "i"),
        ("n", "i"),
        ("n", "1"),
        ("n.0", "n.0"),
        ("n[0]", "n[0]"),
        ("n[0].0", "n[1].0"),
        ("n.0.k", "n.0.k"),
        ("n.0", "n.1"),
    ] {
        let src = format!(
            r"pub f(b:bool) n xs=
    xs.map (\i -> if b: ({{a:(i,2),b:{left}}}) else: ({{a:(i,4,5),b:{right}}}))
0"
        );
        lib.inspect_script(src.into()).unwrap();
    }
    // Capture p, including a use which also needs n directly.
    // A cut must not remove the independent route to n.k.
    for right in ["p.k", "n.k"] {
        let src = format!(
            r"pub f(b:bool) n m xs=
    my p=if b: n else: m
    my pick i=if b: ({{a:(i,2),b:p.k}}) else: ({{a:(i,4,5),b:{right}}})
    xs.map pick
0"
        );
        lib.inspect_script(src.into()).unwrap();
    }
    let reports = REPORTS.with_borrow_mut(|r| r.take().unwrap());
    let captured = reports
        .iter()
        .position(|r| r.selected.is_some_and(|id| r.stops.contains(&id)))
        .expect("a supplied closure input");
    let direct = reports
        .iter()
        .position(|r| {
            r.vars.len() > 1
                && r.vars.iter().any(|id| r.stops.contains(id))
                && r.vars.iter().any(|id| !r.stops.contains(id))
        })
        .expect("independent route to another input");
    let one = reports
        .iter()
        .position(|r| r.selected.is_some() && !r.inputs.iter().any(|&(p, _)| p == r.root))
        .expect("no propagated mapper input");
    let multiple = reports
        .iter()
        .position(|r| r.vars.len() > 1 && !r.rigid && r.selected.is_none())
        .expect("no mixed inputs");
    let pinned = reports
        .iter()
        .position(|r| !r.vars.is_empty() && r.rigid && r.selected.is_none())
        .expect("no concrete and variable lower bounds");
    let Ok(path) = std::env::var("YULANG_COLUMN_ORIGINS") else {
        return;
    };
    let mut text = String::from(
        "import Yulang.ColumnCaptures\nopen Yulang.ColumnCaptures Yulang.ColumnOrigins\n",
    );
    for (k, r) in reports.iter().enumerate() {
        writeln!(
            text,
            "def g{k} : Query := ⟨{:?}, {}, {:?}, {:?}⟩
def q{k} : Query := cut g{k} {:?}
def v{k} : List Nat := {:?}
example : check q{k} v{k} {} {} = true := by decide +kernel",
            r.edges,
            r.root,
            r.inputs,
            r.fixed,
            r.stops,
            r.vars,
            r.rigid,
            selection(r.selected)
        )
        .unwrap();
    }
    let cap = selection(reports.iter().nth(captured).unwrap().selected);
    writeln!(
        text,
        "example : check g{captured} v{captured} false {cap} = false := by decide +kernel
example : check q{direct} [v{direct}.head!] false v{direct}.head? = false := by decide +kernel"
    )
    .unwrap();
    let id = selection(reports.iter().nth(one).unwrap().selected);
    writeln!(text,"example : check q{one} v{one} false none = false := by decide +kernel
example : check q{one} [] false none = false := by decide +kernel
example : check {{ q{one} with fixed := [q{one}.root] }} v{one} false {id} = false := by decide +kernel
example : check {{ q{one} with edges := [] }} v{one} false {id} = false := by decide +kernel
example : check q{multiple} v{multiple} false v{multiple}.head? = false := by decide +kernel
example : check q{pinned} v{pinned} true v{pinned}.head? = false := by decide +kernel").unwrap();
    std::fs::write(path, text).unwrap();
}
