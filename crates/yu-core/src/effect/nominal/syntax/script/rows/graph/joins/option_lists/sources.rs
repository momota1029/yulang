//! Replay the source set found for a single position. The shape probe
//! supplies the representatives and decides where traversal stops.
//! Lean verifies reachability independently of the Rust traversal order.
use super::*;
use crate::effect::nominal::syntax::Prelude;
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;

#[derive(Eq, Ord, PartialEq, PartialOrd)]
struct Sources {
    edges: Vec<(Id, Id)>,
    roots: Vec<Id>,
    lists: Vec<Id>,
    selected: Vec<Id>,
}

#[derive(Eq, Ord, PartialEq, PartialOrd)]
struct Rows {
    views: Vec<String>,
    scheduled: Vec<Vec<Id>>,
}

thread_local! {
    static ROWS: RefCell<Option<BTreeSet<Rows>>> = const { RefCell::new(None) };
    static SAMPLES: RefCell<Option<BTreeSet<Sources>>> = const { RefCell::new(None) };
}

pub(super) fn record(
    shapes: &shape::JoinProbe<'_>,
    graph: &JoinGraph,
    roots: &[Id],
    selected: &[Id],
) {
    SAMPLES.with_borrow_mut(|samples| {
        let Some(samples) = samples else {
            return;
        };
        let root = |&i: &Id| shapes.representative(i);
        let edges = graph
            .active()
            .filter(|&(i, _)| shapes.unstructured(i))
            .flat_map(|(to, row)| row.incoming.iter().map(move |&from| (to, from)))
            .collect();
        let lists = (0..shapes.len())
            .filter(|&i| root(&i) == i && shapes.list(i).is_some())
            .collect();
        samples.insert(Sources {
            edges,
            roots: roots.iter().map(root).collect(),
            lists,
            selected: selected.iter().map(root).collect(),
        });
    });
}

// Encode the original fields independently of product_fields. Lean
// derives the rows from these views and checks the entire work slice.
pub(super) fn record_rows(
    graph: &Graph,
    shapes: &shape::JoinProbe<'_>,
    ids: &[Id],
    work: &[ProductLinks],
) {
    ROWS.with_borrow_mut(|samples| {
        let Some(samples) = samples else { return };
        let root = |&i: &Id| shapes.representative(i);
        let mut names = BTreeMap::new();
        let mut views = Vec::new();
        for &id in ids {
            if let Some((head, item)) = shapes.variant(id)
                && graph.option_head(head)
            {
                views.push(format!(".payload {}", root(item)));
            } else if let Some(fields) = shapes.product(id) {
                let mut values = Vec::new();
                let mut tuple = false;
                for (key, item) in fields {
                    let k = match key {
                        Field::Index(i) => {
                            tuple = true;
                            *i
                        }
                        Field::Name(name) => {
                            let next = names.len();
                            *names.entry(name).or_insert(next)
                        }
                    };
                    values.push((k, root(item)));
                }
                let kind = if tuple { "tuple" } else { "record" };
                views.push(format!(".{kind} {values:?}"));
            }
        }
        if views.is_empty() && work.is_empty() {
            return;
        }
        let scheduled = work
            .iter()
            .map(|xs| xs.iter().map(root).collect())
            .collect();
        samples.insert(Rows { views, scheduled });
    });
}

impl Rows {
    fn write(&self, proof: &mut String, rows: &[Vec<Id>], expected: bool) {
        writeln!(
            proof,
            "example : Yulang.SequenceSlots.check [{}] {rows:?} = {expected} := by decide +kernel",
            self.views.join(", ")
        )
        .unwrap();
    }
}

impl Sources {
    fn write(&self, proof: &mut String, selected: &[Id], expected: bool) {
        writeln!(
            proof,
            "example : check {:?} {:?} {:?} {selected:?} = {expected} := by decide +kernel",
            self.edges, self.roots, self.lists
        )
        .unwrap();
    }
}

#[test]
fn check_sequence_sources() {
    let lib = Prelude::standard().unwrap();
    SAMPLES.with_borrow_mut(|s| *s = Some(BTreeSet::new()));
    ROWS.with_borrow_mut(|s| *s = Some(BTreeSet::new()));
    for expr in [
        "[v,y]",
        "[v]+[w]",
        "[[[v]][0][0],y]",
        r"[([v].map (\t -> t))[0],y]",
        "my z = case (if b: (1,just v) else: (1,nil)).1: just t -> t, nil -> 0\n    [just z]+[just y]",
        "[(1,v),(2,y)]",
        "[just v,just w]",
        "[(1,v),(2,y),0]",
        "[(1,x),(0,),(2,y)]",
        "[(1,x),(2,y),0]",
        "[{a:v,b:2},{a:y,c:3},0]",
        "[just v,just y,0]",
        "my $xs = [v,0]\n    &xs[0] = y\n    &xs[0] = v\n    $xs",
    ] {
        for t in ["int", "float"] {
            let source = format!(
                "pub f(b:bool)(x:list int)(y:list {t})=
    my v = if b: x else: 0
    my w = case b: true -> y, false -> 0
    {expr}
0"
            );
            let result = lib.inspect_script(source.clone().into());
            if t == "int" {
                let (_, types) = result.unwrap();
                assert!(types[0].1.is_some(), "{source}");
            } else {
                assert_eq!(
                    result.err().expect(&source).cause,
                    Cause::InconsistentTypes,
                    "{source}"
                );
            }
        }
    }
    let samples = SAMPLES.with_borrow_mut(|s| s.take().unwrap());
    let mut proof = String::from("import Yulang.SequenceSlots\nopen Yulang.SequenceSources\n");
    for sample in &samples {
        sample.write(&mut proof, &sample.selected, true);
    }
    let (sample, missing) = samples
        .iter()
        .find_map(|s| {
            let &via = s.selected.iter().find(|i| !s.roots.contains(i))?;
            s.selected.iter().any(|&i| i != via).then_some((s, via))
        })
        .expect("two whole sequences, including an indirect source");
    let fewer: Vec<_> = sample
        .selected
        .iter()
        .copied()
        .filter(|&i| i != missing)
        .collect();
    sample.write(&mut proof, &fewer, false);
    let mut extra = sample.selected.clone();
    extra.push(sample.lists.iter().max().unwrap() + 1);
    sample.write(&mut proof, &extra, false);
    let rows = ROWS.with_borrow_mut(|s| s.take().unwrap());
    for sample in &rows {
        sample.write(&mut proof, &sample.scheduled, true);
    }
    for kind in [".payload", ".tuple", ".record"] {
        let sample = rows
            .iter()
            .find(|s| !s.scheduled.is_empty() && s.views.iter().any(|v| v.starts_with(kind)))
            .expect(kind);
        sample.write(&mut proof, &[], false);
    }
    if let Some(path) = std::env::var_os("YULANG_SEQUENCE_SOURCES") {
        std::fs::write(path, proof).unwrap();
    }
}
