//! Reconstruct the projected paths from the new ports and follow
//! them on the original products, independently of the split plan.
use super::*;
use crate::effect::nominal::syntax::Prelude;
use std::{cell::RefCell, collections::BTreeSet, fmt::Write};

type Report = (Vec<Vec<Id>>, Vec<Id>, Vec<(Id, Id)>);
thread_local! {
    static REPORTS: RefCell<Option<BTreeSet<Report>>> = const { RefCell::new(None) };
}

pub(super) fn sources(g: &Graph, split: &PortMap<Projection>) -> PortMap<Vec<Id>> {
    let mut rows = PortMap::<Vec<Id>>::default();
    for &(s, t) in &g.pending {
        if split.contains_key(&t) {
            rows.entry(t).or_default().push(s);
        }
    }
    rows
}

pub(super) fn observe(g: &Graph, sources: &[Id], target: Id, start: usize) {
    fn project(g: &Graph, id: Id, shape: Id, fields: &mut Vec<Id>) {
        if let Some(keys) = g.products.get(&shape) {
            let row = &g.products[&id];
            assert!(row.keys().eq(keys.keys()));
            for (k, &child) in keys.iter() {
                project(g, row[k], child, fields);
            }
        } else {
            fields.push(id);
        }
    }
    let row = |id| {
        let mut fields = Vec::new();
        project(g, id, target, &mut fields);
        fields
    };
    let fields = row(target);
    let rows: Vec<_> = sources.iter().copied().map(row).collect();
    // The graph emits columns first. Group those actual edges by call.
    let mut edges = Vec::new();
    assert_eq!(g.pending.len() - start, rows.len() * fields.len());
    for (i, values) in rows.iter().enumerate() {
        for (j, (&from, &to)) in values.iter().zip(&fields).enumerate() {
            let edge = g.pending[start + j * rows.len() + i];
            assert_eq!(edge, (from, to));
            edges.push(edge);
        }
    }
    REPORTS.with_borrow_mut(|reports| {
        if let Some(reports) = reports {
            reports.insert((rows, fields, edges));
        }
    });
}

#[test]
fn check_callback_products() {
    let lib = Prelude::standard().unwrap();
    REPORTS.set(Some(BTreeSet::new()));
    for (shape, field, args) in [
        ("(U,int)", "0", "(g (7,4),g (u,1),g (3,5))"),
        ("((U,int),int)", "0.0", "(g ((u,3),4),g ((7,3),4))"),
        ("{x:U,y:int}", "x", "(g {y:4,x:7},g {x:u,y:1})"),
    ] {
        let src = format!(
            r"struct U {{raw:int}}
cast(x:int): U=U {{raw:x+10}}
my u=U {{raw:2}}
my f (p:{shape})=p.{field}.raw
my echo a=\p -> a p
my go()=
    my g=echo f
    {args}
go()"
        );
        lib.compile_script(src.as_str().into())
            .unwrap_or_else(|e| panic!("{src}: {e:?}"));
    }
    let reports = REPORTS.take().unwrap();
    assert!(reports.iter().any(|(rows, _, _)| rows.len() == 3));
    assert!(reports.iter().any(|(_, fields, _)| fields.len() == 3));
    let mut proof =
        String::from("import Yulang.CallbackProducts\nopen Yulang.CallbackProducts.Replay\n");
    for (index, (rows, fields, edges)) in reports.into_iter().enumerate() {
        writeln!(
            proof,
            "example : check {rows:?} {fields:?} {edges:?} = true := by decide +kernel"
        )
        .unwrap();
        if index == 0 {
            let mut other = edges.clone();
            other[0].0 += 1;
            for (keys, links) in [
                (&fields[..], &other[..]),
                (&fields[..], &edges[1..]),
                (&fields[1..], &edges[..]),
            ] {
                writeln!(
                    proof,
                    "example : check {rows:?} {keys:?} {links:?} = false := by decide +kernel"
                )
                .unwrap();
            }
        }
    }
    if let Ok(path) = std::env::var("YULANG_CALLBACK_PRODUCTS") {
        std::fs::write(path, proof).unwrap();
    }
}
