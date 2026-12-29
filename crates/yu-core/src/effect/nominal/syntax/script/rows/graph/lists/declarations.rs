//! Replay the declaration flags on aligned enum ports. Obtain candidate
//! links from the original view classes and products, before the merge.
//! Only the final marks are read from the merged graph.
use super::*;
use crate::effect::nominal::syntax::Prelude;
use std::{cell::RefCell, collections::BTreeSet, fmt::Write};

thread_local! {
    static REPORTS: RefCell<Option<BTreeSet<Report>>> = const { RefCell::new(None) };
}

#[derive(Default, PartialEq, Eq, PartialOrd, Ord)]
pub(super) struct Report {
    edges: BTreeSet<(Id, Id)>,
    roots: BTreeSet<Id>,
    marked: BTreeSet<Id>,
}

pub(super) fn before(g: &Graph, centers: &Centers) -> Option<Report> {
    if !REPORTS.with_borrow(Option::is_some) {
        return None;
    }
    let mut work = Vec::new();
    for &item in g.lists.values() {
        let mut root = item;
        while let Some(&p) = centers.parent.get(&root) {
            root = p;
        }
        if root != item {
            work.push((item, root));
            if !g.shared.is_empty() {
                work.push((root, item));
            }
        }
    }
    let mut report = Report::default();
    let mut seen = BTreeSet::new();
    while let Some((a, b)) = work.pop() {
        if a == b || !seen.insert((a, b)) {
            continue;
        }
        if let (Some((left, x)), Some((right, y))) = (g.variants.get(&a), g.variants.get(&b))
            && left.owner == right.owner
        {
            report.edges.insert((a, b));
            for i in [a, b] {
                if g.declared_variants.contains(&i) {
                    report.roots.insert(i);
                }
            }
            work.push((*x, *y));
        }
        if let Some(required) = g.declared_record_presence.get(&a) {
            for key in required.written.keys() {
                let Some(x) = g.declared_field_port(a, key) else {
                    continue;
                };
                if let Some(y) = g.declared_field_port(b, key) {
                    work.push((x, y));
                }
                if let Some(&y) = g.products.get(&b).and_then(|row| row.get(key)) {
                    work.push((x, y));
                }
            }
        }
    }
    (!report.roots.is_empty()).then_some(report)
}

impl Report {
    pub(super) fn finish(mut self, g: &Graph) {
        for &(a, b) in &self.edges {
            for i in [a, b] {
                if g.declared_variants.contains(&i) {
                    self.marked.insert(i);
                }
            }
        }
        REPORTS.with_borrow_mut(|rs| rs.as_mut().unwrap().insert(self));
    }
}

#[test]
fn check_stored_declarations() {
    let lib = Prelude::standard().unwrap();
    REPORTS.set(Some(BTreeSet::new()));
    for (item, head) in [
        ("nil", "opt B"),
        ("(nil,i)", "(opt B,int)"),
        ("{a:just nil,b:i}", "{a:opt (opt B),b:int}"),
        ("(nil,i)", "(opt (Box B),int)"),
    ] {
        let src = format!(
            r"enum B=red int|blue
enum Box 'a=some 'a|none
my data=[1,2].map (\i -> {item})
my v:list ({head})=data
my w:list ({head})=data
(v,w)"
        );
        lib.inspect_script(src.into()).unwrap();
    }
    let reports = REPORTS.take().unwrap();
    let mut proof =
        String::from("import Yulang.StoredDeclarations\nopen Yulang.StoredDeclarations\n");
    let mut changed = false;
    for report in reports {
        let edges: Vec<_> = report.edges.into_iter().collect();
        let roots: Vec<_> = report.roots.into_iter().collect();
        let marked: Vec<_> = report.marked.into_iter().collect();
        let check = format!("example : check {edges:?} {roots:?}");
        writeln!(proof, "{check} {marked:?} = true := by decide +kernel").unwrap();
        if !changed && roots != marked {
            writeln!(proof, "{check} {roots:?} = false := by decide +kernel").unwrap();
            writeln!(
                proof,
                "example : check [] {roots:?} {marked:?} = false := by decide +kernel"
            )
            .unwrap();
            changed = true;
        }
    }
    assert!(changed, "no declaration reached another port");
    if let Ok(path) = std::env::var("YULANG_STORED_DECLARATIONS") {
        std::fs::write(path, proof).unwrap();
    }
}
