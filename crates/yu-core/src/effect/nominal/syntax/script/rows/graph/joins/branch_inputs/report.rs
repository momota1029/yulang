//! Check the representative graph, the two closures and the actual
//! decision for product edges outside the nominal and mixed-head rules.
use super::*;
use crate::effect::nominal::syntax::Prelude;
use std::{cell::RefCell, collections::BTreeSet, fmt::Write};

type Edge = (Id, Id);
thread_local! {
    static REPORTS: RefCell<Option<BTreeSet<Report>>> = const { RefCell::new(None) };
}

#[derive(Default, PartialEq, Eq, PartialOrd, Ord)]
pub(in super::super) struct Report {
    edges: Vec<Edge>,
    inputs: Vec<Id>,
    needs: Vec<Id>,
    blocked: Vec<Id>,
    marked: Vec<Id>,
    products: Vec<Edge>,
    deferred: Vec<Edge>,
    candidates: Vec<(Edge, Edge)>,
}

pub(super) fn begin(
    edges: &JoinGraph,
    demanded: &[bool],
    projections: impl Iterator<Item = Id> + Clone,
) -> Option<Report> {
    REPORTS.with_borrow(Option::is_some).then(|| Report {
        edges: edges
            .active()
            .flat_map(|(i, row)| row.outgoing.iter().map(move |&j| (i, j)))
            .collect(),
        needs: edges
            .active()
            .filter_map(|(i, _)| {
                (demanded[i] || projections.clone().any(|id| id == i)).then_some(i)
            })
            .collect(),
        ..Report::default()
    })
}

impl Report {
    pub(super) fn blocked(&mut self, edges: &JoinGraph, blocked: impl Fn(Id) -> bool) {
        self.blocked = edges
            .active()
            .filter_map(|(i, _)| blocked(i).then_some(i))
            .collect();
    }

    pub(super) fn input(&mut self, port: Id) {
        self.inputs.push(port);
    }

    pub(in super::super) fn candidate(&mut self, edge: Edge, roots: Edge) {
        self.candidates.push((edge, roots));
    }

    pub(in super::super) fn finish(mut self, g: &Graph, edges: &JoinGraph, marked: &[bool]) {
        if self.candidates.is_empty() {
            return;
        }
        for (i, _) in edges.active() {
            if marked[edges.slots[i]] {
                self.marked.push(i);
            }
        }
        for ((s, t), roots) in self.candidates.drain(..) {
            self.products.push(roots);
            if !g.pending.contains(&(s, t)) {
                assert!(
                    g.product_bounds
                        .get(&t)
                        .is_some_and(|bounds| bounds.contains(&s))
                );
                self.deferred.push(roots);
            }
        }
        REPORTS.with_borrow_mut(|rs| rs.as_mut().unwrap().insert(self));
    }

    fn write(&self, proof: &mut String, i: usize) {
        writeln!(
            proof,
            "def r{i} : Report := ⟨{:?}, {:?}, {:?}, {:?}, {:?}, {:?}, {:?}⟩
example : check r{i} = true := by decide +kernel",
            self.edges,
            self.inputs,
            self.needs,
            self.blocked,
            self.marked,
            self.products,
            self.deferred,
        )
        .unwrap();
    }
}

#[test]
fn check_branch_inputs() {
    let lib = Prelude::standard().unwrap();
    REPORTS.with_borrow_mut(|rs| *rs = Some(BTreeSet::new()));
    for src in [
        "pub f b a=if b: (1,2) else: a",
        "pub f b a=if b: a else: ({x:1,})",
        "pub f b a=case b: true -> a, false -> (1,2)",
        "pub f b a=(if b: (1,2) else: a).0",
        "pub f b a=if b: a else: (just 1,2)",
        "pub f b a c=if c: (3,4) else: (if b: a else: (1,2))",
        "pub f ys v w=\n    my step a i=if i==1: (just v,2) else: a\n    ys.fold (just w,2) step",
    ] {
        let (_, types) = lib.inspect_script(format!("{src}\n0").into()).unwrap();
        assert!(
            types.iter().any(|(name, ty)| name == "f" && ty.is_some()),
            "{src}"
        );
    }
    let rs = REPORTS.with_borrow_mut(|rs| rs.take().unwrap());
    let cut = rs.iter().position(|r| !r.deferred.is_empty()).unwrap();
    let keep = rs
        .iter()
        .position(|r| {
            r.deferred.is_empty() && r.products.iter().any(|(_, t)| r.blocked.contains(t))
        })
        .unwrap();
    let Ok(path) = std::env::var("YULANG_BRANCH_REPORT") else {
        return;
    };
    let mut proof = String::from("import Yulang.BranchInputs\nopen Yulang.BranchInputs\n");
    for (i, r) in rs.iter().enumerate() {
        r.write(&mut proof, i);
    }
    writeln!(
        proof,
        "example : check {{r{cut} with marked := []}} = false := by decide +kernel
example : check {{r{cut} with edges := []}} = false := by decide +kernel
example : check {{r{cut} with deferred := []}} = false := by decide +kernel
example : check {{r{keep} with blocked := []}} = false := by decide +kernel
example : check {{r{keep} with deferred := r{keep}.products}} = false := by decide +kernel"
    )
    .unwrap();
    std::fs::write(path, proof).unwrap();
}
