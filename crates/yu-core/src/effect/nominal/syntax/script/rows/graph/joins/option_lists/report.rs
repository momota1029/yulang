//! Replay the actual sequence witnesses and restored equations in Lean.
//! Only test builds retain the discovery order. Export numeric port
//! representatives. All Lean commands use a fixed template.
use super::*;
use crate::effect::nominal::syntax::Prelude;
use std::cell::RefCell;
use std::collections::BTreeSet;
use std::fmt::Write;

type Link = (Id, Id);

#[derive(Eq, Ord, PartialEq, PartialOrd)]
pub(super) struct Report {
    heads: Vec<Link>,
    arms: Vec<Link>,
    reads: Vec<Link>,
    facts: Vec<Link>,
    kept: Vec<Link>,
}

thread_local! {
    static REPORTS: RefCell<Option<BTreeSet<Report>>> = const { RefCell::new(None) };
}

pub(super) fn start<V: std::borrow::Borrow<(Head, Id)>>(
    g: &Graph,
    shapes: &shape::Classes<V>,
    joins: &[bool],
    heads: &[Link],
) -> Option<Report> {
    REPORTS.with_borrow(Option::is_some).then(|| {
        let root = |i| shapes.representative(i);
        let arms = g
            .pending
            .iter()
            .filter(|&&(_, t)| joins[t])
            .map(|&(s, t)| (root(s), root(t)))
            .collect();
        let reads = g
            .elements
            .iter()
            .filter(|(_, key, t)| {
                key.as_ref().is_none_or(|k| k.declaration.is_none()) && shapes.unstructured(*t)
            })
            .map(|&(s, _, t)| (root(s), root(t)))
            .collect();
        Report {
            heads: heads.to_vec(),
            arms,
            reads,
            facts: Vec::new(),
            kept: Vec::new(),
        }
    })
}

impl Report {
    pub(super) fn visit(&mut self, id: Id, child: Id) {
        self.facts.push((id, child));
    }

    pub(super) fn finish(mut self, kept: &[Link], root: impl Fn(Id) -> Id) {
        self.kept
            .extend(kept.iter().map(|&(s, t)| (root(s), root(t))));
        self.facts.reverse();
        REPORTS.with_borrow_mut(|rs| rs.as_mut().unwrap().insert(self));
    }

    fn write(&self, out: &mut String, index: usize) {
        writeln!(
            out,
            "def g{index} : Graph := ⟨{:?}, {:?}, {:?}⟩
def fs{index} : List Link := {:?}
def links{index} : List Link := {:?}
example : check g{index} fs{index} links{index} = true := by decide +kernel",
            self.heads, self.arms, self.reads, self.facts, self.kept
        )
        .unwrap();
    }
}

#[test]
fn check_sequence_views() {
    let lib = Prelude::standard().unwrap();
    REPORTS.with_borrow_mut(|rs| *rs = Some(BTreeSet::new()));
    for via in [
        "v",
        "[v,x][0]",
        "[[v]][0][0]",
        r"([v,x].map (\a -> a))[0]",
        r"[v,x].fold x (\a t -> t)",
    ] {
        let source = format!(
            "pub f(b:bool)(x:list (int,int))(y:list (int,int,int))=
    my v=case (if b: just x else: nil): just a -> a, nil -> x
    my z={via}
    "
        );
        let invalid = format!("{source}[just z,just y]\n0");
        let error = lib
            .compile_script(invalid.clone().into())
            .err()
            .expect(&invalid);
        assert_eq!(error.cause, Cause::InconsistentTypes, "{invalid}");
        let valid = format!("{source}[z[0],y[0]]\n0");
        let (_, types) = lib.inspect_script(valid.clone().into()).unwrap();
        let expected = "bool -> list (int, int) -> list (int, int, int) -> array ((int, int) | (int, int, int))";
        assert_eq!(types, [("f".into(), Some(expected.into()))], "{valid}");
    }
    let reports = REPORTS.with_borrow_mut(|rs| rs.take().unwrap());
    let mut proof = String::from("import Yulang.SequenceProbe\nopen Yulang.SequenceProbe\n");
    for (i, r) in reports.iter().enumerate() {
        r.write(&mut proof, i);
    }
    // Remove real evidence, omit a required link, or introduce a
    // link with no witness. Check each altered report independently.
    let (i, r) = reports
        .iter()
        .enumerate()
        .find(|(_, r)| r.reads.len() >= 2 && !r.kept.is_empty())
        .expect("at least one report of nested reads");
    let mut fewer = r.kept.clone();
    let last = fewer.pop().unwrap();
    fewer.retain(|e| *e != last);
    let unused = r.facts.iter().flat_map(|&(s, t)| [s, t]).max().unwrap() + 1;
    writeln!(
        proof,
        "example : check g{i} [] links{i} = false := by decide +kernel
example : check g{i} fs{i} {fewer:?} = false := by decide +kernel
example : check g{i} fs{i} (({unused},{unused}) :: links{i}) = false := by decide +kernel"
    )
    .unwrap();
    if let Some(path) = std::env::var_os("YULANG_SEQUENCE_REPORT") {
        std::fs::write(path, proof).unwrap();
    }
}
