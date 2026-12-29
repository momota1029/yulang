//! Compare the selected origins with all receiver pairs in Lean.
use super::*;
use crate::effect::nominal::syntax::Prelude;
use std::{cell::RefCell, collections::BTreeSet, fmt::Write};

thread_local! {
    static REPORTS: RefCell<Option<BTreeSet<Report>>> = const { RefCell::new(None) };
}

#[derive(PartialEq, Eq, PartialOrd, Ord)]
pub(super) struct Report {
    views: Vec<(Id, Id)>,
    origins: Vec<Id>,
    selected: Vec<Id>,
}

pub(super) fn begin(
    views: impl Iterator<Item = (Id, Id)>,
    origin: impl Fn(Id) -> bool,
) -> Option<Report> {
    REPORTS.with_borrow(Option::is_some).then(|| {
        let mut views: Vec<_> = views.collect();
        views.sort_unstable();
        let origins = views
            .iter()
            .filter_map(|&(_, i)| origin(i).then_some(i))
            .collect();
        Report {
            views,
            origins,
            selected: Vec::new(),
        }
    })
}

impl Report {
    pub(super) fn finish(mut self, selected: &[Id]) {
        self.selected.extend_from_slice(selected);
        self.selected.sort_unstable();
        REPORTS.with_borrow_mut(|rs| rs.as_mut().unwrap().insert(self));
    }
}

#[test]
fn check_sequence_centers() {
    let lib = Prelude::standard().unwrap();
    REPORTS.with_borrow_mut(|rs| *rs = Some(BTreeSet::new()));
    for item in ["T", "(int,T)", "(opt T)", "{a:T}"] {
        for body in [
            "if b: x else: y",
            "my pick a=if b: x else: a\n    pick y",
            "my pick ()=if b: x else: y\n    pick ()",
        ] {
            let left = item.replace('T', "(int,int)");
            let right = item.replace('T', "(int,int,int)");
            let src = format!("pub f(b:bool)(x:list {left})(y:list {right})=\n    {body}\n0");
            let err = lib.compile_script(src.clone().into()).err().expect(&src);
            assert_eq!(err.cause, Cause::InconsistentTypes, "{src}");
        }
    }
    let rs = REPORTS.with_borrow_mut(|rs| rs.take().unwrap());
    let positive = rs.iter().position(|r| !r.selected.is_empty()).unwrap();
    let Ok(path) = std::env::var("YULANG_CENTER_REPORT") else {
        return;
    };
    let mut proof = String::from("import Yulang.SequenceCenters\nopen Yulang.SequenceCenters\n");
    for (i, r) in rs.iter().enumerate() {
        writeln!(
            proof,
            "def v{i} : List View := {:?}
def o{i} : List Nat := {:?}
def s{i} : List Nat := {:?}
example : check v{i} o{i} s{i} = true := by decide +kernel",
            r.views, r.origins, r.selected
        )
        .unwrap();
    }
    let i = positive;
    writeln!(
        proof,
        "example : check v{i} o{i} [] = false := by decide +kernel
example : check v{i} [] s{i} = false := by decide +kernel
example : check [] o{i} s{i} = false := by decide +kernel"
    )
    .unwrap();
    std::fs::write(path, proof).unwrap();
}
