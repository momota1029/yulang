//! Replay the two graph decisions in DisjointInputs on real calls.
//! Edges point from each demand to the inputs that must respect it.
use super::*;
use std::{cell::RefCell, fmt::Write};

thread_local! {
    static LOG: RefCell<Option<Reports>> = const { RefCell::new(None) };
}

#[derive(Default)]
struct Reports {
    cuts: Vec<(Inputs, Vec<Id>)>,
    supplies: Vec<(String, bool)>,
}

pub(super) struct Inputs {
    edges: Vec<(Id, Id)>,
    scalar: Vec<Id>,
    structured: Vec<Id>,
    candidates: Vec<Id>,
}

impl Inputs {
    pub(super) fn capture(
        g: &Graph,
        before: &[Vec<Id>],
        work: &[(Id, u8)],
        scalar: u8,
        structured: u8,
        eligible: impl Fn(Id) -> bool,
    ) -> Option<Self> {
        LOG.with_borrow(|log| {
            log.as_ref()?;
            let mut edges: Vec<_> = before
                .iter()
                .enumerate()
                .flat_map(|(i, src)| src.iter().map(move |&j| (i, j)))
                .collect();
            edges.sort_unstable();
            edges.dedup();
            let seeds = |kind| {
                work.iter()
                    .filter_map(|&(i, k)| (k == kind).then_some(i))
                    .collect()
            };
            let mut candidates: Vec<_> = g
                .pending
                .iter()
                .filter_map(|&(i, _)| eligible(i).then_some(i))
                .collect();
            candidates.sort_unstable();
            candidates.dedup();
            Some(Self {
                edges,
                scalar: seeds(scalar),
                structured: seeds(structured),
                candidates,
            })
        })
    }

    pub(super) fn record(self, cut: &PortSet) {
        let mut found: Vec<_> = cut.iter().copied().collect();
        found.sort_unstable();
        LOG.with_borrow_mut(|log| log.as_mut().unwrap().cuts.push((self, found)));
    }
}

// The check here sees the detached constructor edges, not the ordinary
// flows already processed by the solver.
pub(in super::super) fn supplies(g: &Graph, conflict: bool) {
    LOG.with_borrow_mut(|log| {
        let Some(log) = log else { return };
        let mut edges = Vec::new();
        let mut caps = Vec::new();
        let mut sources = Vec::new();
        for (&to, from) in &g.product_bounds {
            if g.ports[to].upper.is_some_and(|b| !b.range) {
                caps.push(to);
            }
            for &i in from {
                edges.push((to, i));
                if g.structured_value(i) {
                    sources.push(i);
                }
            }
        }
        edges.sort_unstable();
        caps.sort_unstable();
        sources.sort_unstable();
        log.supplies
            .push((format!("{edges:?} {caps:?} {sources:?}"), conflict));
    });
}

#[test]
fn check_disjoint_inputs() {
    let lib = Prelude::standard().unwrap();
    let mut text =
        String::from("import Yulang.DisjointInputs\nsection\nopen Yulang.DisjointInputs\n");
    let mut missing = false;
    let mut supplies = Vec::new();
    for expr in ["if b: x else: (x,2)", "if b: (1,x) else: x"] {
        let src =
            format!("pub f (b:bool) a x=a+[{expr}]\nmy xs:list (int,int)=[]\npub g=f false xs\n42");
        LOG.set(Some(Reports::default()));
        lib.inspect_script(src.clone().into()).unwrap();
        let reports = LOG.take().unwrap();
        assert!(reports.cuts.iter().any(|(_, cut)| !cut.is_empty()), "{src}");
        for (
            Inputs {
                edges,
                scalar,
                structured,
                candidates,
            },
            cut,
        ) in reports.cuts
        {
            let args = format!("{edges:?} {scalar:?} {structured:?} {candidates:?}");
            writeln!(
                text,
                "example : check {args} {cut:?} = true := by decide +kernel"
            )
            .unwrap();
            if !missing && !cut.is_empty() {
                writeln!(
                    text,
                    "example : check {args} [] = false := by decide +kernel"
                )
                .unwrap();
                writeln!(text,"example : check {edges:?} [] {structured:?} {candidates:?} {cut:?} = false := by decide +kernel").unwrap();
                missing = true;
            }
        }
        supplies.extend(reports.supplies);
    }
    for alt in ["[i]", "{x:i,y:i}"] {
        let src = format!(
            "my is=[2,3,4,2]\nmy a:list (opt int)=[]\nmy step a i=a+[if i == 2: just i else: just {alt}]\nis.fold a step"
        );
        LOG.set(Some(Reports::default()));
        assert!(lib.inspect_script(src.clone().into()).is_err(), "{src}");
        let reports = LOG.take().unwrap();
        assert!(reports.supplies.iter().any(|(_, c)| *c), "{src}");
        supplies.extend(reports.supplies);
    }
    text.push_str("end\nopen Yulang.DisjointInputs.Supplies\n");
    let mut changed = false;
    for (args, conflict) in supplies {
        writeln!(
            text,
            "example : check {args} {conflict} = true := by decide +kernel"
        )
        .unwrap();
        if conflict && !changed {
            writeln!(
                text,
                "example : check {args} false = false := by decide +kernel"
            )
            .unwrap();
            changed = true;
        }
    }
    assert!(missing && changed);
    if let Ok(path) = std::env::var("YULANG_DISJOINT_INPUTS") {
        std::fs::write(path, text).unwrap();
    }
}
