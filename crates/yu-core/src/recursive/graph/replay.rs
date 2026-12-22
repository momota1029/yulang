//! Measure the real CSR, both DFS passes and publication. Runs only in unit tests.
use super::Components;
use crate::interval::{
    Base::Int,
    Term::{Atom, Hole},
};
use crate::mono::Value::Num;
use crate::recursive::{
    Action::{Call, Dot, Ret},
    Arg::{Dec, Input, Literal, Pack, Unpack},
    Body::{IfZero, One},
    Definition, Definitions,
    Parameter::{Method, Plain},
};
use std::{cell::RefCell, fmt::Write};

#[derive(Clone)]
struct Report {
    offsets: Vec<usize>,
    sources: Vec<usize>,
    order: Vec<usize>,
    index: Vec<usize>,
    members: Vec<super::Group>,
    flags: Vec<bool>,
}

struct Turn {
    edges: Vec<Vec<usize>>,
    pending: Vec<usize>,
    picks: Option<Vec<Option<usize>>>,
    report: Report,
}

thread_local! {
    static TRACE: RefCell<Option<Vec<Turn>>> = const { RefCell::new(None) };
}

pub(super) fn start() -> Option<Vec<usize>> {
    TRACE.with_borrow(|t| t.as_ref().map(|_| Vec::new()))
}

pub(super) fn snapshot(
    edges: &[impl AsRef<[usize]>],
    pending: Vec<usize>,
    offsets: Vec<usize>,
    sources: Vec<usize>,
    order: Vec<usize>,
    c: &Components,
) {
    TRACE.with_borrow_mut(|t| {
        t.as_mut().unwrap().push(Turn {
            edges: edges.iter().map(|row| row.as_ref().to_vec()).collect(),
            pending,
            picks: None,
            report: Report {
                offsets,
                sources,
                order,
                index: c.index.clone(),
                members: c.members.clone(),
                flags: c.safe.clone(),
            },
        })
    });
}

pub(in crate::recursive) fn selected(picks: &[Option<usize>]) {
    TRACE.with_borrow_mut(|t| {
        if let Some(trace) = t.as_mut() {
            let current = trace.last_mut().unwrap();
            assert_eq!(current.pending.len(), picks.len());
            assert!(current.picks.replace(picks.to_vec()).is_none());
        }
    });
}

fn write_report(out: &mut String, t: &Turn, x: &Report, expected: bool) {
    let ids = x
        .index
        .iter()
        .map(|id| format!("some {id}"))
        .collect::<Vec<_>>()
        .join(",");
    writeln!(out, "example : Partition.Replay.check #{:?} {:?} ⟨{:?}, {:?}, {:?}, [{ids}], {:?}, {:?}⟩ = {expected} := by decide +kernel",
        t.edges,t.pending,x.offsets,x.sources,x.order,x.members,x.flags).unwrap();
}

fn write_turn(out: &mut String, turn: &Turn, after: &Turn) {
    let picks = turn.picks.as_ref().unwrap();
    let sites = turn
        .pending
        .iter()
        .zip(picks)
        .map(|(i, j)| match j {
            None => format!("⟨{i}, none⟩"),
            Some(k) => format!("⟨{i}, some {k}⟩"),
        })
        .collect::<Vec<_>>()
        .join(",");
    for (expected, edges, pending) in [
        (true, &after.edges, &after.pending),
        (false, &turn.edges, &after.pending),
        (false, &after.edges, &turn.pending),
    ] {
        writeln!(out,"example : MethodWave.Replay.check #{:?} {:?} [{sites}] #{edges:?} {pending:?} = {expected} := by decide +kernel",turn.edges,turn.pending).unwrap();
    }
}

// A call via the inner method exposes the outer receiver. Resolving
// the latter adds a back-edge to vertex zero on the following turn.
fn recursive_group() -> Definitions {
    let defs = [
        (
            Plain(Atom(Int)),
            IfZero(Ret(Literal(Num(7.into()))), Dot(1, "take".into(), 10, Dec)),
        ),
        (Plain(Hole(7)), One(Dot(3, "wrap".into(), 14, Input))),
        (
            Method("box".into(), "take".into(), Hole(9)),
            One(Call(0, Unpack("box".into(), 11))),
        ),
        (
            Plain(Hole(12)),
            One(Ret(Pack("inner".into(), Box::new(Input)))),
        ),
        (
            Method("inner".into(), "wrap".into(), Hole(13)),
            One(Ret(Pack(
                "box".into(),
                Box::new(Unpack("inner".into(), 15)),
            ))),
        ),
    ];
    Definitions {
        names: (0..defs.len() as u64).collect(),
        declarations: defs
            .into_iter()
            .enumerate()
            .map(|(i, (param, body))| {
                (
                    i as u64,
                    Definition {
                        param,
                        body,
                        extra: vec![],
                    },
                )
            })
            .collect(),
        captured: vec![],
    }
}

#[test]
fn replay_graph_and_method_waves() {
    TRACE.with_borrow_mut(|t| *t = Some(Vec::new()));
    let resolved = recursive_group().resolve().unwrap();
    assert_eq!(resolved.stats().rounds, 2);
    assert_eq!(
        resolved.plan().iter().map(|x| x.target).collect::<Vec<_>>(),
        [4, 2]
    );
    super::partition(&[] as &[Vec<usize>], std::iter::empty());
    super::partition(&[vec![0, 0]], [0, 0].into_iter());
    super::partition(
        &[vec![2, 1, 2, 1], vec![0], vec![], vec![3, 1], vec![]],
        [2, 2, 3].into_iter(),
    );
    super::partition(
        &[vec![2, 1], vec![0, 3], vec![3], vec![2]],
        std::iter::empty(),
    );
    let reports = TRACE.take().unwrap();
    assert_eq!(reports.len(), 7);
    let mut file =
        String::from("import Yulang.MethodReplay\nopen Yulang.UnifiedInference.SccProjection\n");
    for turn in &reports {
        write_report(&mut file, turn, &turn.report, true);
    }
    for pair in reports[..3].windows(2) {
        write_turn(&mut file, &pair[0], &pair[1]);
    }
    let t = &reports[5];
    for i in 0..6 {
        let mut x = t.report.clone();
        match i {
            0 => x.offsets[1] += 1,
            1 => x.sources[0] += 1,
            2 => x.order.swap(0, 1),
            3 => x.index[0] += 1,
            4 => x.members.reverse(),
            _ => x.flags[0] = !x.flags[0],
        }
        write_report(&mut file, t, &x, false);
    }
    if let Some(path) = std::env::var_os("YULANG_GRAPH_REPORT") {
        std::fs::write(path, file).unwrap();
    }
}
