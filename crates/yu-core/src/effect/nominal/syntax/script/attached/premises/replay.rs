//! Kernel replay of the directly inferred child dictionary keys.
//! Every list is kept in observed order. Outputs and transitive helper
//! requirements are outside this check.
use super::{Need, PremiseKey};
use crate::recursive::branch::handlers::observations::Report;
use std::{cell::RefCell, collections::HashMap};

thread_local! {
    static REPORT: RefCell<Option<Report>> = const { RefCell::new(None) };
}

pub(super) fn active() -> bool {
    REPORT.with_borrow(|report| report.is_some())
}

type Key = (usize, u64, PremiseKey);

fn keys(needs: &[Need]) -> Vec<Key> {
    needs
        .iter()
        .map(|need| (need.param, need.role.id, need.key))
        .collect()
}

pub(super) struct Direct {
    written: Vec<Key>,
    members: Vec<Vec<Key>>,
}

impl Direct {
    pub(super) fn new(written: &[Need]) -> Self {
        Self {
            written: keys(written),
            members: Vec::new(),
        }
    }

    pub(super) fn member(&mut self, reads: &[Need]) {
        self.members.push(keys(reads));
    }

    pub(super) fn published<'a>(self, table: &[Need], bodies: impl Iterator<Item = &'a [Need]>) {
        REPORT.with_borrow_mut(|report| {
            let Some(log) = report else { return };
            let mut names = HashMap::new();
            let mut encode = |keys: Vec<Key>| {
                keys.into_iter()
                    .map(|key| {
                        let fresh = names.len();
                        *names.entry(key).or_insert(fresh)
                    })
                    .collect::<Vec<_>>()
            };
            let written = encode(self.written);
            let members: Vec<_> = self.members.into_iter().map(&mut encode).collect();
            let table = encode(keys(table));
            let bodies: Vec<_> = bodies.map(|body| encode(keys(body))).collect();
            let statement = |table: &[usize], bodies: &[Vec<usize>]| {
                format!("checkDirect {written:?} {members:?} {table:?} {bodies:?}")
            };
            log.insert(format!("{} = true", statement(&table, &bodies)));
            if table.len() > 1 && members.len() > 1 {
                let mut reversed = table.clone();
                reversed.swap(0, 1);
                let exchanged = vec![reversed.clone(); bodies.len()];
                // Exchange all copies too, so the rejection must check
                // the ordering rather than just agreement of the copies.
                log.insert(format!("{} = false", statement(&reversed, &exchanged)));
                let mut truncated = table.clone();
                truncated.pop();
                let dropped = vec![truncated.clone(); bodies.len()];
                log.insert(format!("{} = false", statement(&truncated, &dropped)));
                let mut divergent = vec![table.clone(); bodies.len()];
                divergent.last_mut().unwrap().pop();
                log.insert(format!("{} = false", statement(&table, &divergent)));
                log.cover("direct multi-member inference", written.is_empty());
                log.cover(
                    "explicit seed precedes new child",
                    written.len() == 1
                        && table.first() == written.first()
                        && members.iter().flatten().any(|key| !written.contains(key)),
                );
                log.cover(
                    "two members discover the same child",
                    members[0]
                        .iter()
                        .any(|key| members[1].contains(key) && !written.contains(key)),
                );
            }
        });
    }
}

#[test]
fn check_direct_member_requirements() {
    use crate::effect::nominal::syntax::Prelude;
    use std::fmt::Write;

    let source = "role Pick 'c 'k:
    type value
    our c.pick: 'k -> value
    our c.other: 'k -> value
struct inner {n:int} with:
    impl Pick int:
        type value=int
        our r.pick i=r.n+i
        our r.other i=r.n-i
struct pair 'a 'b {x:'a, y:'b}
impl Pick (pair 'a 'b) int!:
    type value=int
    our p.pick i=p.x.pick i
    our p.other i=p.y.pick i
my p = pair {x:inner {n:1},y:inner {n:40}}
(p.pick 1,p.other 2)";
    let prelude = Prelude::standard().unwrap();
    REPORT.set(Some(Report::default()));
    let explicit = " where Pick('b,int,value=int)";
    for (clause, repeat, expected) in [
        ("", false, "(2, 42)"),
        (explicit, false, "(2, 42)"),
        (explicit, true, "(2, 3)"),
    ] {
        let mut source = source.replace("int!:", &format!("int{clause}:"));
        if repeat {
            source = source.replace("p.y.pick i", "p.x.pick i");
        }
        let script = prelude.compile_script(source.into()).unwrap();
        assert_eq!(script.run(&mut Vec::new(), 128).unwrap(), [expected]);
    }
    let log = REPORT.take().unwrap();
    log.require(&[
        "direct multi-member inference",
        "explicit seed precedes new child",
        "two members discover the same child",
    ]);
    // Calling just the first method does not excuse the registered
    // dictionary from a prerequisite discovered by its second member.
    let dormant = source
        .replace("int!:", "int:")
        .replace("y:inner {n:40}", "y:true")
        .replace("(p.pick 1,p.other 2)", "p.pick 1");
    assert!(prelude.compile_script(dormant.into()).is_err());
    if let Some(path) = std::env::var_os("YULANG_DIRECT_MEMBER_REPORT") {
        let mut proof = String::from(
            "import Yulang.ResolvedMemberRequirements\nopen Yulang.UnifiedInference.QualifiedExecution.ResolvedMethodUses.ResolvedMemberRequirements\n",
        );
        for line in log.finish() {
            writeln!(proof, "example : {line} := by decide +kernel").unwrap();
        }
        std::fs::write(path, proof).unwrap();
    }
}

// Record the actual key projection of a complete worklist update trace.
// Ceilings and rows are not re-encoded as keys. The kernel separately
// audits closure over every registered edge, not just visited edges.
thread_local! {
    static PROPAGATION: RefCell<Option<Vec<Certificate>>> = const { RefCell::new(None) };
}

type Edge = (usize, usize, Vec<Option<PremiseKey>>);
type KeyTables = Vec<Vec<Key>>;
type Callers = Vec<(usize, super::Dependency)>;

#[derive(Clone)]
struct Observation {
    edge: usize,
    child: Vec<Key>,
    before: Vec<Key>,
    after: Vec<Key>,
}

#[derive(Clone)]
pub(super) struct Worklist {
    seed: KeyTables,
    edges: Vec<Edge>,
    offsets: Vec<usize>,
    history: Vec<Observation>,
}

struct Certificate {
    worklist: Worklist,
    installed: KeyTables,
}

impl Worklist {
    pub(super) fn capture(callers: &[Callers], updates: &[Vec<Need>]) -> Option<Self> {
        PROPAGATION.with_borrow(|report| {
            report.as_ref()?;
            let mut edges = Vec::new();
            let mut offsets = Vec::new();
            for (child, entries) in callers.iter().enumerate() {
                offsets.push(edges.len());
                edges.extend(
                    entries
                        .iter()
                        .map(|(parent, edge)| (child, *parent, edge.arguments.clone())),
                );
            }
            if edges.is_empty() {
                return None;
            }
            Some(Self {
                seed: updates.iter().map(|ns| keys(ns)).collect(),
                edges,
                offsets,
                history: Vec::new(),
            })
        })
    }

    pub(super) fn step(
        &mut self,
        child: usize,
        callers: &Callers,
        edge: &super::Dependency,
        source: &[Need],
        before: &[Need],
        after: &[Need],
    ) {
        let index = callers
            .iter()
            .position(|(_, actual)| std::ptr::eq(actual, edge))
            .expect("the chosen edge belongs to the child");
        self.history.push(Observation {
            edge: self.offsets[child] + index,
            child: keys(source),
            before: keys(before),
            after: keys(after),
        });
    }

    pub(super) fn published<'a>(self, groups: impl Iterator<Item = &'a [Need]>) {
        let installed = groups.map(keys).collect();
        PROPAGATION.with_borrow_mut(|report| {
            if let Some(log) = report {
                log.push(Certificate {
                    worklist: self,
                    installed,
                });
            }
        });
    }

    fn emit(&self, installed: &KeyTables, out: &mut String, accepted: bool, closure_only: bool) {
        use std::fmt::Write;
        fn key(input: PremiseKey) -> String {
            match input {
                PremiseKey::Unary => ".unary".into(),
                PremiseKey::Fixed(base) => format!(".fixed {}", base as usize),
                PremiseKey::Nominal(id) => format!(".nominal {id}"),
                PremiseKey::Parameter(column) => format!(".parameter {column}"),
            }
        }
        fn need((receiver, role, input): Key) -> String {
            format!("⟨{receiver}, {role}, {}⟩", key(input))
        }
        fn list(values: impl Iterator<Item = String>) -> String {
            format!("[{}]", values.collect::<Vec<_>>().join(", "))
        }
        fn table(facts: &KeyTables) -> String {
            list(facts.iter().enumerate().flat_map(|(group, needs)| {
                needs
                    .iter()
                    .map(move |&input| format!("⟨{group}, {}⟩", need(input)))
            }))
        }
        let edges = list(self.edges.iter().map(|(child, parent, args)| {
            let args = list(args.iter().map(|input| match *input {
                None => "none".into(),
                Some(input) => format!("some ({})", key(input)),
            }));
            format!("⟨{child}, {parent}, {args}⟩")
        }));
        let history = list(self.history.iter().map(|record| {
            let child = list(record.child.iter().copied().map(need));
            let before = list(record.before.iter().copied().map(need));
            let after = list(record.after.iter().copied().map(need));
            format!("⟨{}, {child}, {before}, {after}⟩", record.edge)
        }));
        let seed = table(&self.seed);
        let installed = table(installed);
        writeln!(
            out,
            "example : Propagation.check {seed} {edges} {history} {installed} = {accepted} := by decide +kernel",
        )
        .unwrap();
        if closure_only {
            writeln!(
                out,
                "example : (Propagation.replay {edges} {seed} {history}).map (fun state => Propagation.sameGroups state {installed}) = some true := by decide +kernel",
            )
            .unwrap();
            writeln!(
                out,
                "example : Propagation.checkClosed {edges} {installed} = false := by decide +kernel",
            )
            .unwrap();
        }
    }
}

#[test]
fn check_transitive_member_requirements() {
    use crate::effect::nominal::syntax::Prelude;
    let source = "role Pick 'a 'k:
    type output
    our a.pickx:'k -> output
struct leaf {n:int} with:
    impl Pick bool:
        type output=int
        our x.pickx k=x.n
struct box 'a 'b {item:'a, key:'b}
impl Pick (box 'a 'b) int:
    type output=int
    our x.pickx n={x.item.pickx x.key; n}
struct outer 'a 'b {key:'a, item:'b}
impl Pick (outer 'a 'b) int:
    type output=int
    our x.pickx n=(box {item:x.item,key:x.key}).pickx n
struct crown 'a 'b {item:'a, key:'b}
impl Pick (crown 'a 'b) int:
    type output=int
    our x.pickx n=(outer {key:x.key,item:x.item}).pickx n
my o = crown {item:leaf {n:7},key:false}
o.pickx 42";
    let prelude = Prelude::standard().unwrap();
    PROPAGATION.set(Some(Vec::new()));
    let script = prelude.compile_script(source.into()).unwrap();
    assert_eq!(script.run(&mut Vec::new(), 128).unwrap(), ["42"]);
    let traces = PROPAGATION.take().unwrap();
    let mut proof = String::from(
        "import Yulang.ResolvedMemberRequirements\nopen Yulang.UnifiedInference.QualifiedExecution.ResolvedMethodUses.ResolvedMemberRequirements\n",
    );
    let mut reordered = false;
    let mut depth = false;
    let mut truncated = false;
    for Certificate {
        worklist,
        installed,
    } in traces
    {
        worklist.emit(&installed, &mut proof, true, false);
        for (i, event) in worklist.history.iter().enumerate() {
            let (child, parent, args) = &worklist.edges[event.edge];
            if let [(0, role, PremiseKey::Parameter(1))] = event.child.as_slice()
                && event.before.is_empty()
                && event.after == [(1, *role, PremiseKey::Parameter(0))]
            {
                assert_eq!(
                    args,
                    &[
                        Some(PremiseKey::Parameter(1)),
                        Some(PremiseKey::Parameter(0))
                    ]
                );
                assert_ne!(child, parent);
                reordered = true;

                let mut wrong_table = worklist.clone();
                wrong_table.history[i].after = event.child.clone();
                wrong_table.emit(&installed, &mut proof, false, false);

                let mut wrong_arguments = worklist.clone();
                wrong_arguments.edges[event.edge].2.swap(0, 1);
                wrong_arguments.emit(&installed, &mut proof, false, false);
            }
            if i > 0
                && event.before != event.after
                && worklist.history[..i].iter().any(|earlier| {
                    let (_, previous_parent, _) = worklist.edges[earlier.edge];
                    previous_parent == *child
                        && earlier.before != earlier.after
                        && earlier.after == event.child
                })
            {
                depth = true;
            }
        }
        if let Some(i) = worklist
            .history
            .iter()
            .rposition(|step| step.before != step.after)
        {
            let mut incomplete = worklist.clone();
            let mut incomplete_tables = installed.clone();
            let event = &worklist.history[i];
            let (_, parent, _) = worklist.edges[event.edge];
            incomplete.history.truncate(i);
            incomplete_tables[parent].clone_from(&event.before);
            incomplete.emit(&incomplete_tables, &mut proof, false, true);
            truncated = true;
        }
    }
    assert!(reordered, "actual edge permutes the receiver and key");
    assert!(
        depth,
        "a transported key travels along a second actual edge"
    );
    assert!(
        truncated,
        "check closure after dropping an otherwise valid final update"
    );

    if let Some(path) = std::env::var_os("YULANG_TRANSITIVE_MEMBER_REPORT") {
        std::fs::write(path, proof).unwrap();
    }
}
