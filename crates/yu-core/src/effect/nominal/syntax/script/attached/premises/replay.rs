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
