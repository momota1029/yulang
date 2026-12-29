//! RoleArguments.check_iff. Inspect all pending stages before selecting
//! another member, then read back the edges added by the release.
use super::*;
use crate::effect::nominal::syntax::Prelude;
use std::{cell::RefCell, collections::BTreeSet, fmt::Write};

thread_local! {
    static REPORTS: RefCell<Option<BTreeSet<Report>>> = const { RefCell::new(None) };
}

type Edge = (Id, Id);

pub(super) struct Before {
    queued: Vec<Edge>,
    tops: Vec<Id>,
    start: usize,
}

pub(super) fn begin(g: &Graph, mut f: Id) -> Option<Before> {
    if !REPORTS.with_borrow(Option::is_some) {
        return None;
    }
    let methods = &g.casts.as_ref()?.methods;
    let mut queued = Vec::new();
    let mut tops = Vec::new();
    let mut seen = PortSet::default();
    while seen.insert(f)
        && let Some(Callee::Open(args)) = methods.get(&f)
    {
        for arg in args {
            queued.push((arg.value, arg.domain));
            if g.ports[arg.domain].top {
                tops.push(arg.domain);
            }
        }
        let Some(next) = g.ports[f].arrow else { break };
        f = next.output;
    }
    (!queued.is_empty()).then_some(Before {
        queued,
        tops,
        start: g.pending.len(),
    })
}

#[derive(Eq, Ord, PartialEq, PartialOrd)]
struct Report {
    queued: Vec<Edge>,
    tops: Vec<Id>,
    actual: Vec<Edge>,
}

impl Before {
    pub(super) fn finish(self, g: &Graph) {
        let actual = g.pending.iter().skip(self.start).copied().collect();
        REPORTS.with_borrow_mut(|rs| {
            rs.as_mut().unwrap().insert(Report {
                queued: self.queued,
                tops: self.tops,
                actual,
            });
        });
    }
}

#[test]
fn check_role_arguments() {
    let lib = Prelude::standard().unwrap();
    let mut text = String::from("import Yulang.RoleArguments\nopen Yulang.RoleArguments\n");
    for (get, count) in [
        ("(a.make 7).raw", 1),
        (r"([1,2].fold (B {raw:0}) (\v x -> B {raw:v.raw+x})).raw", 2),
    ] {
        let source = format!(
            r"struct A {{q:int}}
struct B {{raw:int}}
struct C {{z:int}}
cast(x:C): int=x.z
role Build 'a 'x:
    type payload
    our a.make: 'x -> payload
impl Build A int:
    type payload = B
    our a.make i=B {{raw:i}}
my pick(a:A)={get}
pick (A {{q:1}})"
        );
        REPORTS.set(Some(BTreeSet::new()));
        lib.inspect_script(source.into()).unwrap();
        let reports = REPORTS.take().unwrap();
        assert!(reports.iter().any(|r| r.actual.len() == count));
        let mut altered = false;
        for Report {
            queued,
            tops,
            actual,
        } in reports
        {
            let check = format!("example : check {queued:?} {tops:?}");
            writeln!(text, "{check} {actual:?} = true := by decide +kernel").unwrap();
            if !altered && actual.len() == count {
                let missing = &actual[1..];
                let reversed: Vec<_> = actual.iter().map(|&(a, b)| (b, a)).collect();
                for bad in [missing, &reversed] {
                    writeln!(text, "{check} {bad:?} = false := by decide +kernel").unwrap();
                }
                altered = true;
            }
        }
    }
    if let Ok(path) = std::env::var("YULANG_ROLE_ARGUMENTS") {
        std::fs::write(path, text).unwrap();
    }
}
