//! Observe the Return contribution before sorting and merging public names.
//! The graph and chain encodings are shared by display, projection, and
//! signed activation. Parent order and link order are part of the input.
use super::*;
use crate::effect::Mark;
use crate::recursive::branch::handlers::observations::REPORT;

pub(in super::super) fn grant(p: &Permission) -> String {
    match p {
        Permission::Hidden => "some []".to_owned(),
        Permission::Glob => "none".to_owned(),
        Permission::Only(parents) => format!("some {parents:?}"),
    }
}

fn edge(t: &Transfer) -> String {
    match t {
        Transfer::Copy => ".copy".into(),
        Transfer::Remove(keys) => format!(".remove {keys:?}"),
        Transfer::Consume(id, p) => format!(".consume {id} ({})", grant(p)),
    }
}

pub(in super::super) fn graph(nodes: &[(Vec<Id>, Transfer)]) -> String {
    let rows: Vec<_> = nodes
        .iter()
        .map(|(ids, t)| format!("({ids:?}, {})", edge(t)))
        .collect();
    format!("[{}]", rows.join(", "))
}

pub(in super::super) fn chain(c: &chains::Chain) -> String {
    let (head, links) = c.links();
    let tests: Vec<_> = links
        .iter()
        .map(|(i, t)| format!("({i}, {})", edge(t)))
        .collect();
    format!("{head} [{}]", tests.join(", "))
}

fn input(plan: &Plan, order: &[Id]) -> String {
    match plan {
        Plan::Graph(p) => format!("checkGraph {} {order:?}", graph(&p.nodes)),
        Plan::Chain(c) => format!("checkChain {}", chain(c)),
    }
}

pub(in super::super) fn display(origin: Id, plan: Option<&Plan>, pure: bool, items: &[String]) {
    REPORT.with_borrow_mut(|report| {
        let Some(lines) = report else { return };
        let shown = match items {
            [] => 0,
            [name] if name.ends_with('?') => 2,
            [_] => 1,
            _ => panic!("multiple labels on one return atom"),
        };
        lines.cover("return display", true);
        lines.cover("question", shown == 2);
        lines.cover("pure omission", pure);
        let Some(plan) = plan else {
            lines.insert(format!(
                "Yulang.PlanDecision.checkNone {pure} {shown} = true"
            ));
            return;
        };
        // Also exercise the actual search with a visitor when the renderer
        // short circuits on pure. The decision itself must match its output.
        let conditional = plan.conditional(origin);
        let mut order = Vec::new();
        assert_eq!(
            conditional,
            !plan.search(|t| t.direct(origin), |i| order.push(i))
        );
        let release = plan.needs_release(origin);
        lines.cover("chain display", matches!(plan, Plan::Chain(_)));
        lines.cover("glob omission", !pure && conditional && !release);
        lines.cover("direct priority", !pure && !conditional && release);
        lines.insert(format!(
            "Yulang.PlanDecision.{} {origin} {pure} {conditional} {release} {shown} = true",
            input(plan, &order)
        ));
    });
}

fn tag(m: &Mark) -> String {
    format!("({}, {}, {:?})", m.parent, m.op, m.weight)
}

// No extra invocation of a client predicate. Unread answers are irrelevant
// after an early success. For a negative search Lean requires closure.
#[derive(Default)]
pub(in super::super) struct Search {
    pub(in super::super) order: Vec<Id>,
    used: Vec<Id>,
    forwarded: Vec<Id>,
}

impl Search {
    pub(in super::super) fn consumer(&mut self, id: Id, used: bool, forwarded: bool) {
        if used {
            self.used.push(id);
        }
        if forwarded {
            self.forwarded.push(id);
        }
    }

    pub(in super::super) fn decision(&self, plan: &Plan, m: &Mark, survived: bool) {
        REPORT.with_borrow_mut(|report| {
            let Some(lines) = report else { return };
            lines.cover("surviving plan", survived);
            lines.cover("blocked plan", !survived);
            lines.insert(format!(
                "Yulang.PlanSurvival.{} {} {:?} {:?} {survived} = true",
                input(plan, &self.order),
                tag(m),
                self.used,
                self.forwarded
            ));
        });
    }

    pub(in super::super) fn atom(
        &self,
        p: &Permission,
        marks: (&Mark, &Mark),
        removed: &[Key],
        plan: Option<&Plan>,
        results: (Option<bool>, Option<bool>),
        emitted: Option<&Mark>,
    ) {
        REPORT.with_borrow_mut(|report| {
            let Some(lines) = report else { return };
            let (before, inside) = marks;
            let mask = grant(p);
            let (search, survived) = results;
            let boolean = |b: Option<bool>| b.map_or_else(|| "none".into(), |x| format!("some {x}"));
            let answer = emitted.map_or_else(|| "none".into(), |x| format!("some {}", tag(x)));
            let p = match plan {
                None => "none".into(),
                Some(Plan::Graph(g)) => format!("some (.graph {})", graph(&g.nodes)),
                Some(Plan::Chain(c)) => format!("some (.chain {})", chain(c)),
            };
            lines.cover("signed release", emitted.is_some() && before.weight.iter().any(|&i| i < 0));
            lines.cover("key removal", search == Some(true));
            if let Some(outside) = emitted {
                lines.insert(format!("Yulang.PlanSurvival.checkBoundary ({mask}) {} {} {} = true",
                    tag(before), tag(inside), tag(outside)));
            }
            lines.insert(format!("Yulang.PlanAtom.check ({mask}) {} {} {removed:?} ({p}) {:?} {:?} {:?} ({}) ({}) ({answer}) = true",
                tag(before), tag(inside), self.used, self.forwarded, self.order, boolean(search), boolean(survived)));
        });
    }
}
