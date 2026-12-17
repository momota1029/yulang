//! Observe the append-only part of one resolved application. Snapshot the
//! lengths before graph mutation, so surplus edges to other destinations
//! are checked as well as the edges we expect the call to create.
use super::*;

pub(in super::super::super) struct Before {
    lengths: Vec<usize>,
    pending: usize,
    sites: usize,
    action: Option<Id>,
}

impl Before {
    pub(in super::super::super) fn call(g: &Graph, a: Arrow) -> Option<Self> {
        REPORT.with_borrow(|report| {
            report.as_ref().map(|_| Self {
                lengths: g.rows.iter().map(Vec::len).collect(),
                pending: g.pending.len(),
                sites: g.calls.len(),
                action: g.computations.get(&a.input).copied(),
            })
        })
    }

    pub(in super::super::super) fn finish(
        self,
        g: &Graph,
        a: Arrow,
        checked: Id,
        arg: Option<Id>,
        now: Id,
    ) {
        let before = self.lengths.len();
        let after = g.rows.len();
        let flow: Vec<_> = g.pending.range(self.pending..).copied().collect();
        let mut edges = Vec::new();
        for (to, xs) in g.rows.iter().enumerate() {
            let start = self.lengths.get(to).copied().unwrap_or_default();
            edges.extend(xs[start..].iter().map(|&from| (from, to)));
        }
        let sites: Vec<_> = (before..after)
            .filter_map(|i| {
                let (receiver, mask) = g.calls.get(&i)?;
                Some((i, *receiver, mask == &Permission::Glob))
            })
            .collect();
        assert_eq!(self.sites + sites.len(), g.calls.len());
        REPORT.with_borrow_mut(|report| {
            report.as_mut().unwrap().insert(format!(
                "Yulang.CallEmission.check {:?} {checked} ({}) ({}) {now} {before} {after} {flow:?} {edges:?} {sites:?} = true",
                arrow(a), option(arg), option(self.action)
            ));
        });
    }
}

pub(in super::super::super) fn argument(
    g: &Graph,
    row: Id,
    before: usize,
    pending: bool,
    incoming: &[Id],
    arg: Option<Id>,
) {
    REPORT.with_borrow_mut(|report| {
        let Some(lines) = report else {return};
        let emissions: Vec<_> = g.operations[before..].iter().map(|(i,_)| *i).collect();
        lines.insert(format!(
            "Yulang.CallEmission.checkArgument {row} {incoming:?} {emissions:?} {pending} ({}) = true",
            option(arg)
        ));
    });
}
