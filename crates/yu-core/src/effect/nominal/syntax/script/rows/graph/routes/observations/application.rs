//! Snapshot an ordinary application at entry, after contextual casts and
//! after reading the result. Record the entire suffix of every input list,
//! so an extra edge elsewhere is just as visible as a missing one here.
use super::super::super::lists::ResultKind;
use super::*;

pub(in super::super::super) struct Source {
    f: CallTarget,
    gap: usize,
    entry: String,
}

pub(in super::super::super) fn start(
    g: &Graph,
    f: CallTarget,
    x: Id,
    arg: Option<Id>,
    now: Id,
) -> Option<Source> {
    REPORT.with_borrow(|report| {
        report.as_ref().map(|_| {
            // SpineProjection.extend. Include the direct declarations
            // through f. A private continuation always has a smaller index.
            let gap = match f {
                CallTarget::Value(_) => 0,
                CallTarget::Direct(i) => i + 1,
            };
            Source {
                f,
                gap,
                entry: format!(
                    "⟨{}, {x}, {}, {now}, {}, {}, {}, {}⟩",
                    f.witness(g),
                    option(arg),
                    option(f.arrow(g).map(|a| arrow(a.witness(g)))),
                    g.ports.len() + gap,
                    g.rows.len(),
                    g.casts.is_some()
                ),
            }
        })
    })
}

pub(in super::super::super) struct Before {
    source: Source,
    actual: Triple,
    checked: Id,
    ports: usize,
    lengths: Vec<usize>,
    pending: usize,
    sites: usize,
    action: Option<Id>,
    kind: ResultKind,
    early: usize,
    lists: usize,
}

impl Source {
    pub(in super::super::super) fn call(self, g: &Graph, a: Stage, checked: Id) -> Before {
        Before {
            source: self,
            actual: arrow(a.witness(g)),
            checked,
            ports: g.ports.len(),
            lengths: g.rows.iter().map(<[Id]>::len).collect(),
            pending: g.pending.len(),
            sites: g.calls.len(),
            action: g.computations.get(&a.input).copied(),
            kind: a
                .output
                .value()
                .map_or(ResultKind::Value, |i| g.ports[i].result),
            early: g.early_results.len(),
            lists: g.list_heads.len(),
        }
    }
}

impl Before {
    pub(in super::super::super) fn finish(self, g: &Graph, result: CallTarget) {
        let Source { f, gap, entry } = self.source;
        let stored = arrow(f.arrow(g).unwrap().witness(g));
        assert_eq!(stored, self.actual);
        let needs = f.value().is_none_or(|i| g.ports[i].needs_arrow());
        let checked = self.checked;
        let ports = self.ports;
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
        let kind = match self.kind {
            ResultKind::Value | ResultKind::Empty => ".ordinary",
            ResultKind::Pending => ".pending",
            ResultKind::ReturnsEmpty => ".returnsEmpty",
        };
        let early = &g.early_results[self.early..];
        let lists: Vec<_> = (ports..g.ports.len())
            .filter_map(|i| Some((i, g.list_center(i)?, g.list_sites[&i])))
            .collect();
        assert_eq!(self.lists + lists.len(), g.list_heads.len());
        // Only new live ports move past the virtual declarations. A
        // direct result denotes one of those declarations, already in scope.
        let moved = |i| if i >= ports { i + gap } else { i };
        let early: Vec<_> = early.iter().map(|&(i, j)| (moved(i), moved(j))).collect();
        let lists: Vec<_> = lists
            .into_iter()
            .map(|(i, j, b)| (moved(i), moved(j), b))
            .collect();
        let result = match result {
            CallTarget::Value(i) => moved(i),
            CallTarget::Direct(i) => ports + i,
        };
        let ports = ports + gap;
        REPORT.with_borrow_mut(|report| {
            let lines = report.as_mut().unwrap();
            lines.cover("call", true);
            lines.cover("pending result", self.kind == ResultKind::Pending);
            lines.cover("empty result", self.kind == ResultKind::ReturnsEmpty);
            lines.insert(format!(
                "Yulang.CallSite.check {entry} ⟨{needs}, {stored:?}, {checked}, {ports}, {before}, {}⟩ \
                 ⟨{after}, {flow:?}, {edges:?}, {sites:?}⟩ ⟨{kind}, {result}, {}, {early:?}, {lists:?}⟩ = true",
                option(self.action), g.ports.len() + gap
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
