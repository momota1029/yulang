//! Bound the possible lambda identities of a strict conditional. Only the
//! finished operand values choose a row, including after a resumption.
use super::super::super::{
    V,
    lower::{Action, Analysis, DIRECT_LIMIT, Finish},
    route::Route,
};
use super::{Compiler, Entry, Join, Op, Operand, Plan, Site, Summary, VERSIONS_PER_LAMBDA};

pub(super) struct Table(Vec<Row>);

struct Row {
    function: usize,
    callback: Option<usize>,
    entry: Target,
}

#[derive(Clone, Copy)]
pub enum Target {
    Direct(Operand),
    Multi {
        body: Operand,
        path: Path,
    },
    Effectful {
        body: Operand,
        slot: usize,
        route: Route,
    },
}

// Only this prefix of the call site's original evidence is still valid.
// Positions in the shared table count caller frames, never registers.
#[derive(Clone, Copy)]
pub struct Path {
    keys: u64,
    base: usize,
    live: usize,
}

impl Plan {
    pub fn cut(&self, path: &mut Path, slot: usize) -> Route {
        // The old target itself is consumed. Even another request of
        // the same key must now consult the new caller.
        if path.live == 0 {
            return Route::Outer(0);
        }
        let bit = 1u64 << slot;
        debug_assert_ne!(bit & path.keys, 0);
        let rank = (path.keys & (bit - 1)).count_ones() as usize;
        let pos = self.positions[path.base + rank];
        if pos < path.live {
            path.live = pos;
            Route::Local(pos)
        } else {
            Route::Outer(path.live)
        }
    }

    pub fn choice_counts(&self) -> (usize, usize) {
        (
            self.tables.len(),
            self.tables.iter().map(|t| t.0.len()).sum(),
        )
    }

    // Link each potential operation at the call site. Callers can share
    // the instruction graph, but not the caller's evidence.
    pub fn link(&mut self, table: usize, live: usize, mut resolve: impl FnMut(usize) -> Route) {
        for row in &mut self.tables[table].0 {
            match &mut row.entry {
                Target::Direct(_) => (),
                Target::Effectful { slot, route, .. } => *route = resolve(*slot),
                Target::Multi { path, .. } => {
                    path.base = self.positions.len();
                    path.live = live;
                    let mut keys = path.keys;
                    while keys != 0 {
                        let slot = keys.trailing_zeros() as usize;
                        self.positions.push(match resolve(slot) {
                            Route::Local(pos) => pos,
                            Route::Outer(_) => live,
                        });
                        keys &= keys - 1;
                    }
                }
            }
        }
    }

    pub fn selected(&self, table: usize, f: &V, x: &V) -> Option<Target> {
        let V::Closure(function, _) = f else {
            return None;
        };
        let callback = match x {
            V::Closure(body, _) => Some(*body),
            V::Small(_) | V::Leaf(_) => None,
            _ => return None,
        };
        self.tables[table]
            .0
            .iter()
            .find(|r| r.function == *function && r.callback == callback)
            .map(|r| r.entry)
    }
}

// Gather branch targets in the existing alias-resolution pass. The
// scratch ranges are discarded once the relevant call sites are linked.
pub(super) struct Pending {
    ranges: Vec<std::ops::Range<usize>>,
    targets: Vec<usize>,
    calls: Vec<usize>,
    analysis: Analysis,
}

impl Pending {
    pub(super) fn new(len: usize, analysis: Analysis) -> Self {
        Self {
            ranges: vec![0..0; len],
            targets: Vec::new(),
            calls: Vec::new(),
            analysis,
        }
    }

    pub(super) fn record(&mut self, c: &Compiler<'_>, pc: usize, op: &Op) {
        match *op {
            Op::Branch(_, x, y) => {
                let start = self.targets.len();
                for i in [x, y] {
                    if let Some(id) = c.lambda(i) {
                        self.add(start, id);
                    } else {
                        for j in self.ranges[c.origins[i]].clone() {
                            self.add(start, self.targets[j]);
                        }
                    }
                }
                self.ranges[pc] = start..self.targets.len();
            }
            Op::App(f, x)
                if !self.ranges[c.origins[f]].is_empty()
                    || !self.ranges[c.origins[x]].is_empty()
                    || (self.analysis != Analysis::Selected
                        && matches!(c.blocks[pc].entry, Entry::Then { .. })
                        && c.lambda(f).is_some()
                        && c.lambda(x).is_some()) =>
            {
                self.calls.push(pc)
            }
            _ => (),
        }
    }

    fn add(&mut self, start: usize, id: usize) {
        let group = &self.targets[start..];
        if group.len() < VERSIONS_PER_LAMBDA && !group.contains(&id) {
            self.targets.push(id);
        }
    }

    fn candidates<'a>(
        &'a self,
        c: &Compiler<'_>,
        pc: usize,
    ) -> impl Iterator<Item = usize> + use<'a> {
        let range = self.ranges[c.origins[pc]].clone();
        c.lambda(pc)
            .into_iter()
            .chain(self.targets[range].iter().copied())
    }
}

impl Compiler<'_> {
    pub(super) fn select(
        &mut self,
        pending: Pending,
        summaries: &[Option<Summary>],
        joins: &mut [Join],
        sites: &mut [Site],
        tables: &mut Vec<Table>,
    ) {
        for &pc in &pending.calls {
            if !matches!(sites[pc], Site::Ordinary) {
                continue;
            }
            let Op::App(f, x) = self.source[pc] else {
                unreachable!()
            };
            let pass = if matches!(self.blocks[pc].entry, Entry::Then { .. }) {
                pending.analysis
            } else {
                Analysis::Selected
            };
            let scalar = summaries[x].is_some_and(Summary::is_scalar);
            let mut rows = Vec::new();
            let mut attempts = 0;
            'pairs: for id in pending.candidates(self, f) {
                let callbacks = pending.candidates(self, x).map(Some);
                for cb in scalar.then_some(None).into_iter().chain(callbacks) {
                    if attempts == VERSIONS_PER_LAMBDA {
                        break 'pairs;
                    }
                    attempts += 1;
                    if let Some(row) = self.row(summaries, id, cb, pass) {
                        rows.push(row);
                    }
                }
            }
            if rows.is_empty() {
                continue;
            }
            let table = tables.len();
            match self.blocks[pc].entry {
                Entry::Direct => sites[pc] = Site::Select(table),
                Entry::Then { join, .. } => {
                    let Action::Left(tag @ (Finish::Call | Finish::Unprotected), _) =
                        &mut joins[join].action
                    else {
                        unreachable!()
                    };
                    *tag = Finish::Select {
                        table,
                        unprotected: matches!(tag, Finish::Unprotected),
                    };
                }
                _ => unreachable!(),
            }
            tables.push(Table(rows));
        }
    }

    fn row(
        &mut self,
        summaries: &[Option<Summary>],
        id: usize,
        cb: Option<usize>,
        pass: Analysis,
    ) -> Option<Row> {
        let callback = match cb {
            Some(i) => Some(summaries[i]?),
            None => None,
        };
        let (depth, sends) = summaries[id]?.selected_call(callback)?;
        if depth > DIRECT_LIMIT {
            return None;
        }
        let entry = if sends == 0 {
            Target::Direct(self.body(id, cb)?)
        } else {
            // The last bit aliases all larger keys. It cannot name an operation.
            if sends >> super::super::OVERFLOW != 0 {
                return None;
            }
            match pass {
                Analysis::Multi => Target::Multi {
                    body: self.body(id, cb)?,
                    path: Path {
                        keys: sends,
                        base: 0,
                        live: 0,
                    },
                },
                Analysis::Effectful if sends.is_power_of_two() => Target::Effectful {
                    body: self.body(id, cb)?,
                    slot: sends.trailing_zeros() as usize,
                    route: Route::Outer(0),
                },
                _ => return None,
            }
        };
        let body = |i: usize| match self.source[i] {
            Op::Lam(body) => body,
            _ => unreachable!(),
        };
        Some(Row {
            function: body(id),
            callback: cb.map(body),
            entry,
        })
    }
}
