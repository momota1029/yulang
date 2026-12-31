//! SymbolicOpening.{residual_exact,assigned,symbolic,forward}.
//! A column is the set of ports reachable from one input. Represent
//! four columns by one packed propagation, using the same OR as facts.
use super::*;
use arrayvec::ArrayVec;
use std::sync::OnceLock;

#[derive(Debug, Default)]
pub(super) struct Columns {
    // Only locally propagated tables are known to be closed. A decoded
    // table may still use columns but must retain every nonzero fact.
    closed: bool,
    basis: OnceLock<Arc<Basis>>,
}

pub(super) enum Incoming {
    Empty,
    Named(Arc<Basis>, [Flags; 4]),
    Dense(Table),
}

impl Incoming {
    // Always read together with the body at i. A residual on its own
    // need not equal the original incoming word.
    pub(super) fn flags(&self, i: Id) -> Flags {
        match self {
            Self::Empty => Flags::default(),
            Self::Dense(table) => table.flags(i),
            Self::Named(basis, values) => {
                let mut names = basis.names.flags(i).0;
                let mut flags = Flags::default();
                while names != 0 {
                    flags = flags.add(values[names.trailing_zeros() as usize]);
                    names &= names - 1;
                }
                flags
            }
        }
    }
}

#[derive(Debug)]
pub(super) struct Basis {
    ports: ArrayVec<Id, 4>,
    names: Table,
}

impl Columns {
    pub(super) fn fresh() -> Self {
        Self {
            closed: true,
            ..Self::default()
        }
    }

    pub(super) fn interpret(
        &self,
        after: &Successors,
        body: &Table,
        facts: impl Iterator<Item = (Id, Flags)>,
    ) -> Option<Incoming> {
        let mut live = ArrayVec::<(Id, Flags), 4>::new();
        for (i, word) in facts {
            if word == Flags::default() {
                continue;
            }
            if self.closed {
                let known = body.flags(i);
                if known.add(word) == known {
                    continue;
                }
            }
            if let Some((_, w)) = live.iter_mut().find(|(j, _)| *j == i) {
                *w = w.add(word);
            } else {
                live.try_push((i, word)).ok()?;
            }
        }
        if live.is_empty() {
            return Some(Incoming::Empty);
        }

        // Never cache a caller's values or grow a map of observed input
        // combinations. A miss leaves the first basis available to others.
        let basis = self.basis.get_or_init(|| {
            let ports: ArrayVec<_, 4> = live.iter().map(|&(i, _)| i).collect();
            let names = Table::propagate(after, |i| {
                ports
                    .iter()
                    .position(|&j| i == j)
                    .map_or(Flags::default(), |k| Flags(1 << k))
            });
            Arc::new(Basis { ports, names })
        });
        let mut values = [Flags::default(); 4];
        for (i, word) in live {
            let column = basis.ports.iter().position(|&j| i == j)?;
            values[column] = word;
        }
        Some(Incoming::Named(basis.clone(), values))
    }
}
