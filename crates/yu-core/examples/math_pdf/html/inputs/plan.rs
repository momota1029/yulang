//! Join all the substitutions in one indivisible layout cell. Follow an
//! actual read in one substitution, then supply its answer to every other
//! substitution. No product with the rest of the document is constructed.
use serde::Deserialize;
use std::collections::HashMap;
use yu_core::typeset::html::inputs::{Axis, Choice, Controls, Slot};

pub(in super::super) const OPEN: &str = "<yu-choices>";
const CLOSE: &str = "</yu-choices>";
const MAX_LEAVES: usize = 65_536;
const MAX_BYTES: usize = 64 << 20;

pub(super) struct Variants {
    pub content: Vec<String>,
    pub slot: Option<usize>,
    pub initial: usize,
}

impl Variants {
    pub fn prepare(controls: &mut Controls, mut text: &str) -> Result<Self, String> {
        let mut terms = Vec::new();
        while let Some((before, tail)) = text.split_once(OPEN) {
            let (json, rest) = tail.split_once(CLOSE).ok_or("unclosed paper choices")?;
            let raw: Request =
                serde_json::from_str(json).map_err(|e| format!("invalid paper choices: {e}"))?;
            terms.push(Term::Literal(before.to_owned()));
            terms.push(raw.register(&mut controls.axes)?);
            text = rest;
        }
        terms.push(Term::Literal(text.to_owned()));
        let mut join = Join {
            axes: &controls.axes,
            terms,
            known: vec![None; controls.axes.len()],
            unique: HashMap::new(),
            leaves: 0,
            bytes: 0,
        };
        let choice = join.compile()?;
        let initial = choice
            .select(|i| controls.axes[i].initial)
            .ok_or("initial paper value has no rendering")?;
        let mut content = vec![String::new(); join.unique.len()];
        for (s, i) in join.unique {
            content[i] = s;
        }
        let slot = (content.len() > 1).then(|| {
            let i = controls.slots.len();
            controls.slots.push(Slot {
                choice,
                variants: vec![None; content.len()],
            });
            i
        });
        Ok(Self {
            content,
            slot,
            initial,
        })
    }
}

// JSON emitted by std::mark::inputs. Each read carries the chain from
// its first ancestor to itself, even when only the last value is read.
#[derive(Deserialize)]
#[serde(untagged)]
enum Request {
    Literal(String),
    Read(Vec<Declaration>, i32, Vec<Request>),
}
#[derive(Deserialize)]
struct Declaration(String, String, i32, i32, i32);

impl Request {
    fn register(self, axes: &mut Vec<Axis>) -> Result<Term, String> {
        let (chain, lo, branches) = match self {
            Self::Read(chain, lo, branches) => (chain, lo, branches),
            Self::Literal(s) => {
                if s.contains(OPEN) || s.contains(CLOSE) {
                    return Err(
                        "nested paper fragments must share a single formula or layer".into(),
                    );
                }
                return Ok(Term::Literal(s));
            }
        };
        let mut parent = None;
        for Declaration(key, label, low, high, initial) in chain {
            if !key.starts_with(|c: char| c.is_ascii_alphabetic())
                || !key
                    .bytes()
                    .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'-' | b'_'))
                || label.trim().is_empty()
                || label.chars().any(char::is_control)
                || !(low..=high).contains(&initial)
                || parent.is_some_and(|p: usize| {
                    low > axes[p].low || high != axes[p].high || initial > axes[p].initial
                })
            {
                return Err(format!("invalid paper input {key:?}"));
            }
            let axis = Axis {
                key,
                label,
                low,
                high,
                initial,
                parent,
            };
            parent = Some(
                if let Some(i) = axes.iter().position(|a| a.key == axis.key) {
                    if axes[i] != axis {
                        return Err(format!(
                            "conflicting declarations of paper input {:?}",
                            axis.key
                        ));
                    }
                    i
                } else {
                    if axes.len() >= 32 {
                        return Err("too many paper inputs (maximum 32)".into());
                    }
                    axes.push(axis);
                    axes.len() - 1
                },
            );
        }
        let i = parent.ok_or("missing paper input declaration")?;
        if branches.is_empty()
            || branches.len() > MAX_LEAVES
            || lo < axes[i].low
            || i64::from(lo) + branches.len() as i64 - 1 > i64::from(axes[i].high)
        {
            return Err(format!(
                "invalid branches for paper input {:?}",
                axes[i].key
            ));
        }
        let children = branches
            .into_iter()
            .map(|child| child.register(axes))
            .collect::<Result<Vec<_>, _>>()?;
        Ok(Term::Read(i, lo, children))
    }
}

enum Term {
    Literal(String),
    Read(usize, i32, Vec<Term>),
}

impl Term {
    fn resolve(&self, known: &[Option<i32>]) -> Result<&str, usize> {
        let mut term = self;
        loop {
            match term {
                Self::Literal(s) => return Ok(s),
                Self::Read(i, lo, branches) => {
                    let n = known[*i].ok_or(*i)?;
                    term = n
                        .checked_sub(*lo)
                        .and_then(|j| branches.get(j as usize))
                        .ok_or(*i)?;
                }
            }
        }
    }
}

struct Join<'a> {
    axes: &'a [Axis],
    terms: Vec<Term>,
    known: Vec<Option<i32>>,
    unique: HashMap<String, usize>,
    leaves: usize,
    bytes: usize,
}

impl Join<'_> {
    fn compile(&mut self) -> Result<Choice, String> {
        let pieces = self
            .terms
            .iter()
            .map(|t| t.resolve(&self.known))
            .collect::<Result<Vec<_>, _>>();
        match pieces {
            Err(i) => {
                let axis = &self.axes[i];
                if self.known[i].is_some() {
                    return Err(format!(
                        "missing legal value for paper input {:?}",
                        axis.key
                    ));
                }
                let (lo, hi) = self.bounds(i);
                if lo > hi || i64::from(hi) - i64::from(lo) >= MAX_LEAVES as i64 {
                    return Err(format!("invalid paper range for {:?}", axis.key));
                }
                let mut branches = Vec::new();
                for n in lo..=hi {
                    self.known[i] = Some(n);
                    branches.push(self.compile()?);
                }
                self.known[i] = None;
                Ok(Choice::Read(i, lo, branches))
            }
            Ok(pieces) => {
                self.leaves += 1;
                self.bytes += pieces.iter().map(|s| s.len()).sum::<usize>();
                if self.leaves > MAX_LEAVES || self.bytes > MAX_BYTES {
                    return Err("too many combinations in a single formula or drawing layer".into());
                }
                let next = self.unique.len();
                Ok(Choice::Leaf(
                    *self.unique.entry(pieces.concat()).or_insert(next),
                ))
            }
        }
    }

    // The declarations form a forest of inequalities child <= parent.
    // Intersect exactly the bounds implied by the values already chosen.
    fn bounds(&self, i: usize) -> (i32, i32) {
        let ancestor = |a, mut b: usize| {
            while let Some(p) = self.axes[b].parent {
                if p == a {
                    return true;
                }
                b = p;
            }
            false
        };
        let (mut lo, mut hi) = (self.axes[i].low, self.axes[i].high);
        for (j, n) in self.known.iter().enumerate() {
            if let Some(n) = *n {
                if ancestor(i, j) {
                    lo = lo.max(n);
                }
                if ancestor(j, i) {
                    hi = hi.min(n);
                }
            }
        }
        (lo, hi)
    }
}

#[cfg(test)]
mod tests;
