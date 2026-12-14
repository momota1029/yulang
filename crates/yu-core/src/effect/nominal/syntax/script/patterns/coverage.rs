//! §3b.4, Fresh.ProductCoverage. Only needed if no individual value
//! arm covers the input. A row is a conjunction of scalar tests on
//! paths. Keep alternatives in each column instead of distributing them.
use super::super::super::branch::decision::pattern::{self, Pattern};
use super::super::super::declarations::Scope;
use super::*;
use num_bigint::BigInt;
use rows::Field;
use std::collections::BTreeSet;

type Test = (Vec<Field>, Pattern);

pub(in super::super) fn cover(types: &Scope, site: &Node, arms: &[Node]) -> Check<()> {
    let mut rows = Vec::new();
    for arm in arms {
        let mut row = Vec::new();
        if !collect(types, arm, &mut Vec::new(), &mut row)? {
            continue;
        }
        row.sort_unstable_by(|a, b| a.0.cmp(&b.0));
        if !row.windows(2).any(|w| w[0].0 == w[1].0) {
            rows.push(row);
        }
    }
    if rows.iter().any(Vec::is_empty) {
        return Ok(());
    }
    // Probe regions that select exactly the same remaining tails
    // describe one subproblem, even with many independent disjunctions.
    type Group = Rc<[(usize, usize)]>;
    let mut work = vec![(0..rows.len()).map(|i| (i, 0)).collect::<Group>()];
    let mut seen = std::collections::HashSet::new();
    while let Some(group) = work.pop() {
        if !seen.insert(group.clone()) {
            continue;
        }
        let tails = || group.iter().map(|&(i, j)| &rows[i][j..]);
        let key = tails()
            .map(|r| &r[0].0)
            .min()
            .ok_or_else(|| error(site, Cause::NonExhaustiveCase))?;
        if tails().all(|r| r.len() == 1 && &r[0].0 == key) {
            pattern::cover(site, tails().map(|r| (&r[0].1, false)))?;
            continue;
        }
        let mut bits = false;
        let mut integers = false;
        let mut cuts = BTreeSet::new();
        for row in tails() {
            if &row[0].0 != key {
                continue;
            }
            for atom in &row[0].1.choices {
                match atom {
                    Atom::Bit(_) => bits = true,
                    Atom::Int { lo, hi } => {
                        integers = true;
                        if let Some(n) = lo {
                            cuts.insert(n.clone());
                        }
                        if let Some(n) = hi {
                            cuts.insert(n + 1);
                        }
                    }
                    Atom::Bind(_) => unreachable!(),
                }
            }
        }
        if bits && integers {
            return Err(mismatch(site));
        }
        let mut split = |probe: Probe<'_>| {
            let mut next = Vec::new();
            for (&(i, j), row) in group.iter().zip(tails()) {
                if &row[0].0 != key {
                    next.push((i, j));
                } else if row[0].1.choices.iter().any(|a| probe.hit(a)) {
                    if row.len() == 1 {
                        return;
                    }
                    next.push((i, j + 1));
                }
            }
            work.push(Group::from(next));
        };
        if bits {
            split(Probe::Bit(false));
            split(Probe::Bit(true));
        } else {
            split(Probe::Int(None));
            for cut in &cuts {
                split(Probe::Int(Some(cut)));
            }
        }
    }
    Ok(())
}

enum Probe<'a> {
    Bit(bool),
    Int(Option<&'a BigInt>),
}

impl Probe<'_> {
    fn hit(&self, atom: &Atom) -> bool {
        match (self, atom) {
            (Self::Bit(x), Atom::Bit(y)) => x == y,
            (Self::Int(x), Atom::Int { lo, hi }) => {
                lo.as_ref() <= *x && (hi.is_none() || *x <= hi.as_ref())
            }
            _ => false,
        }
    }
}

fn collect(types: &Scope, pat: &Node, path: &mut Vec<Field>, row: &mut Vec<Test>) -> Check<bool> {
    if let Ok(head) = single(pat) {
        match head.kind() {
            K::ParenthesizedPattern if product::comma(&head) => {
                for (i, child) in head.children().enumerate() {
                    path.push(Field::Index(i));
                    if !collect(types, &child, path, row)? {
                        return Ok(false);
                    }
                    path.pop();
                }
                return Ok(true);
            }
            K::RecordPattern => {
                for field in head.children() {
                    let Some(child) = field.children().find(|n| n.kind() == K::Pattern) else {
                        continue;
                    };
                    let before = row.len();
                    if field.kind() == K::RecordPatternSpreadItem {
                        if !collect(types, &child, path, row)? {
                            return Ok(false);
                        }
                    } else {
                        path.push(Field::Name(identifier(&field)?));
                        if !collect(types, &child, path, row)? {
                            return Ok(false);
                        }
                        path.pop();
                    }
                    // Different defaults can produce different values for
                    // the same absent field. Do not identify those tests.
                    if row.len() != before
                        && field
                            .last_child()
                            .is_some_and(|n| n.kind() == K::OperatorChain)
                    {
                        return Ok(false);
                    }
                }
                return Ok(true);
            }
            _ => {}
        }
    }
    // The matcher already checked bindings and lowered these tests.
    // A disjunction of whole products (or a string rule) is not a
    // column of scalar choices. It cannot certify coverage here.
    let Ok(p) = Pattern::read(types, pat) else {
        return Ok(false);
    };
    if !p.choices.iter().any(|a| matches!(a, Atom::Bind(_))) {
        row.push((path.clone(), p));
    }
    Ok(true)
}
