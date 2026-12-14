//! §3b.3–4. Fresh.ProductCoverage.Matrix. One column per field
//! path, including an independent absence probe for optional fields.
//! Operation arms never participate in this check.
use super::super::super::branch::decision::pattern::{self, Pattern};
use super::*;
use num_bigint::BigInt;
use rows::Field;
use std::collections::{BTreeSet, HashSet};
mod collect;

#[derive(Default)]
pub(in super::super) struct Candidates {
    arms: Vec<(Node, bool)>,
    // Offsets are local to one match. Specialization can supply a
    // record where a field is already known to be absent.
    optional: HashMap<u32, Missing>,
}

impl Candidates {
    pub(in super::super) fn add(&mut self, pat: &Node, optional: Optional, guarded: bool) {
        // A default constrains the input even in a guarded arm.
        // The arm itself cannot discharge a coverage obligation.
        if guarded && optional.is_empty() {
            return;
        }
        self.arms.push((pat.clone(), guarded));
        self.optional.extend(optional);
    }

    // Report the field sites which the open input must supply. A
    // column checked at absence imposes no presence requirement.
    pub(in super::super) fn check(self, d: &Driver<'_>, site: &Node) -> Check<HashSet<u32>> {
        let mut rows = Vec::new();
        let mut missing = HashMap::new();
        for (arm, guarded) in self.arms {
            let mut row = Vec::new();
            if !collect::tests(d, &arm, &mut Vec::new(), &mut row)? {
                continue;
            }
            row.sort_unstable_by(|a, b| a.path.cmp(&b.path));
            if row.windows(2).any(|w| w[0].path == w[1].path) {
                continue;
            }
            for test in &row {
                if let Some(&kind) = test.site.and_then(|i| self.optional.get(&i)) {
                    missing.insert(test.path.clone(), kind);
                }
            }
            if !guarded {
                rows.push(row);
            }
        }
        let mut required = HashSet::new();
        for row in &mut rows {
            row.retain(|test| {
                if missing.contains_key(&test.path) {
                    return true;
                }
                if let Some(i) = test.site {
                    required.insert(i);
                }
                test.pattern.is_some()
            });
        }
        cover(site, &rows, &missing)?;
        Ok(required)
    }
}

struct Test {
    path: Vec<Field>,
    pattern: Option<Pattern>,
    site: Option<u32>,
    absent: bool,
}

type Group = Rc<[(usize, usize)]>;

fn cover(site: &Node, rows: &[Vec<Test>], missing: &HashMap<Vec<Field>, Missing>) -> Check<()> {
    if rows.iter().any(Vec::is_empty) {
        return Ok(());
    }
    let mut work = vec![(0..rows.len()).map(|i| (i, 0)).collect::<Group>()];
    let mut seen = HashSet::new();
    while let Some(group) = work.pop() {
        if !seen.insert(group.clone()) {
            continue;
        }
        let tails = || group.iter().map(|&(i, j)| &rows[i][j..]);
        let key = tails()
            .map(|r| &r[0].path)
            .min()
            .ok_or_else(|| error(site, Cause::NonExhaustiveCase))?;
        let mut split = |probe: Probe<'_>| {
            let mut next = Vec::new();
            for (&(i, j), row) in group.iter().zip(tails()) {
                if &row[0].path != key {
                    next.push((i, j));
                } else if probe.hit(&row[0]) {
                    if row.len() == 1 {
                        return;
                    }
                    next.push((i, j + 1));
                }
            }
            work.push(Group::from(next));
        };
        if let Some(kind) = missing.get(key) {
            split(Probe::Missing);
            if *kind == Missing::Certain {
                continue;
            }
        }
        if tails().all(|r| r.len() == 1 && &r[0].path == key) {
            if !tails().any(|r| r[0].pattern.is_none()) {
                pattern::cover(
                    site,
                    tails().filter_map(|r| r[0].pattern.as_ref().map(|p| (p, false))),
                )?;
            }
            continue;
        }
        let mut bits = false;
        let mut integers = false;
        let mut cuts = BTreeSet::new();
        for row in tails() {
            if &row[0].path != key {
                continue;
            }
            let Some(p) = &row[0].pattern else { continue };
            for atom in &p.choices {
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
    Missing,
    Bit(bool),
    Int(Option<&'a BigInt>),
}

impl Probe<'_> {
    fn hit(&self, test: &Test) -> bool {
        if matches!(self, Self::Missing) {
            return test.absent;
        }
        test.pattern.as_ref().is_none_or(|p| self.accepts(p))
    }

    fn accepts(&self, p: &Pattern) -> bool {
        p.choices.iter().any(|atom| match (self, atom) {
            (Self::Bit(x), Atom::Bit(y)) => x == y,
            (Self::Int(x), Atom::Int { lo, hi }) => {
                lo.as_ref() <= *x && (hi.is_none() || *x <= hi.as_ref())
            }
            _ => false,
        })
    }
}
