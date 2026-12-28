//! §3b.3–4. Fresh.ProductCoverage.Matrix. One column per field
//! path, including an independent absence probe for optional fields.
//! Each operation arm is checked separately on its declared packet.
use super::super::super::branch::decision::pattern::{self, Pattern};
use super::*;
use num_bigint::BigInt;
use std::collections::HashSet;
mod builder;
mod collect;
mod sweep;

// Coverage paths also distinguish a nominal tag from its payload.
// Inspect the discriminator before any constructor-specific fields.
#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
enum Field {
    Length,
    Front(usize),
    Back(usize),
    Index(usize),
    Name(String),
    Tag(usize),
    Error(u64),
    Payload(usize),
}

#[derive(Default)]
pub(in super::super) struct Candidates {
    arms: Vec<(Node, bool)>,
    known_tags: bool,
    case_payload_annotations: bool,
    scalar_tuple_choices: bool,
    // Offsets are local to one match. Specialization can supply a
    // record where a field is already known to be absent.
    optional: HashMap<u32, Missing>,
}

impl Candidates {
    pub(in super::super) fn value_arms(case_payload_annotations: bool) -> Self {
        Self {
            case_payload_annotations,
            scalar_tuple_choices: case_payload_annotations,
            ..Self::default()
        }
    }

    // match_pattern has already discarded every arm with a different
    // tag. Each surviving column is now checked on its payload only.
    pub(in super::super) fn matching_tags() -> Self {
        Self {
            known_tags: true,
            ..Self::default()
        }
    }

    pub(in super::super) fn caller_case(tuple_subject: bool) -> Self {
        Self {
            scalar_tuple_choices: tuple_subject,
            ..Self::matching_tags()
        }
    }

    pub(in super::super) fn add(&mut self, pat: &Node, optional: Optional, guarded: bool) {
        // A default constrains the input even in a guarded arm.
        // The arm itself cannot discharge a coverage obligation.
        if guarded && optional.is_empty() {
            return;
        }
        self.arms.push((pat.clone(), guarded));
        self.optional.extend(optional);
    }

    // A concrete input or declared packet already has its own shape.
    pub(in super::super) fn check(self, d: &Driver<'_>, site: &Node) -> Check<()> {
        let arms = self.arms.len();
        self.infer(d, site, arms).map(drop)
    }

    // Fresh.ProductCoverage.Presence.counted. Count every arm,
    // including guarded arms and wildcards with no column of their
    // own. Only unguarded arms contribute to the coverage proof.
    pub(in super::super) fn infer(
        self,
        d: &Driver<'_>,
        site: &Node,
        arms: usize,
    ) -> Check<HashSet<u32>> {
        let mut rows = Vec::new();
        let mut missing = HashMap::new();
        let mut mentions = HashMap::new();
        for (arm, guarded) in self.arms {
            let mut row = Vec::new();
            if !collect::tests(
                d,
                &arm,
                &mut Vec::new(),
                &mut row,
                self.case_payload_annotations,
            )? {
                if self.scalar_tuple_choices
                    && !guarded
                    && let Some(alternatives) = collect::tuple_choice(d, &arm)?
                {
                    // Alternatives are rows of the same source arm,
                    // not additional arms for inferring field presence.
                    rows.extend(alternatives);
                }
                continue;
            }
            if self.known_tags {
                row.retain(|test| {
                    !matches!(test.path.last(), Some(Field::Tag(_) | Field::Error(_)))
                });
            }
            row.sort_unstable_by(|a, b| a.path.cmp(&b.path));
            if row.windows(2).any(|w| w[0].path == w[1].path) {
                continue;
            }
            for test in &row {
                if let Some(&kind) = test.site.and_then(|i| self.optional.get(&i)) {
                    if kind == Missing::Inferred {
                        if let Some(count) = mentions.get_mut(&test.path) {
                            *count += 1;
                        } else {
                            mentions.insert(test.path.clone(), 1usize);
                        }
                    } else {
                        missing.insert(test.path.clone(), kind);
                    }
                }
            }
            if !guarded {
                rows.push(row);
            }
        }
        for (path, count) in mentions {
            if count < arms {
                missing.entry(path).or_insert(Missing::Possible);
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

// §3b.4. One matrix row per unguarded alternative. Test length
// first. Disjoint front/back keys cannot equate two distinct items
// at larger lengths. Rows outside a length interval never inspect
// the elements there (ListCases.projected_coverage).
pub(in super::super::super) fn list_complete(
    d: &Driver<'_>,
    site: &Node,
    plans: &[(Plan, Option<Optional>)],
    required: &HashSet<u32>,
    fixed: impl Iterator<Item = usize>,
    open: Option<usize>,
) -> bool {
    let mut rows: Vec<_> = fixed
        .map(|width| vec![collect::length(&mut Vec::new(), width, false)])
        .collect();
    if let Some(width) = open {
        rows.push(vec![collect::length(&mut Vec::new(), width, true)]);
    }
    let mut missing = HashMap::new();
    for (plan, optional) in plans {
        let mut row = Vec::new();
        if !matches!(collect::list(d, plan, &mut Vec::new(), &mut row), Ok(true)) {
            continue;
        }
        row.sort_unstable_by(|a, b| a.path.cmp(&b.path));
        if row.windows(2).any(|w| w[0].path == w[1].path) {
            continue;
        }
        // Length coverage alone does not prove a field exists. Test
        // absence unless the matched value supplies the field.
        if let Some(optional) = optional {
            let optional: HashMap<_, _> = optional.iter().copied().collect();
            for test in &row {
                if let Some(i) = test.site
                    && !required.contains(&i)
                    && let Some(&kind) = optional.get(&i)
                {
                    missing.insert(test.path.clone(), kind);
                }
            }
        } else if row.iter().any(|t| t.site.is_some()) {
            continue;
        }
        rows.push(row);
    }
    cover(site, &rows, &missing).is_ok()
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
                    // A default replaces the entire subtree. Only
                    // siblings after that subtree still read the input.
                    let used = if matches!(probe, Probe::Missing) {
                        row.partition_point(|t| t.path.starts_with(key))
                    } else {
                        1
                    };
                    if row.len() == used {
                        return;
                    }
                    next.push((i, j + used));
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
        for row in tails() {
            if &row[0].path != key {
                continue;
            }
            let Some(p) = &row[0].pattern else { continue };
            for atom in &p.choices {
                match atom {
                    Atom::Bit(_) => bits = true,
                    Atom::Int { .. } => integers = true,
                    Atom::Bind(_) => unreachable!(),
                }
            }
        }
        if bits && integers {
            return Err(mismatch(site));
        }
        if integers {
            sweep::split(rows, &group, key, &mut work);
        } else {
            // A presence-only column has just one present region.
            split(Probe::Bit(false));
            if bits {
                split(Probe::Bit(true));
            }
        }
    }
    Ok(())
}

enum Probe<'a> {
    Missing,
    Bit(bool),
    Int(&'a BigInt),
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
                lo.as_ref().is_none_or(|l| l <= *x) && hi.as_ref().is_none_or(|h| *x <= h)
            }
            _ => false,
        })
    }
}
