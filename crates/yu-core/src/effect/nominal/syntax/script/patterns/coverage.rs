//! §3b.3–4. Fresh.ProductCoverage.Matrix. One column per field
//! path, including an independent absence probe for optional fields.
//! Each operation arm is checked separately on its declared packet.
use super::super::super::branch::decision::pattern::{self, Pattern};
use super::*;
use num_bigint::BigInt;
use std::collections::HashSet;
mod builder;
mod collect;
mod matrix;
mod presence;
mod sweep;
use matrix::Matrix;
pub(in super::super) use presence::Prepared;
use presence::fields;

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

enum Arm<'a> {
    Unguarded,
    Guarded,
    SkippedLength(&'a Data),
}

#[derive(Default)]
pub(in super::super) struct Candidates<'a> {
    arms: Vec<(Node, Arm<'a>)>,
    known_tags: bool,
    case_payload_annotations: bool,
    scalar_tuple_choices: bool,
    // Offsets are local to one match. Specialization can supply a
    // record where a field is already known to be absent.
    optional: HashMap<u32, Missing>,
}

impl<'a> Candidates<'a> {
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
        self.arms.push((
            pat.clone(),
            if guarded {
                Arm::Guarded
            } else {
                Arm::Unguarded
            },
        ));
        self.optional.extend(optional);
    }

    // We cannot project an item out of a polymorphic empty list. Keep
    // the syntax for coverage without emitting either a read or a body.
    pub(super) fn skipped_length(&mut self, pat: &Node, input: &'a Data, optional: Optional) {
        self.arms.push((pat.clone(), Arm::SkippedLength(input)));
        self.optional.extend(optional);
    }

    // A concrete input or declared packet already has its own shape.
    pub(in super::super) fn check(self, d: &Driver<'_>, site: &Node) -> Check<()> {
        let arms = self.arms.len();
        self.prepare(d, arms)?.1.check(site, &HashSet::new())
    }

    // §3b.4. Count every arm, including guarded arms and wildcards
    // with no column of their own. Only unguarded arms give coverage.
    pub(in super::super) fn prepare(
        self,
        d: &Driver<'_>,
        arms: usize,
    ) -> Check<(HashSet<u32>, Prepared)> {
        let mut proof = Prepared::default();
        let mut mentions = HashMap::new();
        for (arm, kind) in self.arms {
            let guarded = matches!(kind, Arm::Guarded);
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
                    proof.rows.extend(alternatives);
                }
                continue;
            }
            if self.known_tags && !matches!(kind, Arm::SkippedLength(_)) {
                row.retain(|test| {
                    !matches!(test.path.last(), Some(Field::Tag(_) | Field::Error(_)))
                });
            }
            row.sort_unstable_by(|a, b| a.path.cmp(&b.path));
            if row.windows(2).any(|w| w[0].path == w[1].path) {
                continue;
            }
            fields(&row, &mut |test, site| {
                if let Some(&kind) = self.optional.get(&site) {
                    if kind == Missing::Inferred && !test.in_list() {
                        *mentions.entry(test.path.clone()).or_insert(0usize) += 1;
                    } else {
                        proof.note(test, site, kind);
                    }
                } else if let Arm::SkippedLength(input) = kind
                    && !test.present_in(input)
                {
                    // Specialization never inspected these fields. A
                    // skipped projection cannot require them to exist.
                    proof
                        .missing
                        .entry(test.path.clone())
                        .or_insert(Missing::Possible);
                }
            });
            if !guarded {
                proof.rows.push(row);
            }
        }
        for (path, count) in mentions {
            if count < arms {
                proof.missing.entry(path).or_insert(Missing::Possible);
            }
        }
        let mut required = HashSet::new();
        for row in &mut proof.rows {
            row.retain(|test| {
                if proof.missing.contains_key(&test.path) || test.site.is_some() && test.in_list() {
                    return true;
                }
                if let Some(i) = test.site {
                    required.insert(i);
                }
                test.pattern.is_some() || test.alternatives.is_some()
            });
        }
        Ok((required, proof))
    }
}

// §3b.4. One matrix row per unguarded alternative. Test length
// first. Disjoint front/back keys cannot equate two distinct items
// at larger lengths. Rows outside a length interval never inspect
// the elements there (ListCases.projected_coverage).
pub(in super::super::super) fn list_matrix(
    d: &Driver<'_>,
    plans: &[(Plan, Option<Optional>)],
    fixed: impl Iterator<Item = usize>,
    open: Option<usize>,
) -> Prepared {
    let mut rows: Vec<_> = fixed
        .map(|width| vec![collect::length(&mut Vec::new(), width, false)])
        .collect();
    if let Some(width) = open {
        rows.push(vec![collect::length(&mut Vec::new(), width, true)]);
    }
    let mut proof = Prepared::default();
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
            fields(&row, &mut |test, site| {
                if let Some(&kind) = optional.get(&site) {
                    proof.note(test, site, kind);
                }
            });
        } else {
            let mut needs_field = false;
            fields(&row, &mut |_, _| needs_field = true);
            if needs_field {
                continue;
            }
        }
        rows.push(row);
    }
    proof.rows = rows;
    proof
}

struct Test {
    path: Vec<Field>,
    pattern: Option<Pattern>,
    site: Option<u32>,
    absent: bool,
    alternatives: Option<Box<[Vec<Test>]>>,
}

type Group = Rc<[(usize, usize)]>;

fn cover(site: &Node, rows: &[Vec<Test>], missing: &HashMap<Vec<Field>, Missing>) -> Check<()> {
    if rows.iter().any(Vec::is_empty) {
        return Ok(());
    }
    let mut work = vec![(0..rows.len()).map(|i| (i, 0)).collect::<Group>()];
    let matrix = Matrix::new(rows);
    let mut seen = HashSet::new();
    while let Some(group) = work.pop() {
        let group = matrix.expand(group);
        if !seen.insert(group.clone()) {
            continue;
        }
        let tails = || group.iter().map(|&(i, j)| &matrix.rows[i][j..]);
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
                    let Some(rest) = matrix.next(i, j + used) else {
                        return;
                    };
                    next.push(rest);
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
        if group
            .iter()
            .all(|&(i, j)| matrix.next(i, j + 1).is_none() && &matrix.rows[i][j].path == key)
        {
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
            sweep::split(&matrix, &group, key, &mut work);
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
