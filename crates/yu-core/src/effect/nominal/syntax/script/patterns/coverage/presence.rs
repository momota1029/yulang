//! §3b.4. Track presence obligations until the input rows are solved.
use super::*;

// Record demands under a list projection cannot be discharged by
// making the field mandatory. A later solve may discover that the
// declared element or all producers already supply it.
#[derive(Default)]
pub(in super::super::super) struct Prepared {
    pub(super) rows: Vec<Vec<Test>>,
    pub(super) missing: HashMap<Vec<Field>, Missing>,
    elements: Vec<(u32, Vec<Field>)>,
}

impl Prepared {
    pub(super) fn note(&mut self, test: &Test, site: u32, kind: Missing) {
        if kind == Missing::Inferred {
            self.elements.push((site, test.path.clone()));
        } else {
            self.missing.insert(test.path.clone(), kind);
        }
    }

    pub fn pending(&self) -> bool {
        !self.elements.is_empty()
    }

    pub fn check(&self, site: &Node, required: &HashSet<u32>) -> Check<()> {
        let mut missing = std::borrow::Cow::Borrowed(&self.missing);
        for (field, path) in &self.elements {
            if !required.contains(field) {
                missing
                    .to_mut()
                    .entry(path.clone())
                    .or_insert(Missing::Possible);
            }
        }
        cover(site, &self.rows, &missing)
    }
}

// Visit the fields in every alternative, including tests after a
// nested length check. Presence is keyed by its own source location.
pub(super) fn fields(row: &[Test], visit: &mut impl FnMut(&Test, u32)) {
    for test in row {
        if let Some(site) = test.site {
            visit(test, site);
        }
        if let Some(branches) = &test.alternatives {
            for branch in branches {
                fields(branch, visit);
            }
        }
    }
}

impl Test {
    // Read only the layout of the enclosing product. Length-refuted
    // elements have no run-time field or tag evidence.
    pub(super) fn present_in(&self, mut input: &Data) -> bool {
        for part in &self.path {
            let next = match (input, part) {
                (Data::Tuple(items), Field::Index(i)) => items.get(*i),
                (Data::Record(_, fields), Field::Name(name)) => fields.get(name),
                _ => None,
            };
            let Some(value) = next else { return false };
            input = value;
        }
        !matches!(input, Data::Optional(_) | Data::Never(_))
    }

    pub(super) fn in_list(&self) -> bool {
        self.path
            .iter()
            .any(|x| matches!(x, Field::Front(_) | Field::Back(_)))
    }
}
