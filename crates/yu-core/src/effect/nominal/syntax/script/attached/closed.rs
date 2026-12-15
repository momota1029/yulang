//! Supply the same evidence resolver with closed receiver layouts.
//! Check repeated occurrences even for a method that ignores a premise.
use super::*;
use evidence::{Found, Inputs, resolve};

impl<'a> Inputs<&'a Data> for Catalog {
    fn identity(&self, input: &Data) -> usize {
        std::ptr::from_ref(input) as usize
    }
    fn lookup(&self, input: &Data, role: u64, key: Base) -> Result<Found<'_, &'a Data>, Selection> {
        let Data::Record(Some(owner), _) = input else {
            return Err(Selection::Missing);
        };
        Ok(Found::Rule(
            self.layouts
                .get(owner)
                .ok_or(Selection::Missing)?
                .dictionary(role, key)?,
        ))
    }
    fn parameter(&self, input: &'a Data, index: usize) -> Result<&'a Data, Selection> {
        let Data::Record(Some(owner), fields) = input else {
            return Err(Selection::Missing);
        };
        let layout = self.layouts.get(owner).ok_or(Selection::Missing)?;
        let columns = layout.fields.as_ref().ok_or(Selection::Open)?;
        let (name, _) = columns
            .iter()
            .find(|(_, c)| *c == Column::Parameter(index))
            .ok_or(Selection::Open)?;
        fields.get(name).ok_or(Selection::Open)
    }
    fn premise(&self, input: &'a Data, need: &Need) -> Result<&'a Data, Selection> {
        let Data::Record(Some(owner), fields) = input else {
            return Err(Selection::Missing);
        };
        let layout = self.layouts.get(owner).ok_or(Selection::Missing)?;
        let mut values = layout
            .fields
            .as_ref()
            .ok_or(Selection::Open)?
            .iter()
            .filter(|(_, c)| *c == Column::Parameter(need.param))
            .map(|(name, _)| fields.get(name).ok_or(Selection::Open));
        let first = values.next().ok_or(Selection::Open)??;
        for other in values {
            self.same_implementation(first, other?, need)?;
        }
        Ok(first)
    }
    fn atom(&self, input: &Data) -> Result<Base, Selection> {
        match input {
            Data::Scalar(b, _) => Ok(*b),
            _ => Err(Selection::Conflict),
        }
    }
}

impl Catalog {
    // Every field representing a required type parameter must select
    // the same evidence. Compare only the nominal heads consumed by
    // the premises and concrete output equations, never field values.
    fn same_implementation(&self, left: &Data, right: &Data, need: &Need) -> Result<(), Selection> {
        let mut pairs = vec![(left, right, need, need.expected)];
        let mut seen = HashSet::new();
        while let Some((a, b, need, expected)) = pairs.pop() {
            let (Data::Record(Some(x), av), Data::Record(Some(y), bv)) = (a, b) else {
                return Err(Selection::Conflict);
            };
            if x != y {
                return Err(Selection::Conflict);
            }
            if Rc::ptr_eq(av, bv)
                || !seen.insert((
                    Rc::as_ptr(av),
                    Rc::as_ptr(bv),
                    need.role.id,
                    need.key,
                    expected,
                ))
            {
                continue;
            }
            let layout = self.layouts.get(x).ok_or(Selection::Missing)?;
            let rule = layout.dictionary(need.role.id, need.key)?;
            for (field, column) in layout.fields.as_ref().ok_or(Selection::Open)? {
                let Column::Parameter(i) = *column else {
                    continue;
                };
                let l = av.get(field).ok_or(Selection::Open)?;
                let r = bv.get(field).ok_or(Selection::Open)?;
                if let Some(t) = expected
                    && rule.output == Output::Direct(*column)
                    && (self.atom(l)? != t || self.atom(r)? != t)
                {
                    return Err(Selection::Conflict);
                }
                for (j, n) in rule.needs.iter().enumerate().filter(|(_, n)| n.param == i) {
                    let target = if rule.output == Output::Child(j) {
                        expected.or(n.expected)
                    } else {
                        n.expected
                    };
                    pairs.push((l, r, n, target));
                }
            }
        }
        Ok(())
    }
    pub(super) fn height(
        &self,
        value: &Data,
        role: u64,
        base: Base,
        method: &str,
        site: &Node,
    ) -> Check<usize> {
        resolve(self, value, role, base)
            .map(|a| a.height)
            .map_err(|issue| match issue {
                Selection::Missing => error(site, Cause::Unknown(method.into())),
                Selection::Ambiguous => error(site, Cause::Ambiguous(method.into())),
                Selection::Conflict => mismatch(site),
                Selection::Open => unsupported(site),
            })
    }
}
