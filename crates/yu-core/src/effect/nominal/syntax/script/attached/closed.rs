//! Supply the same evidence resolver with closed receiver layouts.
//! Check repeated occurrences even for a method that ignores a premise.
use super::*;
use evidence::{Found, InputKey, Inputs, ValueOf::Input, agree, resolve};

impl<'a> Inputs<&'a Data> for Catalog {
    fn identity(&self, input: &Data) -> usize {
        std::ptr::from_ref(input) as usize
    }
    fn nominal(&self, input: &Data) -> Option<(usize, usize)> {
        let Data::Record(Some(owner), _) = input else {
            return None;
        };
        let layout = self.layouts.get(owner)?;
        Some((layout.id, layout.arity))
    }
    fn lookup(
        &self,
        input: &Data,
        role: u64,
        key: InputKey,
    ) -> Result<Found<'_, &'a Data>, Selection> {
        let Data::Record(Some(owner), _) = input else {
            let base = input.upper_tag().ok_or(Selection::Missing)?;
            return self
                .scalar_methods
                .dictionary(base, role, key)
                .map(Found::Rule);
        };
        Ok(Found::Rule(
            self.layouts
                .get(owner)
                .ok_or(Selection::Missing)?
                .dictionary(role, key)?,
        ))
    }
    fn representatives(
        &self,
        input: &'a Data,
        index: usize,
        mut link: impl FnMut(&'a Data, &'a Data) -> Result<(), Selection>,
    ) -> Result<&'a Data, Selection> {
        let Data::Record(Some(owner), fields) = input else {
            return Err(Selection::Missing);
        };
        let layout = self.layouts.get(owner).ok_or(Selection::Missing)?;
        let mut values = layout
            .parameters
            .get(index)
            .ok_or(Selection::Open)?
            .iter()
            .map(|name| fields.get(name).ok_or(Selection::Open));
        let first = values.next().ok_or(Selection::Open)??;
        for other in values {
            link(first, other?)?;
        }
        Ok(first)
    }
    fn parameter(&self, input: &'a Data, index: usize) -> Result<&'a Data, Selection> {
        self.representatives(input, index, |a, b| agree(self, Input(a), Input(b)))
    }
    fn premise(&self, input: &'a Data, need: &Need, key: InputKey) -> Result<&'a Data, Selection> {
        if matches!(key, InputKey::Rigid(_)) {
            return Err(Selection::Open);
        };
        self.representatives(input, need.param, |a, b| {
            self.same_implementation(a, b, need, key)
        })
    }
    fn atom(&self, input: &Data) -> Result<Base, Selection> {
        input.upper_tag().ok_or(Selection::Conflict)
    }
}

impl Catalog {
    // Every field representing a required type parameter must select
    // the same evidence. Compare only the nominal heads consumed by
    // the premises and their projected types, never field values.
    fn same_implementation(
        &self,
        left: &Data,
        right: &Data,
        need: &Need,
        key: InputKey,
    ) -> Result<(), Selection> {
        let mut pairs = vec![(left, right, need, key)];
        let mut seen = HashSet::new();
        while let Some((a, b, need, key)) = pairs.pop() {
            let (Data::Record(Some(x), av), Data::Record(Some(y), bv)) = (a, b) else {
                if key == InputKey::Unary && self.atom(a)? == self.atom(b)? {
                    continue;
                }
                return Err(Selection::Conflict);
            };
            if x != y {
                return Err(Selection::Conflict);
            }
            if Rc::ptr_eq(av, bv)
                || !seen.insert((Rc::as_ptr(av), Rc::as_ptr(bv), need.role.id, key))
            {
                continue;
            }
            let layout = self.layouts.get(x).ok_or(Selection::Missing)?;
            let rule = layout.dictionary(need.role.id, key)?;
            for (field, column) in layout.fields.as_ref().ok_or(Selection::Open)? {
                let Column::Parameter(i) = *column else {
                    continue;
                };
                let l = av.get(field).ok_or(Selection::Open)?;
                let r = bv.get(field).ok_or(Selection::Open)?;
                if rule.output == Some(Output::Direct(*column)) {
                    agree(self, Input(l), Input(r))?;
                }
                for n in rule.needs.iter().filter(|n| n.param == i) {
                    let child_key = match n.key {
                        PremiseKey::Unary => InputKey::Unary,
                        PremiseKey::Fixed(b) => InputKey::Fixed(b),
                        PremiseKey::Nominal(id) => InputKey::Nominal(id),
                        PremiseKey::Parameter(j) => {
                            let key = self.atom(self.parameter(a, j)?)?;
                            if key != self.atom(self.parameter(b, j)?)? {
                                return Err(Selection::Conflict);
                            }
                            InputKey::Fixed(key)
                        }
                    };
                    pairs.push((l, r, n, child_key));
                }
            }
        }
        Ok(())
    }
    pub(super) fn answer<'a>(
        &self,
        value: &'a Data,
        role: u64,
        key: InputKey,
        method: &str,
        site: &Node,
    ) -> Check<evidence::Answer<&'a Data>> {
        resolve(self, value, role, key, |v| {
            self.atom(v).map(InputKey::Fixed)
        })
        .map_err(|issue| match issue {
            Selection::Missing => error(site, Cause::Unknown(method.into())),
            Selection::Ambiguous => error(site, Cause::Ambiguous(method.into())),
            Selection::Conflict => mismatch(site),
            Selection::Open => unsupported(site),
        })
    }
}
