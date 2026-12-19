//! The open body assumes exactly the premises of the implementation.
//! A rigid parameter can flow through field selection and ordinary aliases.
//! A joined receiver with another independent source cannot use its evidence.
use super::*;
use attached::{
    Need, PremiseKey, Row, Selection, Upper,
    evidence::{Answer, Found, InputKey, Inputs, ValueOf},
};

#[cfg(test)]
mod observations;
mod outputs;
mod wave;
pub(super) use wave::Wave;

#[derive(Clone, Default)]
pub(super) struct Assumptions {
    inputs: Vec<(Id, u64, InputKey, Answer<Id>)>,
    rows: Vec<(Id, usize, usize)>,
    // Only open dictionary bodies can have varying numeric sources.
    pub(super) alternatives: Vec<Option<Bound>>,
    // Keep the declaration separate from the optimized endpoint table.
    #[cfg(test)]
    premises: std::collections::HashMap<Id, Base>,
    limits: std::collections::HashMap<(usize, usize), Limit>,
    // Even a solved nominal projection may acquire further premises
    // from the other members of its dictionary.
    pub(super) selected: Vec<(Id, u64, InputKey)>,
}

#[derive(Clone)]
struct Limit {
    ops: std::sync::Arc<[Operation]>,
    projected: bool,
}

impl Graph {
    pub(in super::super) fn probe_premises(&mut self) {
        // Missing evidence may observe a rigid parameter only
        // during collection. The final check always uses assume.
        self.probing = true;
    }

    pub(in super::super) fn inferred_premises(
        &self,
        params: &[Id],
        body: &attached::Body,
        dependencies: &mut Vec<attached::Dependency>,
    ) -> Check<Vec<Need>> {
        let mut result = Vec::new();
        let open = self.elements.iter().map(|d| d.2).collect::<HashSet<_>>();
        let param = |id| {
            params
                .iter()
                .position(|&p| p == id)
                .ok_or_else(|| mismatch(&body.expr))
        };
        let mut nested = |source, role, key| {
            let Some((id, arity)) = self.nominal(source) else {
                return;
            };
            let arguments = (0..arity)
                .map(|i| {
                    let arg = self.parameter(source, i).ok()?;
                    match self.input_key(arg, &open).ok()? {
                        InputKey::Unary | InputKey::ListField(..) => None,
                        InputKey::Fixed(b) => Some(PremiseKey::Fixed(b)),
                        InputKey::Nominal(id) => Some(PremiseKey::Nominal(id)),
                        InputKey::Rigid(id) => Some(PremiseKey::Parameter(param(id).ok()?)),
                    }
                })
                .collect();
            dependencies.push(attached::Dependency {
                id,
                key: (role, key),
                arguments,
            });
        };
        for &(source, role, key) in &self.assumed.selected {
            nested(source, role, key);
        }
        for &(source, ref selector, item) in &self.elements {
            let Some(selector) = selector else {
                continue;
            };
            let Some(role) = &selector.declaration else {
                continue;
            };
            let key = if selector.unary().is_some() {
                Ok(InputKey::Unary)
            } else {
                self.input_key(selector.port, &open)
            };
            let Ok(InputKey::Rigid(id)) = self.input_key(source, &open) else {
                if let Ok(key @ (InputKey::Unary | InputKey::Fixed(_) | InputKey::Nominal(_))) = key
                {
                    nested(source, role.id, key);
                }
                continue;
            };
            let receiver = param(id)?;
            let key = match key {
                Ok(InputKey::Unary) => PremiseKey::Unary,
                Ok(InputKey::Fixed(b)) => PremiseKey::Fixed(b),
                Ok(InputKey::Nominal(id)) => PremiseKey::Nominal(id),
                Ok(InputKey::Rigid(i)) if i != id => PremiseKey::Parameter(param(i)?),
                _ => return Err(mismatch(&body.expr)),
            };
            // A direct parameter and at most one other, distinct
            // parameter strictly decrease the nominal head (§6.3).
            let upper = if let Some((id, 0)) = self.nominal(item) {
                Some(Upper::Nominal(id))
            } else {
                self.ports[item]
                    .upper
                    .map(|b| {
                        b.scalars
                            .sole_atom()
                            .filter(|_| !b.unit && !b.range)
                            .ok_or_else(|| mismatch(&body.expr))
                    })
                    .transpose()?
                    .map(Upper::Scalar)
            };
            let mut row_upper = vec![None; role.rows.len()];
            for &(slot, _) in &selector.rows {
                if body.projected.is_empty() {
                    row_upper[slot] = Some(body.declared.clone());
                }
            }
            result.push(Need {
                param: receiver,
                role: role.clone(),
                key,
                upper,
                row_upper,
                group: result.len(),
                rows: Vec::new(),
            });
        }
        Ok(result)
    }

    pub(in super::super) fn assume(
        &mut self,
        params: &[Id],
        body: &attached::Body,
        boundary: Id,
    ) -> Option<Vec<Id>> {
        let needs = &body.needs;
        let mut outputs = Vec::new();
        for (j, need) in needs.iter().enumerate() {
            let output = if need.group < j {
                outputs[need.group]
            } else {
                match need.upper {
                    Some(Upper::Nominal(id)) => self.nominal_output(id, true)?,
                    Some(Upper::Scalar(b)) if body.output != attached::Output::Child(j) => {
                        // AssociatedBounds. A fresh, shared port carries the
                        // cap for covariant uses. Do not treat this producer
                        // as a known key, even through unannotated aliases.
                        let id = self.literal(Bound::scalar(b));
                        #[cfg(test)]
                        self.assumed.premises.insert(id, b);
                        if let Some(least) = outputs::alternative(b) {
                            self.assumed.alternatives.resize(id + 1, None);
                            self.assumed.alternatives[id] = Some(least);
                        }
                        id
                    }
                    _ => self.rigid(boundary),
                }
            };
            outputs.push(output);
            if self.probing {
                // Collect missing columns even when the input tuple
                // is already named in a partial where clause.
                continue;
            }
            // A bound can be used to check inclusion. Keep the
            // original representative for all equality constraints,
            // even through another dictionary's projected output.
            for (k, row) in need.rows.iter().enumerate() {
                if let Row::Child(i, l) = row
                    && (*i, *l) == (j, k)
                    && let Some(ops) = &need.row_upper[k]
                {
                    self.assumed.limits.insert(
                        (j, k),
                        Limit {
                            ops: ops.clone(),
                            projected: body.projected.contains(&(j, k)),
                        },
                    );
                }
            }
            self.assumed.inputs.push((
                params[need.param],
                need.role.id,
                match need.key {
                    PremiseKey::Parameter(i) => InputKey::Rigid(params[i]),
                    PremiseKey::Unary => InputKey::Unary,
                    PremiseKey::Fixed(b) => InputKey::Fixed(b),
                    PremiseKey::Nominal(id) => InputKey::Nominal(id),
                },
                Answer {
                    value: (need.role.output.is_some() || need.role.projection.is_some())
                        .then_some(ValueOf::Input(output)),
                    height: 0,
                    rows: need.rows.clone().into(),
                },
            ));
        }
        Some(outputs)
    }

    pub(in super::super) fn covered(&self, result: Id, allowed: &[(usize, usize)]) -> bool {
        // Finitely many subtraction sites cannot remove an arbitrary row.
        // A name reaching the result must also occur in the signature.
        if self.assumed.rows.is_empty() {
            return true;
        }
        let mut ok = true;
        visit(
            result,
            |i| &self.rows[i],
            |i| {
                for &(origin, j, k) in &self.assumed.rows {
                    if origin == i && !allowed.contains(&(j, k)) {
                        ok = false;
                    }
                }
            },
        );
        ok
    }

    pub(in super::super) fn offer(&mut self, id: Id, source: &Row) {
        let ops = match source {
            Row::Fixed(ops) => ops,
            Row::Child(j, k) => match self.assumed.limits.get(&(*j, *k)) {
                Some(limit) if !limit.projected || limit.ops.is_empty() => &limit.ops,
                _ => {
                    self.assumed.rows.push((id, *j, *k));
                    return;
                }
            },
        };
        self.operations
            .extend(ops.iter().cloned().map(|op| (id, op)));
    }

    pub(super) fn has_assumptions(&self) -> bool {
        !self.assumed.inputs.is_empty()
    }

    // Project a key only when all its independent sources identify one
    // input. A literal lower bound of an open argument is insufficient.
    pub(super) fn input_key(&self, input: Id, open: &HashSet<Id>) -> Result<InputKey, Selection> {
        if let Some((head, _)) = self.variants.get(&input)
            && let Some(layout) = &head.layout
            && matches!(head.owner, Nominal::Projected(_))
        {
            if layout.arity == 0 {
                return Ok(InputKey::Nominal(layout.id));
            }
            if layout.arity == 1 && layout.in_list(0) {
                let list = self.parameter(input, 0)?;
                let center = *self.lists.get(&list).ok_or(Selection::Open)?;
                let element = self.list_element_key(center, open)?;
                return Ok(InputKey::ListField(layout.id, element));
            }
        }
        self.scalar_key(input, open)
    }

    pub(super) fn list_element_key(
        &self,
        center: Id,
        open: &HashSet<Id>,
    ) -> Result<Upper, Selection> {
        if let Some((id, 0)) = self.nominal(center) {
            return Ok(Upper::Nominal(id));
        }
        match self.scalar_key(center, open)? {
            InputKey::Fixed(base) => Ok(Upper::Scalar(base)),
            _ => Err(Selection::Open),
        }
    }

    // OutputScan.fixed_iff. Use the same predecessors as the lower
    // bound. Independent fixed producers (including annotated results)
    // can make both endpoints agree at a later use.
    fn output_range(
        &self,
        input: Id,
        open: &HashSet<Id>,
    ) -> Result<(outputs::Reading, Option<Id>), Selection> {
        let mut waiting = false;
        let mut rigid = None;
        let mut result = outputs::Reading::default();
        visit(
            input,
            |i| &self.ports[i].before,
            |i| {
                let p = &self.ports[i];
                waiting |= p.waiting(open.contains(&i));
                // A single rigid source may identify a key, but cannot
                // provide a concrete scalar to a nested constraint.
                if self.rigid_source(i) {
                    waiting |= rigid.replace(i).is_some();
                }
                let alt = self.assumed.alternatives.get(i).copied().flatten();
                result.push(p.lower, alt);
            },
        );
        let read = if waiting {
            Err(Selection::Open)
        } else {
            Ok((result, rigid))
        };
        #[cfg(test)]
        observations::read(self, input, open, &read, result);
        read
    }

    pub(super) fn rigid_source(&self, i: Id) -> bool {
        self.rigid.binary_search_by_key(&i, |&(id, _)| id).is_ok()
    }

    // Inspect all stalled member reads against the same open input frontier.
    pub(in super::super) fn fixed_scalar_reader(
        &self,
        pending: impl Iterator<Item = Id>,
    ) -> impl Fn(Id) -> Option<Base> {
        let open = std::cell::LazyCell::new(|| {
            let mut open = self.element_inputs();
            open.extend(pending);
            open
        });
        move |input| match self.scalar_key(input, &open) {
            Ok(InputKey::Fixed(base)) => Some(base),
            _ => None,
        }
    }

    fn scalar_key(&self, input: Id, open: &HashSet<Id>) -> Result<InputKey, Selection> {
        let (bounds, rigid) = self.output_range(input, open)?;
        if let Some(i) = rigid {
            if !(self.has_assumptions() || self.probing) {
                return Err(Selection::Open);
            }
            return if bounds.greatest == Bound::NEVER && self.leaf(input) {
                Ok(InputKey::Rigid(i))
            } else {
                Err(Selection::Conflict)
            };
        }
        self.observed_atom(input, bounds.exact().ok_or(Selection::Open)?)
            .map(InputKey::Fixed)
    }

    fn observed_atom(&self, input: Id, lower: Bound) -> Result<Base, Selection> {
        if lower == Bound::NEVER {
            return Err(Selection::Open);
        }
        lower
            .scalars
            .sole_atom()
            .filter(|_| !lower.unit && !lower.range && self.leaf(input))
            .ok_or(Selection::Conflict)
    }

    fn assumed_at(&self, input: Id, role: u64, key: InputKey) -> Option<Answer<Id>> {
        if !self.has_assumptions() {
            return None;
        }
        let mut matched = None;
        let mut ok = true;
        visit(
            input,
            |i| &self.ports[i].before,
            |i| {
                if self.ports[i].lower != Bound::NEVER || !self.leaf(i) {
                    ok = false;
                }
                if self.rigid.binary_search_by_key(&i, |&(id, _)| id).is_ok() {
                    let answer = self
                        .assumed
                        .inputs
                        .iter()
                        .find(|&&(v, r, b, _)| v == i && r == role && b == key);
                    if matched.is_some() || answer.is_none() {
                        ok = false;
                    }
                    matched = answer;
                }
            },
        );
        if ok {
            matched.map(|t| t.3.clone())
        } else {
            None
        }
    }

    pub(super) fn nominal(&self, input: Id) -> Option<(usize, usize)> {
        let (head, _) = self.variants.get(&input)?;
        let layout = head.layout.as_ref()?;
        Some((layout.id, layout.arity))
    }

    pub(super) fn parameter(&self, input: Id, index: usize) -> Result<Id, Selection> {
        let (_, tuple) = self.variants.get(&input).ok_or(Selection::Open)?;
        self.products
            .get(tuple)
            .and_then(|args| args.get(&Field::Index(index)))
            .copied()
            .ok_or(Selection::Open)
    }
}
