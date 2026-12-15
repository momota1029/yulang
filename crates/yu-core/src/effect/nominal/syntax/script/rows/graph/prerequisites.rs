//! The open body assumes exactly the premises of the implementation.
//! A rigid parameter can flow through field selection and ordinary aliases.
//! A joined receiver with another independent source cannot use its evidence.
use super::*;
use attached::{
    Need, Row, Selection,
    evidence::{Answer, Found, Inputs, ValueOf},
};

#[derive(Clone, Default)]
pub(super) struct Assumptions {
    inputs: Vec<(Id, u64, Base, Answer<Id>)>,
    rows: Vec<(Id, usize, usize)>,
}

impl Graph {
    pub(in super::super) fn assume(
        &mut self,
        params: &[Id],
        needs: &[Need],
        boundary: Id,
    ) -> Vec<Id> {
        let mut outputs = Vec::new();
        for (j, need) in needs.iter().enumerate() {
            let output = if need.group < j {
                outputs[need.group]
            } else {
                match need.expected {
                    Some(b) => self.literal(Bound::scalar(b)),
                    None => self.rigid(boundary),
                }
            };
            outputs.push(output);
            let rows = (0..need.role.rows.len())
                .map(|k| Row::Child(j, k))
                .collect();
            self.assumed.inputs.push((
                params[need.param],
                need.role.id,
                need.key,
                Answer {
                    value: ValueOf::Input(output),
                    height: 0,
                    rows,
                },
            ));
        }
        outputs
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

    pub(super) fn offer(&mut self, id: Id, source: &Row) {
        match source {
            Row::Fixed(ops) => self
                .operations
                .extend(ops.iter().cloned().map(|op| (id, op))),
            Row::Child(j, k) => self.assumed.rows.push((id, *j, *k)),
        }
    }

    pub(super) fn has_assumptions(&self) -> bool {
        !self.assumed.inputs.is_empty()
    }

    fn assumed_at(&self, input: Id, role: u64, key: Base) -> Option<Answer<Id>> {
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
}

impl Inputs<Id> for Graph {
    fn identity(&self, input: Id) -> usize {
        input
    }
    fn nominal(&self, input: Id) -> Option<(usize, usize)> {
        let (head, _) = self.variants.get(&input)?;
        let layout = head.layout.as_ref()?;
        Some((layout.id, layout.arity))
    }
    fn lookup(&self, input: Id, role: u64, key: Base) -> Result<Found<'_, Id>, Selection> {
        if let Some((head, _)) = self.variants.get(&input) {
            let layout = head.layout.as_ref().ok_or(Selection::Missing)?;
            return Ok(Found::Rule(layout.dictionary(role, key)?));
        }
        if let Some(answer) = self.assumed_at(input, role, key) {
            return Ok(Found::Given(answer));
        }
        if !self.leaf(input) || self.atom(input).is_ok() {
            return Err(Selection::Missing);
        }
        Err(Selection::Open)
    }
    fn parameter(&self, input: Id, index: usize) -> Result<Id, Selection> {
        let (_, tuple) = self.variants.get(&input).ok_or(Selection::Open)?;
        self.products
            .get(tuple)
            .and_then(|args| args.get(&Field::Index(index)))
            .copied()
            .ok_or(Selection::Open)
    }
    fn atom(&self, input: Id) -> Result<Base, Selection> {
        if !self.leaf(input) {
            return Err(Selection::Conflict);
        }
        let mut lower = Bound::NEVER;
        visit(
            input,
            |i| &self.ports[i].before,
            |i| lower = lower.join(self.ports[i].lower),
        );
        if lower == Bound::NEVER {
            return Err(Selection::Open);
        }
        lower
            .scalars
            .sole_atom()
            .filter(|_| !lower.unit && !lower.range)
            .ok_or(Selection::Conflict)
    }
}
