//! Keep each field on its own incoming edge. Absent fields have no
//! defining expression on that edge, so only constants may supply padding.
use super::*;

impl<const T: bool> Builder<'_, '_, T> {
    pub(super) fn merge_value(&mut self, test: Id, x: Term, y: Term) -> Option<Term> {
        self.merge_fields(test, Some(x), Some(y), &mut 32)
    }

    fn merge_fields(
        &mut self,
        test: Id,
        yes: Option<Term>,
        no: Option<Term>,
        budget: &mut usize,
    ) -> Option<Term> {
        *budget = budget.checked_sub(1)?;
        // For padding, borrow only the shape of the other arm. No
        // definition local to that arm is read on the missing edge.
        let (x, y) = (yes.or(no)?, no.or(yes)?);
        use Term::*;
        let (a, b) = match (x, y) {
            (Value(a), Value(b)) => {
                let a = if yes.is_some() {
                    a
                } else {
                    self.value(self.kind(a), Op::Constant(0))?
                };
                let b = if no.is_some() {
                    b
                } else {
                    self.value(self.kind(b), Op::Constant(0))?
                };
                return Some(Value(self.parameter(test, a, b)?));
            }
            (Tuple(a), Tuple(b)) if self.products[a].len() == self.products[b].len() => (a, b),
            (Record(a, ka), Record(b, kb)) if self.names[ka].len() == self.names[kb].len() => {
                (a, b)
            }
            (List(a) | Prefix(a, _), List(b) | Prefix(b, _)) => (a, b),
            _ => return None,
        };
        let width = self.products[a].len().max(self.products[b].len());
        let mut fields = Vec::with_capacity(width);
        for i in 0..width {
            let j = match (x, y) {
                (Record(_, ka), Record(_, kb)) => self.names[kb]
                    .iter()
                    .position(|k| k == &self.names[ka][i])?,
                _ => i,
            };
            let l = yes.and_then(|_| self.products[a].get(i).copied());
            let r = no.and_then(|_| self.products[b].get(j).copied());
            fields.push(self.merge_fields(test, l, r, budget)?);
        }
        let result = self.products.len();
        self.products.push(fields);
        Some(match (x, y) {
            (Tuple(_), _) => Tuple(result),
            (Record(_, keys), _) => Record(result, keys),
            (List(_), List(_)) if self.products[a].len() == self.products[b].len() => List(result),
            _ => {
                let l = self.length_or_zero(yes)?;
                let r = self.length_or_zero(no)?;
                Prefix(result, self.parameter(test, l, r)?)
            }
        })
    }

    fn length_or_zero(&mut self, arm: Option<Term>) -> Option<Id> {
        match arm {
            Some(list) => self.list_length(list),
            None => self.literal(Word::Int(0)),
        }
    }

    pub(super) fn list_length(&mut self, list: Term) -> Option<Id> {
        match list {
            Term::Array(c, version) => {
                let c = self.current_array(c, version)?;
                self.emit(Kind::Int, Op::Size(c))
            }
            Term::List(i) => self.literal(Word::Int(self.products[i].len() as i64)),
            Term::Prefix(_, len) => Some(len),
            _ => None,
        }
    }
}
