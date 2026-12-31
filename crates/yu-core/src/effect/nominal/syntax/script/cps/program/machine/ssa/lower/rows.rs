//! Only closed, non-mobile aggregates can cross a call as fields. Bound
//! traversal of the expanded shape, including repeated uses of a subrow.
use super::*;

impl<const T: bool> Builder<'_, '_, T> {
    pub(super) fn plain(&self, value: Term, budget: &mut usize) -> bool {
        let Some(left) = budget.checked_sub(1) else {
            return false;
        };
        *budget = left;
        match value {
            Term::Value(_) => true,
            Term::Tuple(i) | Term::List(i) | Term::Prefix(i, _) | Term::Record(i, _) => {
                self.products[i].iter().all(|&x| self.plain(x, budget))
            }
            _ => false,
        }
    }

    pub(super) fn row_layout(&mut self, value: Term, budget: &mut usize) -> Option<Row> {
        *budget = budget.checked_sub(1)?;
        let i = match value {
            Term::Value(id) if self.kind(id) == Kind::Int => {
                self.body.plan.mapped.push(id);
                return Some(Row::Integer);
            }
            Term::Prefix(i, len) => {
                self.body.plan.mapped.push(len);
                i
            }
            Term::Tuple(i) | Term::List(i) | Term::Record(i, _) => i,
            _ => return None,
        };
        let start = self.body.plan.mapped.len();
        let mut fields = Vec::with_capacity(self.products[i].len());
        for j in 0..self.products[i].len() {
            fields.push(self.row_layout(self.products[i][j], budget)?);
        }
        Some(match value {
            Term::Tuple(_) => Row::Tuple(fields),
            Term::List(_) => Row::List(fields),
            Term::Prefix(..) => Row::Prefix(fields, self.body.plan.mapped.len() - start),
            Term::Record(_, keys) => Row::Record(self.names[keys].clone(), fields),
            _ => return None,
        })
    }

    // The same shape is checked on every cache hit. Reconstruct SSA
    // definitions only, with all reads kept inside the selected arm.
    pub(super) fn read_row(
        &mut self,
        row: &Row,
        col: usize,
        first: Id,
        offset: &mut i64,
    ) -> Option<Term> {
        let mut word = |b: &mut Self| {
            let index = if *offset == 0 {
                first
            } else {
                let delta = b.literal(Word::Int(*offset))?;
                b.binary(Arithmetic::Add, first, delta)?
            };
            *offset += 1;
            b.value(Kind::Int, Op::Read(col, index))
        };
        let (children, length) = match row {
            Row::Integer => return Some(Term::Value(word(self)?)),
            Row::Prefix(items, _) => (items, Some(word(self)?)),
            Row::List(items) | Row::Tuple(items) | Row::Record(_, items) => (items, None),
        };
        let mut fields = Vec::with_capacity(children.len());
        for item in children {
            fields.push(self.read_row(item, col, first, offset)?);
        }
        let i = self.products.len();
        self.products.push(fields);
        Some(match row {
            Row::Tuple(_) => Term::Tuple(i),
            Row::List(_) => Term::List(i),
            Row::Prefix(..) => Term::Prefix(i, length?),
            Row::Record(keys, _) => {
                self.names.push(keys.clone());
                Term::Record(i, self.names.len() - 1)
            }
            Row::Integer => return None,
        })
    }
}
