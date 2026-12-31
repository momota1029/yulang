//! Bind the fields of a short, already evaluated inner iterable as
//! invariant inputs. The plan retains its shape, never the values.
use super::*;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(in super::super) struct Shape {
    rows: usize,
    // One word is a scalar. Single-field tuples are not accepted.
    width: usize,
}

impl Shape {
    pub(in super::super) fn bind(value: &V, args: &mut Bindings) -> Option<Self> {
        if !value.is_list() || value.mobile() {
            return None;
        }
        let rows = value.len().ok()?;
        if !(1..=16).contains(&rows) {
            return None;
        }
        let mut width = 0;
        for i in 0..rows {
            let item = value.at(i).ok()?;
            let fields = match &item {
                V::Small(_) => std::slice::from_ref(&item),
                V::Tuple(fields, false) if (2..=16).contains(&fields.len()) => fields.as_slice(),
                _ => return None,
            };
            if i == 0 {
                width = fields.len();
                if rows * width > 32 {
                    return None;
                }
            } else if fields.len() != width {
                return None;
            }
            for field in fields {
                let V::Small(n) = field else { return None };
                args.inputs.push(*n);
            }
        }
        Some(Self { rows, width })
    }
}

impl<const T: bool> Builder<'_, '_, T> {
    // Ordinary indexing keeps the column, even for small inputs. Expand
    // only at the inner Step that needs a fixed number of iterations.
    pub(super) fn iterable(&mut self, k: &Continuation, src: Src) -> Option<Term> {
        let term = self.read(k, src)?;
        let Term::Column(_, binding) = term else {
            return Some(term);
        };
        let at = self.body.bindings.get(binding)?.0.clone();
        let value = at.read(self.m)?;
        self.short_list(at, &value)
    }

    pub(super) fn short_list(&mut self, at: Location, value: &V) -> Option<Term> {
        if self.body.bindings.len() >= 64 {
            return None;
        }
        let mut next = self.args.inputs.len();
        let shape = Shape::bind(value, &mut self.args)?;
        self.body.bindings.push((at, Guard::Short(shape)));
        let mut rows = Vec::with_capacity(shape.rows);
        for _ in 0..shape.rows {
            let mut word = |b: &mut Self| {
                let id = b.emit(Kind::Int, Op::Input(next))?;
                next += 1;
                Some(Term::Value(id))
            };
            rows.push(if shape.width == 1 {
                word(self)?
            } else {
                let mut fields = Vec::with_capacity(shape.width);
                for _ in 0..shape.width {
                    fields.push(word(self)?);
                }
                self.tuple(fields)
            });
        }
        let i = self.products.len();
        self.products.push(rows);
        Some(Term::List(i))
    }
}
