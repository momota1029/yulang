//! Two adjacent, strict applications of a closed comparison. The
//! temporary partial is consumed immediately, never retained or returned.
use super::*;

#[cfg(test)]
mod tests;

impl<const TRACE: bool> Machine<'_, TRACE> {
    pub(super) fn adjacent_comparison(
        &self,
        dst: u32,
        source: Src,
        callee: &V,
        left: &V,
    ) -> Option<V> {
        use Instr::*;
        let &[
            Call {
                dest: part,
                function,
                args: first,
                tail: false,
                edge: Edge::Ordinary,
            },
            Argument(arg, Src::Local(current), y, true),
            Call {
                dest,
                function: Src::Local(applied),
                args: second,
                tail: false,
                edge: Edge::Ordinary,
            },
            ..,
        ] = self.p.code.get(self.pc..)?
        else {
            return None;
        };
        if function != source
            || !matches!(source, Src::Local(i) if i < dst)
            || part != dst
            || current != dst
            || applied != dst
            || dest != dst
            || arg != dst.checked_add(1)?
            || first.slice(self.p) != [Src::Local(dst)]
            || second.slice(self.p) != [Src::Local(arg)]
            || !matches!(y,Src::Local(i) if i < dst)
            || self.used > self.depth
            || self.calls.last().is_some_and(|r| r.root == SCALAR)
        {
            return None;
        }
        let (op, a, b) = self.scalar_comparison(callee)?;
        // CurriedComparison.adjacent. The sole crossing values are
        // inert. Do not enter the target if it might inspect an owner,
        // force an argument or send an effect.
        let right = self.read(y).ok()?;
        if !matches!(
            (left, &right),
            (V::Small(_), V::Small(_)) | (V::Float(_), V::Float(_))
        ) && !(left.text().is_ok() && right.text().is_ok())
        {
            return None;
        }
        let (a, b) = match (a, b) {
            (Src::Local(1), Src::Local(2)) => (left.clone(), right),
            (Src::Local(2), Src::Local(1)) => (right, left.clone()),
            _ => return None,
        };
        value::binary(op, a, b).ok()
    }

    fn scalar_comparison(&self, callee: &V) -> Option<(Arithmetic, Src, Src)> {
        use Instr::*;
        let id = match callee.numeric_view()? {
            V::Function(id) => *id,
            V::Closure(id, data) if data.captures.is_empty() => *id,
            _ => return None,
        };
        let f = &self.p.functions[id as usize];
        if f.strict != Some(id) || f.arity != 2 || f.lexical != 0 {
            return None;
        }
        let &[
            Binary(t, op, a, b),
            Return(Src::Local(out) | Src::Take(out)),
            ..,
        ] = self.p.code.get(f.pc..)?
        else {
            return None;
        };
        use Arithmetic::*;
        if t != 3 || t != out || !matches!(op, Less | Greater | Eq) {
            return None;
        }
        Some((op, a, b))
    }

    pub(super) fn scalar_order(&self, callee: &V) -> Option<std::cmp::Ordering> {
        use Arithmetic::{Greater, Less};
        use std::cmp::Ordering;
        match self.scalar_comparison(callee)? {
            (Less, Src::Local(1), Src::Local(2)) | (Greater, Src::Local(2), Src::Local(1)) => {
                Some(Ordering::Less)
            }
            (Greater, Src::Local(1), Src::Local(2)) | (Less, Src::Local(2), Src::Local(1)) => {
                Some(Ordering::Greater)
            }
            _ => None,
        }
    }
}
