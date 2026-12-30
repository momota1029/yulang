//! Dynamic applications arrive one argument at a time. A saturated
//! chain of adjacent, ready arguments can share the scalar call window.
//! No intermediate partial may survive or be observed.
use super::*;
use direct::Word;

#[cfg(test)]
mod tests;

// A fused scalar call can retain a dead source. Its value is
// unchanged, and the partial applications are never materialized.
fn source_slot(src: Src) -> Src {
    match src {
        Src::Take(i) => Src::Local(i),
        src => src,
    }
}

impl<const TRACE: bool> Machine<'_, TRACE> {
    pub(super) fn adjacent_application(
        &mut self,
        dst: u32,
        source: Src,
        callee: &V,
        left: &V,
    ) -> Option<(V, usize)> {
        use Instr::*;
        let &Call {
            dest,
            function,
            args,
            tail: false,
            edge: Edge::Ordinary,
        } = self.p.code.get(self.pc)?
        else {
            return None;
        };
        if dest != dst
            || source_slot(function) != source
            || !matches!(source, Src::Local(i) if i < dst)
                && !matches!(source, Src::Up(_) | Src::Global(_))
            || args.slice(self.p) != [Src::Local(dst)]
            || !matches!(self.p.code.get(self.pc + 1), Some(Argument(_, _, _, true)))
            || self.used > self.depth
            || self.calls.last().is_some_and(|r| r.root == SCALAR)
        {
            return None;
        }

        // RegisterCalls.checks_crossing and checks_stages. Neither a
        // numeric prefix nor the successful result can carry an owner.
        // The checked interpreter stops before any send or delayed call.
        let (target, prefix) = match callee.numeric_view()? {
            V::Partial(part) => (part.callee.numeric_view()?, &part.args[..]),
            target => (target, &[][..]),
        };
        let (id, up) = match target {
            V::Function(id) => (*id, &[][..]),
            V::Closure(id, c) => (*id, c.captures.as_slice()),
            _ => return None,
        };
        let f = &self.p.functions[id as usize];
        if !f.numeric || f.strict != Some(id) || f.arity > 4 || f.arity < prefix.len() + 2 {
            return None;
        }
        let mut next = self.pc + 1;
        let right = self.ready_argument(dst, next, f.arity == prefix.len() + 2)?;
        next += 2;
        // Keep the small, closed comparison fast even for text, which
        // has no representation in the numeric window.
        if f.arity == 2
            && f.lexical == 0
            && up.is_empty()
            && let Some((op, a, b)) = self.binary_leaf(f)
            && let Some(value) = self.binary_pair(op, a, b, left, right)
        {
            return Some((value, next));
        }
        let mut values = [Word::Unit; 4];
        for (x, v) in values.iter_mut().zip(prefix) {
            *x = Word::number(v)?;
        }
        let i = prefix.len();
        values[i] = Word::number(left)?;
        values[i + 1] = self.number_operand(right)?;
        for (j, slot) in values.iter_mut().enumerate().take(f.arity).skip(i + 2) {
            let src = self.ready_argument(dst, next, j + 1 == f.arity)?;
            *slot = self.number_operand(src)?;
            next += 2;
        }
        // Only private scratch is touched on a miss. The first Argument
        // and all subsequent stages are still available to the VM.
        let mut body = numeric::Body::new(self.p, &self.constants, id, up);
        let [a, b, c, d] = values;
        let (value, _) = match f.arity {
            2 => body.step::<TRACE, 2>(&mut self.words, &mut self.numeric_stack, [a, b]),
            3 => body.step::<TRACE, 3>(&mut self.words, &mut self.numeric_stack, [a, b, c]),
            4 => body.step::<TRACE, 4>(&mut self.words, &mut self.numeric_stack, [a, b, c, d]),
            _ => return None,
        }?;
        Some((value.expand(), next))
    }

    fn ready_argument(&self, dst: u32, pc: usize, last: bool) -> Option<Src> {
        use Instr::*;
        let &[
            Argument(arg, Src::Local(part), src, true),
            Call {
                dest,
                function: Src::Local(current) | Src::Take(current),
                args,
                tail,
                edge: Edge::Ordinary,
            },
            ..,
        ] = self.p.code.get(pc..)?
        else {
            return None;
        };
        // Earlier writes truncate the register file at dst. An argument
        // must never read the partial itself or a discarded temporary.
        let src = source_slot(src);
        if part != dst
            || current != dst
            || dest != dst
            || arg != dst.checked_add(1)?
            || args.slice(self.p) != [Src::Local(arg)]
            || !matches!(src, Src::Local(i) if i < dst)
                && !matches!(
                    src,
                    Src::Const(_) | Src::Small(_) | Src::Bit(_) | Src::Up(_) | Src::Global(_)
                )
            || tail
                && (!last
                    || self.calls.is_empty()
                    || !matches!(self.p.code.get(pc+2), Some(Return(Src::Local(i))) if *i == dst))
        {
            return None;
        }
        Some(src)
    }

    fn binary_pair(&self, op: Arithmetic, a: Src, b: Src, left: &V, right: Src) -> Option<V> {
        let right = self.read(right).ok()?;
        if !matches!(
            (left, &right),
            (V::Small(_), V::Small(_)) | (V::Float(_), V::Float(_))
        ) && !(left.text().is_ok() && right.text().is_ok())
        {
            return None;
        }
        let (x, y) = match (a, b) {
            (Src::Local(1) | Src::Take(1), Src::Local(2) | Src::Take(2)) => (left.clone(), right),
            (Src::Local(2) | Src::Take(2), Src::Local(1) | Src::Take(1)) => (right, left.clone()),
            _ => return None,
        };
        if matches!(op, Arithmetic::Add) && x.text().is_ok() {
            return x.join_text(y, &[]).ok();
        }
        value::binary(op, x, y).ok()
    }

    fn binary_leaf(&self, f: &Function) -> Option<(Arithmetic, Src, Src)> {
        use Instr::*;
        let &[
            Binary(t, op, a, b),
            Return(Src::Local(out) | Src::Take(out)),
            ..,
        ] = self.p.code.get(f.pc..)?
        else {
            return None;
        };
        if t != 3 || t != out {
            return None;
        }
        Some((op, a, b))
    }

    pub(super) fn scalar_order(&self, callee: &V) -> Option<std::cmp::Ordering> {
        use Arithmetic::{Greater, Less};
        use std::cmp::Ordering;
        let id = match callee.numeric_view()? {
            V::Function(id) => *id,
            V::Closure(id, data) if data.captures.is_empty() => *id,
            _ => return None,
        };
        let f = &self.p.functions[id as usize];
        if f.strict != Some(id) || f.arity != 2 || f.lexical != 0 {
            return None;
        }
        match self.binary_leaf(f)? {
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
