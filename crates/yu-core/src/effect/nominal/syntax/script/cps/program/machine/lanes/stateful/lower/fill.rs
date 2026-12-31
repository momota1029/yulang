//! One finite range ending in a single indexed store. The destination,
//! element and stride must be invariant throughout the inner handler.
use super::*;

impl Builder<'_> {
    pub(super) fn fill(&mut self, path: &Path, pc: usize) -> Option<Fill> {
        use Instr::*;
        if path.indexed.len != 0 {
            return None;
        }
        let &[
            Range(dst, lo, hi, inclusive),
            Copy(pos, Src::Small(0)),
            Bounds,
            Step(item, seq, i, end),
            Enter(table, width),
            ..,
        ] = self.p.code.get(pc..self.end)?
        else {
            return None;
        };
        if dst <= self.first
            || dst.checked_sub(self.first)? as usize > path.locals.len()
            || dst.checked_add(1)? != pos
            || pos.checked_add(1)? != item
            || item.checked_add(1)? != width
            || seq != Src::Local(dst)
            || i != Src::Local(pos)
            || end >= self.end
            || self.p.handlers.get(table)?.normal.checked_add(2)? != end
            || !matches!(self.p.code.get(end), Some(Leave(Src::Unit)))
        {
            return None;
        }
        let &[
            ref body @ ..,
            Binary(next, Arithmetic::Add, j, Src::Small(1)),
            Jump(back),
        ] = self.p.code.get(pc + 5..end)?
        else {
            return None;
        };
        if j != i || next != pos || back != pc + 3 {
            return None;
        }
        // Exit propagation can leave dead instructions after
        // Leave. The handler resumes at its checked increment.
        let leave = body
            .iter()
            .take(4)
            .position(|op| matches!(op, Leave(Src::Unit)))?;
        let &[ref index @ .., Store(r, x, key)] = &body[..leave] else {
            return None;
        };
        let &[PathItem::Index(at)] = self.p.updates.get(key as usize)?.as_slice() else {
            return None;
        };
        let outer = |src| !matches!(src, Src::Local(k) | Src::Take(k) if k >= dst);
        let arg = |src| matches!(src, Src::Local(k) | Src::Take(k) if k == item);
        let other = |out, a, b| {
            if out != width || at != Src::Local(out) {
                None
            } else if arg(a) {
                Some(b)
            } else if arg(b) {
                Some(a)
            } else {
                None
            }
        };
        let factor = match *index {
            [] if arg(at) => Src::Small(1),
            [Binary(out, Arithmetic::Mul, a, b)] => other(out, a, b)?,
            // A signed literal can still be an instruction. Fold
            // only checked constant operations, never a computation
            // whose failure an empty inner interval would suppress.
            [
                Binary(t, op, Src::Small(u), Src::Small(v)),
                Binary(out, Arithmetic::Mul, a, b),
            ] if t == width && other(out, a, b)? == Src::Local(t) => {
                let Word::Int(n) = Word::Int(u.into()).binary(op, Word::Int(v.into()))? else {
                    return None;
                };
                Src::Small(n.try_into().ok()?)
            }
            _ => return None,
        };
        if !outer(factor) || !outer(x) {
            return None;
        }
        let Name::Array(column, kind, _) = self.cell(r)? else {
            return None;
        };
        let value = self.read(path, x)?.at(kind)?;
        let first = self.read(path, lo)?.at(Kind::Int)?;
        let end = self.read(path, hi)?.at(Kind::Int)?;
        let stride = self.read(path, factor)?.at(Kind::Int)?;
        let count = match self.plan.inner {
            Some(slot) => slot,
            None => {
                let slot = self.slot()?;
                self.plan.inner = Some(slot);
                slot
            }
        };
        self.plan.vectors[column as usize].written = true;
        Some(Fill {
            first,
            end,
            inclusive,
            stride,
            column,
            value,
            count,
        })
    }
}
