//! Transfer through a fresh shallow handler. A linear use needs no
//! packet. A fork gives other readers a snapshot, then takes exactly
//! the same immediate path without restoring that snapshot.
use super::*;

#[cfg(test)]
mod tests;
use linear::{Eval, Input, Transfer};
use smallvec::SmallVec;

struct Prepared {
    args: SmallVec<[V; 4]>,
    reply: V,
    // Defer a final append until the previous argument slots have
    // released their ownership. This also works for aliased lists.
    append: Option<(usize, V)>,
}

impl<const TRACE: bool> Machine<'_, TRACE> {
    pub(super) fn transfer(
        &mut self,
        t: &Transfer,
        i: usize,
        dest: u32,
        payload: &V,
        saved: Option<&V>,
    ) -> Run<bool> {
        let Some(reply) = self.transfer_value(t, i, payload, saved, Some)? else {
            return Ok(false);
        };
        self.write(dest, reply);
        Ok(true)
    }

    // Check the destination representation before refreshing the handler.
    pub(super) fn transfer_value<T>(
        &mut self,
        t: &Transfer,
        mut i: usize,
        payload: &V,
        saved: Option<&V>,
        accept: impl FnOnce(V) -> Option<T>,
    ) -> Run<Option<T>> {
        let Mark::Handler { at, width, .. } = self.marks[i] else {
            return Err(Invalid);
        };
        let height = at.base + width as usize;
        let protected = !matches!(self.p.permissions[t.grant], Permission::Glob);
        // No writes to machine state before every operand is available.
        let Some(Prepared {
            args,
            reply,
            append,
        }) = self.prepare(t, at.base, payload, saved)
        else {
            return Ok(None);
        };
        let Some(reply) = accept(reply) else {
            return Ok(None);
        };
        if protected {
            i = self.guard_transfers(i, at, t.grant, 1);
        }
        if TRACE {
            self.report.in_place += 1;
            self.report.forked += usize::from(saved.is_some());
            self.report.calls += 2;
            self.report.tails += 1;
            self.report.resumes += 1;
            self.report.tail_resumes += 1;
        }
        self.serial += 1;
        if let Mark::Handler { installation, .. } = &mut self.marks[i] {
            *installation = self.serial;
        }
        for (slot, v) in self.regs[at.base + 1..height].iter_mut().zip(args) {
            *slot = v;
        }
        if let Some((n, right)) = append {
            let pos = at.base + 1 + n;
            let left = std::mem::replace(&mut self.regs[pos], V::Unit);
            self.count_append(&left, &right)?;
            self.regs[pos] = left.append(right)?;
        }
        Ok(Some(reply))
    }

    // No operation gains or loses a candidate. The cost of an
    // unmergeable guard is bounded by the younger part of the cut.
    // Preserve the exact runs of repeated single transfers. If
    // another parameter was activated in between, at most the first
    // new crossing can extend a progression with a non-unit stride.
    pub(super) fn guard_transfers(
        &mut self,
        mut i: usize,
        at: Origin,
        grant: usize,
        count: usize,
    ) -> usize {
        debug_assert!(count > 0);
        let first_id = self.activation + 1;
        self.activation += count;
        self.boundaries += count * 2;
        self.crossings += count;
        if let Permission::Only(parents) = &self.p.permissions[grant] {
            for &parent in parents {
                self.allowed[parent as usize] += count;
            }
        }
        self.calls[at.calls - 1].boundaries += count;
        self.calls[at.calls].boundaries += count;
        if i > 0
            && let Mark::Activate(first, n) = &mut self.marks[i - 1]
            && *first + *n == first_id
        {
            *n += count;
        } else {
            self.insert_boundary(i, Mark::Activate(first_id, count));
            i += 1;
        }
        let mut merged = 0;
        if let Some(Mark::Cross(old, n, gap)) = self.marks.get_mut(i + 1)
            && let Crossing::Guard(first) = old.edge
            && old.grant == grant
            && first_id > first
            && (*n == 1 || gap.checked_mul(*n) == Some(first_id - first))
        {
            if *n == 1 {
                *gap = first_id - first;
            }
            merged = if *gap == 1 { count } else { 1 };
            *n += merged;
        }
        if merged < count {
            let edge = Transport {
                edge: Crossing::Guard(first_id + merged),
                grant,
            };
            self.insert_boundary(i + 1, Mark::Cross(edge, count - merged, 1));
        }
        i
    }

    fn insert_boundary(&mut self, index: usize, mark: Mark) {
        for pos in self.positions.iter_mut().rev() {
            if *pos < index {
                break;
            }
            *pos += 1;
        }
        self.marks.insert(index, mark);
    }

    fn prepare(
        &self,
        t: &Transfer,
        base: usize,
        payload: &V,
        saved: Option<&V>,
    ) -> Option<Prepared> {
        let mut temps = SmallVec::<[V; 4]>::new();
        let get = |x, temps: &[V]| match x {
            Input::Temporary(i) => Some(temps[i].clone()),
            Input::Owner(src) => self.read_at(base, src).ok(),
            Input::Payload => Some(payload.clone()),
            Input::Saved => saved.cloned(),
        };
        let allowed = |v: &V, i: usize| {
            !v.mobile()
                || v.internal_queue(self.p, t.owner)
                || matches!(
                    self.p.permissions[self.p.functions[t.owner as usize].grants + i],
                    Permission::Glob
                )
        };
        let mut append = None;
        for op in &t.operations {
            let read = |&x: &Input| get(x, &temps);
            let v = match op {
                Eval::Tuple(xs) => V::tuple(xs.iter().map(read).collect::<Option<_>>()?),
                Eval::List(xs) => match xs.as_slice() {
                    [x] => V::single(read(x)?),
                    _ => V::flat(xs.iter().map(read).collect::<Option<_>>()?),
                },
                Eval::Integer(op, x, y) => {
                    // No partial state is visible on a failed primitive.
                    // The arm then runs normally, including any diagnostic.
                    let (V::Small(a), V::Small(b)) = (read(x)?, read(y)?) else {
                        return None;
                    };
                    V::Small(op.checked(a, b)?)
                }
                Eval::Binary(op, x, y) => {
                    let a = read(x)?;
                    let b = read(y)?;
                    if *op == Arithmetic::Add && a.is_list() && b.is_list() {
                        // The append may be consumed exactly once by a
                        // final argument. Never speculatively copy a deque.
                        let result = Input::Temporary(temps.len());
                        if temps.len() + 1 != t.operations.len() || t.reply == result {
                            return None;
                        }
                        let mut uses = t.args.iter().enumerate().filter(|(_, arg)| **arg == result);
                        let (arg, _) = uses.next()?;
                        if uses.next().is_some() || !allowed(&b, arg)
                            // Two internal queues can still come from
                            // different operations of the same owner.
                            || ((a.mobile() || b.mobile()) && a.len().ok()?!=0 && b.len().ok()?!=0 && a.queue_source()!=b.queue_source())
                        {
                            return None;
                        }
                        append = Some((arg, b));
                        a
                    } else {
                        // In particular, do not bypass a selected Eq body.
                        if !a.is_scalar() || !b.is_scalar() {
                            return None;
                        }
                        value::binary(*op, a, b).ok()?
                    }
                }
            };
            temps.push(v);
        }
        let mut args = SmallVec::new();
        for (i, &x) in t.args.iter().enumerate() {
            let v = get(x, &temps)?;
            if !allowed(&v, i) {
                return None;
            }
            args.push(v);
        }
        Some(Prepared {
            args,
            reply: get(t.reply, &temps)?,
            append,
        })
    }
}
