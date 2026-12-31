//! A finite range, one integer cell and a call with a scalar result.
//! The attempt owns no reference to VM memory. Only the complete
//! range can update the cell, installation count and instruction.
use super::*;

#[cfg(test)]
mod tests;

#[derive(Default)]
pub(super) struct Sites(Vec<(usize, Pending)>);

enum Pending {
    Cold(usize),
    Ready(Box<Loop>),
    Declined,
}

struct Loop {
    cell: Src,
    id: u32,
    inputs: Vec<(Src, Option<Kind>)>,
    code: Code,
}

impl<const TRACE: bool> Machine<'_, TRACE> {
    pub(in super::super::super) fn reduce_calls(
        &mut self,
        item: u32,
        exit: usize,
        first: i64,
        len: usize,
    ) -> bool {
        if TRACE
            || self.debugging
            || !(8..=MAX_CELLS).contains(&len)
            || !matches!(
                self.regs.get(self.base + item as usize - 1),
                Some(V::Small(0))
            )
            // Decline an impossible scalar call before allocating a site.
            || Loop::prefix(self.p, self.pc, item, exit).is_none()
        {
            return false;
        }
        let Some(serial) = self.serial.checked_add(len) else {
            return false;
        };
        let mut engine = self.lanes.take().unwrap_or_default();
        let result = engine.cycles.2.run(self, item, exit, first, len);
        self.lanes = Some(engine);
        let Some((at, n)) = result else { return false };
        self.regs[at] = V::Small(n);
        self.serial = serial;
        self.pc = exit;
        #[cfg(test)]
        {
            self.report.local_native_steps += len;
        }
        true
    }
}

impl Sites {
    fn run<const TRACE: bool>(
        &mut self,
        m: &Machine<'_, TRACE>,
        item: u32,
        exit: usize,
        first: i64,
        len: usize,
    ) -> Option<(usize, i64)> {
        let index = if let Some(i) = self.0.iter().position(|e| e.0 == m.pc) {
            i
        } else {
            if self.0.len() == 8 {
                return None;
            }
            self.0.push((m.pc, Pending::Cold(WARMUP)));
            self.0.len() - 1
        };
        let site = &mut self.0[index].1;
        if let Pending::Cold(left) = site {
            *left = left.saturating_sub(len);
            if *left != 0 {
                return None;
            }
            *site = Pending::Declined;
            *site = Pending::Ready(Box::new(Loop::build(m, item, exit)?));
        }
        let Pending::Ready(code) = site else {
            return None;
        };
        let result = code.run(m, item, first, len);
        if result.is_none() {
            *site = Pending::Declined;
        }
        result
    }
}

impl Loop {
    fn prefix(p: &Program, pc: usize, item: u32, exit: usize) -> Option<(u32, Src, &[Instr])> {
        let &[Instr::Load(dst, cell @ Src::Local(r)), ref rest @ ..] =
            p.code.get(pc + 2..exit.checked_sub(2)?)?
        else {
            return None;
        };
        if r + 1 >= item || dst != item + 1 || rest.len() > 32 {
            return None;
        }
        Some((dst, cell, rest))
    }

    fn build<const TRACE: bool>(m: &Machine<'_, TRACE>, item: u32, exit: usize) -> Option<Self> {
        use Instr::*;
        let p = m.p;
        let (dst, cell, rest) = Self::prefix(p, m.pc, item, exit)?;
        let at = rest.iter().position(|op| matches!(op, Call { .. }))?;
        let &[
            Call {
                dest,
                function: Src::Function(id),
                args,
                tail: false,
                edge: Edge::Ordinary,
            },
            Binary(out, op, Src::Local(seed) | Src::Take(seed), Src::Local(y) | Src::Take(y)),
            Store(target, Src::Local(value) | Src::Take(value), key),
            Leave(Src::Unit),
            ..,
        ] = rest.get(at..)?
        else {
            return None;
        };
        let f = p.functions.get(id as usize)?;
        if !(1..=MAX_ARGS).contains(&f.arity)
            || !lists::closed(f)
            || f.records != 0
            || f.arity != args.count as usize
            || dest != item + 2
            || y != dest
            || seed != dst
            || out != dst
            || value != out
            || cell != target
            || !p.updates.get(key as usize)?.is_empty()
            || !matches!(op, Arithmetic::Add | Arithmetic::Sub | Arithmetic::Mul)
        {
            return None;
        }
        let mut inputs = Vec::new();
        let kernel = Kernel::actuals(p, item, &rest[..at], args, |src, width| {
            let kind = if width {
                None
            } else {
                Some(Kind::of(m.number_operand(src)?)?)
            };
            let i = if let Some(i) = inputs.iter().position(|e| *e == (src, kind)) {
                i
            } else {
                if inputs.len() == real::SLOTS {
                    return None;
                }
                inputs.push((src, kind));
                inputs.len() - 1
            };
            Some((i as Slot, kind))
        })?;
        let code = Code::new(|f| lower::reduce(f, p, &m.constants, id, op, &kernel))?;
        Some(Self {
            cell,
            id,
            inputs,
            code,
        })
    }

    fn run<const TRACE: bool>(
        &self,
        m: &Machine<'_, TRACE>,
        item: u32,
        first: i64,
        len: usize,
    ) -> Option<(usize, i64)> {
        let root = m.calls.last().map(|r| r.root);
        let (cost, id) =
            m.p.functions[self.id as usize].enter(m.p, self.id, root, CallMode::default());
        if id != self.id || m.used.checked_add(cost)? > m.depth {
            return None;
        }
        let at = m.cell(self.cell).ok()?;
        if at >= m.base + item as usize - 1 {
            return None;
        }
        let V::Small(start) = *m.regs.get(at)? else {
            return None;
        };
        // A caller can pass a new width, a new value or a different
        // cell on a later invocation. Recheck all three.
        let mut bank = [0i64; real::SLOTS];
        for (slot, &(src, kind)) in bank.iter_mut().zip(&self.inputs) {
            if let Src::Local(i) = src
                && m.base + i as usize == at
            {
                return None;
            }
            if let Some(k) = kind {
                *slot = k.pack(m.number_operand(src)?)?;
            } else if !matches!(m.read(src).ok()?, V::Width(..) | V::Minimum(_)) {
                return None;
            }
        }
        // SAFETY: reduce verifies the 64-bit ABI. Only capture indices
        // below real::SLOTS are loaded, and only slot zero is written.
        // The initialized bank is exclusive and lives through the call.
        type Entry = unsafe extern "C" fn(*mut i64, i64, i64, i64) -> i64;
        let ptr = self.code.pointer()?;
        let run = unsafe { std::mem::transmute::<*const u8, Entry>(ptr) };
        let ok = unsafe { run(bank.as_mut_ptr(), first, len as i64, start) };
        (ok == 1).then_some((at, bank[0]))
    }
}
