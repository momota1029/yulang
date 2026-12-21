//! Multi-value continuations. Only a private tuple binding overwrites
//! the source slot. Aliased products and live call boundaries retain
//! the ordinary boxed representation.
use super::*;

impl<const TRACE: bool> Machine<'_, TRACE> {
    pub(super) fn unpack(&mut self, dst: u32, x: Src, n: u32) -> Run<()> {
        let value = self.read(x)?;
        self.regs.truncate(self.base + dst as usize);
        match value {
            V::Tuple(items, _) if items.len() == n as usize => match Rc::try_unwrap(items) {
                Ok(fields) => self.regs.extend(fields),
                Err(shared) => self.regs.extend_from_slice(&shared),
            },
            value => {
                for i in 0..n {
                    self.regs.push(value.at(i as usize)?);
                }
            }
        }
        Ok(())
    }

    pub(super) fn receives(&self, pc: usize, dst: u32, n: u32) -> bool {
        matches!(self.p.code.get(pc), Some(&Instr::Unpack(start, Src::Local(x), count))
            if start == dst && x == dst && count == n)
    }

    pub(super) fn gather<A: smallvec::Array<Item = V>>(&self, args: Args) -> Run<SmallVec<A>> {
        // All source locations remain live until the last read.
        let mut values = SmallVec::with_capacity(args.count as usize);
        for &src in args.slice(self.p) {
            values.push(self.read(src)?);
        }
        Ok(values)
    }

    // RegisterCalls.tuple_window. In particular, never skip the
    // transport of a mobile component across a live guard.
    pub(super) fn tuple_results(&mut self, dst: u32, args: Args) -> Run<bool> {
        if self.receives(self.pc, dst, args.count) {
            let values = self.gather::<[V; 4]>(args)?;
            self.regs.truncate(self.base + dst as usize);
            self.pc += 1;
            self.regs.extend(values);
        } else if matches!(self.p.code.get(self.pc), Some(&Instr::Return(Src::Local(i))) if i == dst)
            && let Some(&r) = self.calls.last()
            && r.boundaries == 0
            && self.receives(r.pc, r.width, args.count)
        {
            let values = self.gather::<[V; 4]>(args)?;
            self.pop_return()?;
            self.pc += 1;
            self.regs.extend(values);
        } else {
            return Ok(false);
        }
        if TRACE {
            self.report.tuple_windows += 1;
        }
        Ok(true)
    }

    pub(super) fn native_results(&mut self, dst: u32, call: Builtin, args: Args) -> Run<bool> {
        let Builtin::Native(op) = call else {
            return Ok(false);
        };
        let width = op.signature().1.len();
        if width < 2 || op.list_result() || !self.receives(self.pc, dst, width as u32) {
            return Ok(false);
        }
        // Retain the operands until the primitive has read them all.
        // Only the trailing components need temporary storage.
        let mut more = SmallVec::<[V; 2]>::new();
        let first = self.primitive_inputs(args, |inputs| {
            V::scalar_result(op, inputs, |i, v| {
                if i != more.len() + 1 {
                    return None;
                }
                more.push(v);
                Some(())
            })
        })?;
        if more.len() + 1 != width {
            return Err(Invalid);
        }
        self.write(dst, first);
        self.regs.extend(more);
        self.pc += 1;
        if TRACE {
            self.report.tuple_windows += 1;
        }
        Ok(true)
    }
}
