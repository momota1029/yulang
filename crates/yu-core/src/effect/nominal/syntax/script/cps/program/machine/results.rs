//! Multi-value continuations. Only a private tuple binding overwrites
//! the source slot. Aliased products and live call boundaries retain
//! the ordinary boxed representation.
use super::*;

pub(super) enum Payload {
    Value(Option<V>),
    Fields(value::TagFields),
}

impl<const TRACE: bool> Machine<'_, TRACE> {
    // The cursor survives Leave. Redo re-enters the handler with the
    // same fields, while Next advances it just as for a boxed sequence.
    pub(super) fn step_fields(
        &mut self,
        position: u32,
        fields: Args,
        width: u32,
        end: usize,
    ) -> Run<()> {
        let pos = self.base + position as usize;
        let V::Small(i) = self.regs[pos] else {
            return Err(Invalid);
        };
        let i = usize::try_from(i).map_err(|_| Invalid)?;
        let width = width as usize;
        let values = fields.slice(self.p);
        if i >= values.len().checked_div(width).ok_or(Invalid)? {
            self.pc = end;
            return Ok(());
        }
        // Only literal operands, independent of all registers.
        self.regs.truncate(pos + 1);
        for &src in &values[i * width..(i + 1) * width] {
            self.regs.push(self.read(src)?);
        }
        if TRACE {
            self.report.tuple_windows += 1;
        }
        Ok(())
    }

    pub(super) fn unpack(&mut self, dst: u32, x: Src, n: u32) -> Run<()> {
        let value = self.consume(x)?;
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

    // The ordinary callback may keep its input, even inside a suspended
    // continuation. Only overwrite the buffer when every reader let go.
    pub(super) fn pair_item(&mut self, [a, b]: [i64; 2]) -> V {
        let fields = smallvec::smallvec![V::Small(a), V::Small(b)];
        if let Some(items) = self.pair.as_mut().and_then(Rc::get_mut) {
            *items = fields;
        } else {
            self.pair = Some(Rc::new(fields));
        }
        V::Tuple(self.pair.as_ref().unwrap().clone(), false)
    }

    // Only a private Unpack can replace the indexed tuple with its fields.
    // Read both operands before changing the window. Leave other index
    // types and bounds errors to the ordinary instruction.
    pub(super) fn indexed_pair(&self, list: Src, index: Src) -> Option<[i64; 2]> {
        let list = self.read(list).ok()?;
        let rows = list.integer_pairs()?;
        let V::Small(i) = self.read(index).ok()? else {
            return None;
        };
        rows.get(usize::try_from(i).ok()?).copied()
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
        let first = self.primitive_inputs(args, |inputs, state| {
            V::scalar_result(op, inputs, Some(state), |i, v| {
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

impl<const TRACE: bool> Machine<'_, TRACE> {
    pub(super) fn case(&mut self, src: Src, arm: &TagCase, miss: usize) -> Run<()> {
        let value;
        let subject = if let Src::Local(i) = src {
            &self.regs[self.base + i as usize]
        } else {
            value = self.read(src)?;
            &value
        };
        let tag = subject.variant_tag().ok_or(Invalid)?;
        if tag.name != arm.name {
            self.pc = miss;
        } else if let Some(dst) = arm.payload {
            // A private unpack overwrites the payload. Keep the owner
            // alive across truncation even when it is the source slot.
            if !self.debugging
                && !TRACE
                && let Some((_, fields)) = subject.node_parts()
            {
                if self.receives(self.pc, dst, fields.len() as u32) {
                    let owner = subject.clone();
                    self.regs.truncate(self.base + dst as usize);
                    self.regs
                        .extend_from_slice(owner.node_parts().ok_or(Invalid)?.1);
                    self.pc += 1;
                    return Ok(());
                }
                if let Some(&Instr::Project(target, Src::Local(x), k)) = self.p.code.get(self.pc)
                    && x == dst
                    && target == dst
                    && let Projection::Item(i) = self.p.projections[k as usize]
                {
                    self.write(dst, fields.get(i).ok_or(Invalid)?.clone());
                    self.pc += 1;
                    return Ok(());
                }
            }
            let payload = subject
                .variant_payload()
                .or_else(|| arm.name.starts_with(':').then_some(V::Unit));
            self.write(dst, payload.ok_or(Invalid)?);
        }
        Ok(())
    }

    // RegisterCalls.tag_window. Follow only tests on this particular
    // subject. Stop at the first equal tag, even on a guarded arm.
    fn tag_target(&self, mut pc: usize, slot: u32, tag: &Tag) -> Option<(usize, bool)> {
        while let Some(&Instr::Case(Src::Local(x), index, miss)) = self.p.code.get(pc) {
            if slot != x || miss <= pc {
                break;
            }
            let arm = &self.p.cases[index as usize];
            if arm.name == tag.name {
                return (arm.private && arm.payload.is_none_or(|dst| dst == slot + 1))
                    .then_some((pc + 1, arm.payload.is_some()));
            }
            pc = miss;
        }
        None
    }

    pub(super) fn tag_result(&mut self, dst: u32, key: u32, payload: Payload) -> Run<()> {
        let tag = &self.p.tags[key as usize];
        let (pc, bind) = if let Some(target) = self.tag_target(self.pc, dst, tag) {
            self.regs.truncate(self.base + dst as usize);
            target
        } else if matches!(self.p.code.get(self.pc), Some(&Instr::Return(Src::Local(i))) if i == dst)
            && let Some(&r) = self.calls.last()
            && r.boundaries == 0
            && let Some(target) = self.tag_target(r.pc, r.width, tag)
        {
            self.pop_return()?;
            target
        } else {
            self.write(
                dst,
                match payload {
                    Payload::Value(value) => V::tagged(tag.clone(), value),
                    Payload::Fields(fields) => V::tagged_fields(tag.clone(), fields),
                },
            );
            return Ok(());
        };
        // Keep the original numbering of every payload binding and
        // of any local captured while running the selected arm.
        self.regs.push(V::Unit);
        if bind {
            let payload = match payload {
                Payload::Value(value) => {
                    value.or_else(|| tag.name.starts_with(':').then_some(V::Unit))
                }
                Payload::Fields(fields) => Some(V::tag_tuple(fields)),
            };
            self.regs.push(payload.ok_or(Invalid)?);
        }
        self.pc = pc;
        if TRACE {
            self.report.tag_windows += 1;
        }
        Ok(())
    }
}
