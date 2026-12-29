//! Fuse a unary integer entry test with its non-tail calls. Evaluate
//! bounded pure trees natively. Otherwise retain each suspended caller
//! on the normal return stack and check depth even for immediate leaves.
use super::*;

mod native;
mod traverse;

impl<const TRACE: bool> Machine<'_, TRACE> {
    // A result wider than Word completes the call here. Otherwise
    // resume direct execution at the returned register base and PC.
    #[inline(never)]
    pub(super) fn branch(&mut self, id: u32, arg: i64) -> Run<Option<(usize, usize)>> {
        let code = &self.p.code;
        let entry = self.pc;
        let [
            Instr::Binary(2, cmp, Src::Local(1), Src::Small(bound)),
            Instr::Unless(Src::Local(2), no),
            ..,
        ] = code[entry..]
        else {
            return Ok(Some((0, entry)));
        };
        let callee = &self.p.functions[id as usize];
        if callee.pc != entry
            || callee.arity != 1
            || callee.delayed != 0
            || callee.erased != 0
            || matches!(callee.entry, Entry::Primitive(_))
            || !matches!(cmp, Arithmetic::Less | Arithmetic::Greater | Arithmetic::Eq)
        {
            return Ok(Some((0, entry)));
        }
        // Reuse the entry decision only on ordinary self edges whose
        // root stays fixed, including across suspended sibling calls.
        let parent = self.calls.last().map(|r| r.root);
        let (cost, root) = callee.enter(self.p, id, parent, CallMode::default());
        if parent != Some(root) {
            return Ok(Some((0, entry)));
        }

        let test = |n| {
            let Some(Word::Bit(b)) = Word::whole(n, cmp, bound.into()) else {
                unreachable!()
            };
            (b, if b { entry + 2 } else { no })
        };
        let (condition, mut pc) = test(arg);
        let other = if condition { no } else { entry + 2 };
        if let Some(body) = native::Body::read(self.p, id, pc, other, root) {
            let remaining = self.depth - self.used;
            if let Some(result) = body.run(arg, cmp, condition, bound, remaining) {
                self.words.push(Word::Int(result));
                return Ok(Some((0, body.ret)));
            }
            if let Some(result) = body.wide(arg, cmp, condition, bound, remaining) {
                // Use the normal exit to discharge the root frame and
                // unwind its pending boundaries exactly once.
                self.returned(V::pack(Value::Num(result)))?;
                return Ok(None);
            }
        }
        let regs = &mut self.words;
        let mut base = 0;
        regs.push(Word::Bit(condition));
        while let Instr::Binary(dst, op, x, y) = code[pc] {
            let Some(value) = Word::direct_binary(regs, base, &self.constants, x, op, y) else {
                break;
            };
            match code[pc + 1] {
                Instr::Call {
                    dest,
                    function: Src::Function(f),
                    args,
                    tail: false,
                    edge: Edge::Ordinary,
                } if f == id
                    && dest == dst
                    && dest >= 2
                    && args.count == 1
                    && self.p.operands[args.first as usize] == Src::Local(dst)
                    && let Word::Int(n) = value =>
                {
                    if self.used > self.depth - cost {
                        return Err(RuntimeError::Depth);
                    }
                    let (condition, next) = test(n);
                    let start = base + dest as usize;
                    regs.truncate(start);
                    match code[next] {
                        Instr::Return(Src::Local(1) | Src::Take(1)) => regs.push(value),
                        Instr::Return(Src::Small(k)) => regs.push(Word::Int(k.into())),
                        _ => {
                            self.used += cost;
                            self.calls.push(Return {
                                width: dest,
                                root,
                                pc: pc + 2,
                                cost,
                                boundaries: 0,
                                local: (0, 0),
                            });
                            regs.extend_from_slice(&[
                                Word::Function(id),
                                value,
                                Word::Bit(condition),
                            ]);
                            base = start;
                            pc = next;
                            continue;
                        }
                    }
                    pc += 2;
                }
                Instr::Return(Src::Local(i) | Src::Take(i)) if i == dst && base != 0 => {
                    let frame = self.calls.pop().ok_or(Invalid)?;
                    self.used -= frame.cost;
                    regs.truncate(base + 1);
                    regs[base] = value;
                    base -= frame.width as usize;
                    pc = frame.pc;
                }
                _ => {
                    // Commit only the binary. The next instruction may
                    // be a call with its own entry protocol or an exit
                    // through the original caller's boundaries.
                    regs.truncate(base + dst as usize);
                    regs.push(value);
                    pc += 1;
                    break;
                }
            }
        }
        Ok(Some((base, pc)))
    }
}
