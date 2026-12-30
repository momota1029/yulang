//! Join each branch in fresh result slots. An abort gives up the
//! checked block only if execution actually selects that arm.
use super::*;

pub(super) enum Exit {
    Next(usize),
    Done(Plan),
}

impl Builder<'_> {
    pub(super) fn finish(&mut self, pc: usize, op: Instr) -> Option<Exit> {
        let result = match op {
            Instr::Leave(Src::Unit) | Instr::Store(..) | Instr::Send(..)
                if self.stack.is_empty() =>
            {
                self.loop_result(pc, op)?
            }
            Instr::Return(x) => {
                let value = self.read(x)?;
                if self.selecting() {
                    let pair = self.selection(value)?;
                    return self.leave(pair);
                }
                if let Name::Fields(fields) = value {
                    let start = fields.first as usize;
                    let mut positions = SmallVec::new();
                    for v in &self.captures[start..start + fields.count as usize] {
                        positions.push(v.index()?);
                    }
                    return self.leave(Output {
                        tuple: true,
                        positions,
                    });
                }
                if let Some(i) = value.index() {
                    Output {
                        tuple: false,
                        positions: smallvec![i],
                    }
                } else if self.up.is_some() {
                    return Some(Exit::Next(self.returned_function(value)?));
                } else {
                    return None;
                }
            }
            Instr::Primitive(_, Builtin::Abort, ..) if self.up.is_some() => {
                // The remainder of this arm is unreachable. Keep
                // the other arm's ordinary return available.
                self.ops.push(Op::Stop);
                Output {
                    tuple: false,
                    positions: smallvec![self.slot()?],
                }
            }
            Instr::Build(_, product) if self.stack.is_empty() || self.traversal.is_some() => {
                let Product::Tuple(fields) = self.p.products[product as usize] else {
                    return None;
                };
                if fields.count as usize > SLOTS {
                    return None;
                }
                let mut positions = SmallVec::new();
                for &src in fields.slice(self.p) {
                    positions.push(self.read(src)?.index()?);
                }
                Output {
                    tuple: true,
                    positions,
                }
            }
            _ => return None,
        };
        self.leave(result)
    }

    // Finish an arm, or an entire inlined call. A branch owns the
    // return of its own entry only, never a nested call's return.
    // Patching jumps after both exits keeps every edge forward.
    fn leave(&mut self, mut out: Output) -> Option<Exit> {
        while self
            .branches
            .last()
            .is_some_and(|b| b.depth == self.stack.len())
        {
            let Branch {
                test,
                depth,
                patch,
                arm,
            } = self.branches.pop()?;
            match arm {
                Arm::First { saved, other } => {
                    // The common slots are disjoint from both arms,
                    // even if the result swaps or repeats operands.
                    for pos in &mut out.positions {
                        let dst = self.slot()?;
                        self.ops.push(Op::Copy(dst, *pos));
                        *pos = dst;
                    }
                    let end = self.ops.len();
                    self.ops.push(Op::Jump(0));
                    let to = u16::try_from(self.ops.len()).ok()?;
                    let Op::Unless(_, target) = &mut self.ops[patch] else {
                        return None;
                    };
                    *target = to;
                    self.branches.push(Branch {
                        test,
                        depth,
                        patch: end,
                        arm: Arm::Second(out),
                    });
                    self.locals.truncate(self.base);
                    self.locals.extend(saved);
                    return Some(Exit::Next(other));
                }
                Arm::Second(common) => {
                    if common.tuple != out.tuple || common.positions.len() != out.positions.len() {
                        return None;
                    }
                    for (&dst, &src) in common.positions.iter().zip(&out.positions) {
                        self.ops.push(Op::Copy(dst, src));
                    }
                    self.ops[patch] = Op::Jump(u16::try_from(self.ops.len()).ok()?);
                    out = common;
                }
            }
        }
        let Some((parent, next)) = self.stack.pop() else {
            if self.ops.is_empty() && self.traversal.is_none() {
                return None;
            }
            return Some(Exit::Done(Plan {
                ops: std::mem::take(&mut self.ops).into_boxed_slice(),
                outputs: out.positions.into_boxed_slice(),
                tuple: out.tuple,
            }));
        };
        if self.stack.is_empty() && self.traversal.is_some() {
            self.end_reduction(&mut out)?;
        }
        self.locals.truncate(self.base);
        let value = if out.tuple {
            let fields: SmallVec<[Name; 4]> =
                out.positions.iter().copied().map(Name::Value).collect();
            self.fields(&fields)?
        } else {
            Name::Value(out.positions[0])
        };
        self.locals.push(value);
        self.base = parent;
        Some(Exit::Next(next))
    }
}
