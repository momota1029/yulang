//! Decode a recurring path through a strict integer tail call once.
//! Scratch values never escape a failing step. Only complete calls
//! advance the parameter window (RegisterCalls.checked_block).
use super::*;
use crate::effect::nominal::syntax::script::cps::program::series::Batch;
use num_bigint::BigInt;
#[cfg(all(feature = "jit", target_pointer_width = "64"))]
mod native;
#[cfg(all(feature = "jit", target_pointer_width = "64"))]
pub(in super::super) use native::Cache;
pub(super) mod recur;
mod sum;
#[cfg(test)]
mod tests;

#[derive(Clone, Copy)]
enum Op {
    Add,
    Sub,
    Mul,
    Divide(real::IntegerDivision),
    Guard(Arithmetic, bool),
}

struct Step {
    op: Op,
    x: u8,
    y: u8,
    dst: u8,
}

// Slot numbers fit in one byte. Parameters occupy the first slots,
// followed by immutable immediates and a fresh slot per operation.
struct Path {
    values: [i64; 256],
    ops: SmallVec<[Step; 16]>,
    args: SmallVec<[u8; 4]>,
    width: usize,
    primitives: usize,
}

pub(super) fn repeat<const TRACE: bool>(
    p: &Program,
    start: usize,
    end: usize,
    regs: &mut [Word],
    base: usize,
    #[cfg(all(feature = "jit", target_pointer_width = "64"))] lanes: &mut Option<
        Box<lanes::Engine>,
    >,
    report: &mut Report,
) -> Option<Vec<BigInt>> {
    let params = regs.get_mut(1..)?;
    let mut path = Path::read(p, start, end, params)?;
    let count = match sum::run::<TRACE>(&mut path) {
        Some(Batch::Wide(values)) => return Some(values),
        Some(Batch::Checked(n)) => n,
        None => {
            #[cfg(all(feature = "jit", target_pointer_width = "64"))]
            {
                native::run::<TRACE>(&mut path, start, end, lanes)
            }
            #[cfg(not(all(feature = "jit", target_pointer_width = "64")))]
            {
                path.portable::<TRACE>()
            }
        }
    };
    for (word, &x) in params.iter_mut().zip(&path.values) {
        *word = Word::Int(x);
    }
    if TRACE && count > 0 {
        report.max_registers = report.max_registers.max(base + path.width);
        report.direct += count;
        report.tails += count;
        report.calls += count * (1 + path.primitives);
        report.primitives += count * path.primitives;
    }
    None
}

impl Path {
    fn portable<const TRACE: bool>(&mut self) -> usize {
        let mut count = 0;
        while self.advance().is_some() {
            if TRACE {
                count += 1;
            }
        }
        count
    }

    #[inline]
    fn advance(&mut self) -> Option<()> {
        let values = &mut self.values;
        for step in &self.ops {
            let x = values[step.x as usize];
            let y = values[step.y as usize];
            values[step.dst as usize] = match step.op {
                Op::Add => x.checked_add(y)?,
                Op::Sub => x.checked_sub(y)?,
                Op::Mul => x.checked_mul(y)?,
                Op::Divide(kind) => kind.checked(x, y)?,
                Op::Guard(test, expected) => {
                    let actual = match test {
                        Arithmetic::Eq => x == y,
                        Arithmetic::Less => x < y,
                        Arithmetic::Greater => x > y,
                        _ => unreachable!(),
                    };
                    if actual != expected {
                        return None;
                    }
                    continue;
                }
            }
        }
        // Evaluate every argument before replacing any of them.
        let mut next = [0; 4];
        for (slot, &src) in next.iter_mut().zip(&self.args) {
            *slot = values[src as usize];
        }
        values[..self.args.len()].copy_from_slice(&next[..self.args.len()]);
        Some(())
    }

    fn read(p: &Program, mut pc: usize, end: usize, params: &[Word]) -> Option<Self> {
        if !(1..=4).contains(&params.len()) || end.checked_sub(pc)? > 32 {
            return None;
        }
        let mut path = Self {
            values: [0; 256],
            ops: SmallVec::new(),
            args: SmallVec::new(),
            width: params.len() + 1,
            primitives: 0,
        };
        let mut slots = SmallVec::<[u8; 16]>::new();
        for &word in params {
            let Word::Int(n) = word else { return None };
            path.values[slots.len()] = n;
            slots.push(slots.len() as u8);
        }
        let mut free = params.len() as u8;
        while pc <= end {
            let mut read = |x| match x {
                Src::Local(i) | Src::Take(i) => slots.get(i.checked_sub(1)? as usize).copied(),
                Src::Small(n) => {
                    let slot = free;
                    free = free.checked_add(1)?;
                    path.values[slot as usize] = i64::from(n);
                    Some(slot)
                }
                _ => None,
            };
            let (dst, op, x, y) = match p.code[pc] {
                Instr::Call { args, .. } if pc == end => {
                    for &x in args.slice(p) {
                        path.args.push(read(x)?);
                    }
                    return (path.args.len() == params.len()).then_some(path);
                }
                Instr::Binary(dst, op, x, y) => {
                    let op = match op {
                        Arithmetic::Add => Op::Add,
                        Arithmetic::Sub => Op::Sub,
                        Arithmetic::Mul => Op::Mul,
                        Arithmetic::Div => return None,
                        test => {
                            let Instr::Unless(Src::Local(i), to) = p.code[pc + 1] else {
                                return None;
                            };
                            if i != dst || to <= pc + 1 {
                                return None;
                            }
                            let fallthrough = to > end;
                            pc = if fallthrough { pc + 1 } else { to - 1 };
                            Op::Guard(test, fallthrough)
                        }
                    };
                    (dst, op, read(x)?, read(y)?)
                }
                Instr::Primitive(dst, Builtin::Native(op), args, _) => {
                    let &[x, y] = args.slice(p) else { return None };
                    path.primitives += 1;
                    (
                        dst,
                        Op::Divide(real::IntegerDivision::primitive(op)?),
                        read(x)?,
                        read(y)?,
                    )
                }
                _ => return None,
            };
            let i = dst.checked_sub(1)? as usize;
            if i > slots.len() {
                return None;
            }
            slots.truncate(i);
            path.width = path.width.max(i + 2);
            // A branch consumes its predicate. Do not make its boolean
            // result available as an integer to subsequent instructions.
            if !matches!(op, Op::Guard(..)) {
                slots.push(free);
            }
            path.ops.push(Step {
                op,
                x,
                y,
                dst: free,
            });
            free = free.checked_add(1)?;
            pc += 1;
        }
        None
    }
}
