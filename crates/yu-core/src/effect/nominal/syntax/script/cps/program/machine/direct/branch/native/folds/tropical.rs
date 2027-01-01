//! Read a strict integer fold as a simultaneous min-plus or max-plus
//! transition. No assumption is made about the unchosen branch.
use super::*;

mod weights;
use weights::{DIM, Extreme, Row};

const SLOTS: usize = 24;
const INSTRUCTIONS: usize = 64;

#[inline(never)]
pub(super) fn run(p: &Program, mut pc: usize, seed: &V, first: i64, len: usize) -> Option<V> {
    let end = p.code.len().min(pc + INSTRUCTIONS);
    let code = &p.code[..end];
    let mut cells = [0i128; DIM];
    cells[1] = i128::from(first);
    let mut rows = [Row::EMPTY; DIM];
    rows[0] = Row::term(0, 0);
    rows[1] = Row::term(1, 1);
    let mut frame = Frame {
        slots: [Row::EMPTY; SLOTS],
        top: 3,
    };
    frame.slots[2] = Row::term(1, 0);
    let tuple = matches!(seed, V::Tuple(_, false));
    let n = if let V::Tuple(items, false) = seed {
        let Instr::Unpack(3, src, n) = *code.get(pc)? else {
            return None;
        };
        let n = n as usize;
        if slot(src)? != 1 || !(2..=series::WIDTH).contains(&n) || items.len() != n {
            return None;
        }
        for (j, item) in items.iter().enumerate() {
            cells[2 + j] = number(item)?;
            frame.slots[3 + j] = Row::term(2 + j, 0);
        }
        frame.top += n;
        pc += 1;
        n
    } else {
        cells[2] = number(seed)?;
        frame.slots[1] = Row::term(2, 0);
        1
    };
    let bottom = frame.top;
    let mut direction = None;
    loop {
        match *code.get(pc)? {
            Instr::Binary(dst, op @ (Arithmetic::Less | Arithmetic::Greater), a, b) => {
                let lhs = frame.read(a)?;
                let rhs = frame.read(b)?;
                let dst = dst as usize;
                if !(bottom..=frame.top).contains(&dst) {
                    return None;
                }
                let (yes, no, join) = frame.arms(code, pc, dst)?;
                let direct = if (yes, no) == (lhs, rhs) {
                    true
                } else if (yes, no) == (rhs, lhs) {
                    false
                } else {
                    return None;
                };
                let f = if direct == (op == Arithmetic::Less) {
                    Extreme::Min
                } else {
                    Extreme::Max
                };
                if direction.replace(f).is_some_and(|prev| prev != f) {
                    return None;
                }
                let value = f.select(lhs, rhs);
                match join {
                    Some(next) => {
                        frame.put(dst, value)?;
                        pc = next;
                    }
                    None if !tuple => {
                        rows[2] = value;
                        break;
                    }
                    _ => return None,
                }
            }
            Instr::Build(dst, j) if tuple => {
                let Instr::Return(ret) = *code.get(pc + 1)? else {
                    return None;
                };
                let Product::Tuple(xs) = p.products[j as usize] else {
                    return None;
                };
                let xs = xs.slice(p);
                if xs.len() != n || slot(ret)? != dst {
                    return None;
                }
                for (row, &src) in rows[2..].iter_mut().zip(xs) {
                    *row = frame.read(src)?;
                }
                break;
            }
            Instr::Return(x) if !tuple => {
                rows[2] = frame.read(x)?;
                break;
            }
            op => {
                frame.simple(op, bottom)?;
                pc += 1;
            }
        }
    }
    let out = direction?.run(rows, n + 2, cells, len)?;
    let pack = |x: i128| V::pack(Value::Num(x.into()));
    Some(if tuple {
        V::components(out[2..2 + n].iter().copied().map(pack).collect())
    } else {
        pack(out[2])
    })
}

fn number(v: &V) -> Option<i128> {
    match v {
        V::Small(x) => Some(i128::from(*x)),
        V::Scalar(x) => {
            let Value::Num(x) = &**x else { return None };
            i128::try_from(x).ok()
        }
        _ => None,
    }
}

struct Frame {
    slots: [Row; SLOTS],
    top: usize,
}

impl Frame {
    fn read(&self, src: Src) -> Option<Row> {
        if let Src::Small(k) = src {
            return Some(Row::term(0, k.into()));
        }
        let x = *self.slots[..self.top].get(slot(src)? as usize)?;
        (x != Row::EMPTY).then_some(x)
    }

    fn put(&mut self, dst: usize, value: Row) -> Option<()> {
        *self.slots.get_mut(dst)? = value;
        self.top = dst + 1;
        Some(())
    }

    fn simple(&mut self, instr: Instr, bottom: usize) -> Option<()> {
        let (dst, value) = match instr {
            Instr::Copy(dst, x) => (dst, self.read(x)?),
            Instr::Binary(dst, Arithmetic::Add, x, y) => {
                let (a, b) = (self.read(x)?, self.read(y)?);
                let row = if let Some(k) = b.constant() {
                    a.shift(k)?
                } else {
                    b.shift(a.constant()?)?
                };
                (dst, row)
            }
            Instr::Binary(dst, Arithmetic::Sub, x, y) => (
                dst,
                self.read(x)?
                    .shift(self.read(y)?.constant()?.checked_neg()?)?,
            ),
            _ => return None,
        };
        let dst = dst as usize;
        if !(bottom..=self.top).contains(&dst) {
            return None;
        }
        self.put(dst, value)
    }

    // The front end reuses the comparison's register in both arms.
    // Drop those temporaries on entry and never read the other arm's
    // result. Tail propagation may have copied a Return over the jump.
    fn arms(&mut self, code: &[Instr], pc: usize, dst: usize) -> Option<(Row, Row, Option<usize>)> {
        let Instr::Unless(test, no) = *code.get(pc + 1)? else {
            return None;
        };
        if slot(test)? as usize != dst || no <= pc + 2 {
            return None;
        }
        if let Instr::Jump(join) = *code.get(no - 1)? {
            if join <= no {
                return None;
            }
            let mut arm = |ops: &[Instr]| {
                self.top = dst;
                for &op in ops {
                    self.simple(op, dst)?;
                }
                (self.top == dst + 1).then(|| self.slots[dst])
            };
            let y = arm(code.get(pc + 2..no - 1)?)?;
            let n = arm(code.get(no..join)?)?;
            Some((y, n, Some(join)))
        } else {
            let mut tail = |ops: &[Instr]| {
                self.top = dst;
                for &op in ops {
                    if let Instr::Return(x) = op {
                        return self.read(x);
                    }
                    self.simple(op, dst)?;
                }
                None
            };
            let y = tail(code.get(pc + 2..no)?)?;
            let n = tail(code.get(no..)?)?;
            Some((y, n, None))
        }
    }
}

#[cfg(test)]
mod tests;
