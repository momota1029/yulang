//! Checked column evaluation. Commit completed blocks only. The Step
//! following Batch already has all operands for continuing one by one.
use super::*;
use columns::{Destination, Input, Op, Plan};
use std::collections::VecDeque;
use value::Sequence;

const WIDTH: usize = 256;
const SCRATCH: usize = 2 * WIDTH;

impl<const TRACE: bool> Machine<'_, TRACE> {
    #[inline(never)]
    pub(super) fn batch(&mut self, plan: &Plan) -> Run<()> {
        let sequence = self.read(plan.sequence)?;
        let Some((input, len)) = Source::from(&sequence) else {
            return Ok(());
        };
        if len == 0 {
            return Ok(());
        }
        let dst = match plan.destination {
            Destination::Map { acc, .. } | Destination::Fold { acc, .. } => {
                self.base + acc as usize
            }
            Destination::State(r) => {
                let Ok(idx) = self.cell(r) else { return Ok(()) };
                idx
            }
        };
        let mapping = matches!(plan.destination, Destination::Map { .. });
        if matches!(input, Source::Reals(_) | Source::Bits(_)) {
            return self.numeric_columns(plan.destination, len);
        }
        let mut acc = if mapping {
            0
        } else if let V::Small(x) = self.regs[dst] {
            x
        } else {
            return self.numeric_columns(plan.destination, len);
        };
        let mut mapped = Vec::new();
        // Each uniform needs only the current block width. Use the rest
        // of the same stack budget for input and intermediate columns.
        // Size the heap fallback to one block, even for a short, wide plan.
        let width = len.min(WIDTH);
        let words = (plan.ops.len() + 1).checked_mul(width).ok_or(Invalid)?;
        let inline = words <= SCRATCH - 2 * width;
        let used = 2 * width + if inline { words } else { 0 };
        let mut local = arrayvec::ArrayVec::<i64, SCRATCH>::new();
        local.extend(std::iter::repeat_n(0, used));
        let (uniforms, space) = local.split_at_mut(2 * width);
        let mut heap;
        let blocks = if inline {
            space
        } else {
            heap = vec![0; words];
            &mut heap[..]
        };

        let mut done = 0;
        while done < len {
            let size = WIDTH.min(len - done);
            if input.fill(done, &mut blocks[..size]).is_none() {
                break;
            }
            let Some(result) = self.calculate(plan, blocks, uniforms, acc, size, &mut mapped)
            else {
                break;
            };
            acc = result;
            done += size;
        }
        if TRACE {
            self.report.batch_elements += done;
            self.report.batch_fallbacks += usize::from(done < len);
            self.report.calls += done * plan.calls;
        }
        if done == 0 {
            return self.numeric_columns(plan.destination, len);
        }
        self.regs[dst] = if !mapping {
            V::Small(acc)
        } else if done == len {
            V::packed(Base::Int, mapped, None)
        } else {
            V::flat(mapped.into_iter().map(V::Small).collect())
        };
        if done == len {
            self.pc = plan.exit;
        } else {
            self.regs[self.base + plan.position as usize] =
                V::Small(i64::try_from(done).map_err(|_| Invalid)?);
        }
        Ok(())
    }

    // A straight-line plan may first encounter a float in the source,
    // the initial value or a uniform operand. Only an untouched loop
    // can enter the general numeric traversal from its first item.
    fn numeric_columns(&mut self, dest: Destination, len: usize) -> Run<()> {
        if len < WIDTH {
            return Ok(());
        }
        match dest {
            Destination::Map { acc, function } => {
                self.traverse_numeric::<true>(Src::Function(function), acc)
            }
            Destination::Fold { acc, function } => {
                self.traverse_numeric::<false>(Src::Function(function), acc)
            }
            Destination::State(_) => Ok(()),
        }
    }

    fn calculate(
        &self,
        plan: &Plan,
        blocks: &mut [i64],
        uniforms: &mut [i64],
        acc: i64,
        size: usize,
        mapped: &mut Vec<i64>,
    ) -> Option<i64> {
        // The last block may be narrower. Column zero and every
        // subsequent definition are overwritten before they are read.
        let (a, b) = uniforms.split_at_mut(size);
        for (i, &Op(op, x, y)) in plan.ops.iter().enumerate() {
            let (sources, target) = blocks.split_at_mut((i + 1) * size);
            let left = self.column(sources, a, x, size)?;
            let right = self.column(sources, b, y, size)?;
            let out = &mut target[..size];
            match op {
                Arithmetic::Add => pair(left, right, out, i64::checked_add)?,
                Arithmetic::Sub => pair(left, right, out, i64::checked_sub)?,
                Arithmetic::Mul => pair(left, right, out, i64::checked_mul)?,
                _ => return None,
            }
        }
        let vals = self.column(blocks, a, plan.output, size)?;
        if let Some((op, reverse)) = plan.reduce {
            match op {
                Arithmetic::Add => reduce(vals, acc, i64::checked_add),
                Arithmetic::Mul => reduce(vals, acc, i64::checked_mul),
                Arithmetic::Sub if reverse => reduce(vals, acc, |a, x| x.checked_sub(a)),
                Arithmetic::Sub => reduce(vals, acc, i64::checked_sub),
                _ => None,
            }
        } else if matches!(plan.destination, Destination::Map { .. }) {
            mapped.extend_from_slice(vals);
            Some(acc)
        } else {
            vals.last().copied()
        }
    }

    fn column<'a>(
        &self,
        columns: &'a [i64],
        fill: &'a mut [i64],
        x: Input,
        n: usize,
    ) -> Option<&'a [i64]> {
        match x {
            Input::Column(i) => columns.get(i.checked_mul(n)?..)?.get(..n),
            Input::Uniform(src) => {
                let V::Small(x) = self.read(src).ok()? else {
                    return None;
                };
                fill[..n].fill(x);
                Some(&fill[..n])
            }
            Input::Acc => None,
        }
    }
}

#[inline(always)]
fn pair(a: &[i64], b: &[i64], out: &mut [i64], op: impl Fn(i64, i64) -> Option<i64>) -> Option<()> {
    for ((&x, &y), z) in a.iter().zip(b).zip(out) {
        *z = op(x, y)?;
    }
    Some(())
}

#[inline(always)]
fn reduce(xs: &[i64], init: i64, op: impl Fn(i64, i64) -> Option<i64>) -> Option<i64> {
    xs.iter().copied().try_fold(init, op)
}

pub(super) enum Source<'a> {
    Flat(&'a VecDeque<V>, usize),
    Words(&'a [i64]),
    Reals(&'a [i64]),
    Bits(&'a [i64]),
    Range(i64),
}

impl<'a> Source<'a> {
    pub(super) fn from(v: &'a V) -> Option<(Self, usize)> {
        match v {
            V::Empty => Some((Self::Words(&[]), 0)),
            V::List(offset, seq) => {
                let skip = *offset as usize;
                let end = seq.len();
                match seq.storage() {
                    Sequence::One(..)
                    | Sequence::Block(..)
                    | Sequence::Rows(_)
                    | Sequence::Prefix { .. } => None,
                    Sequence::Packed(v) => {
                        let (base, words) = v.vector()?;
                        let xs = words.get(skip..end)?;
                        let source = match base {
                            Base::Int => Self::Words(xs),
                            Base::Float => Self::Reals(xs),
                            Base::Bool => Self::Bits(xs),
                            _ => return None,
                        };
                        Some((source, xs.len()))
                    }
                    Sequence::Flat(xs, _) => Some((Self::Flat(xs, skip), end - skip)),
                    Sequence::Range { first, .. } => {
                        let start = i64::try_from(first).ok()?.checked_add(i64::from(*offset))?;
                        Some((Self::Range(start), end - skip))
                    }
                }
            }
            V::Range(span) => {
                let value::Interval::Small(span) = &**span else {
                    return None;
                };
                Some((
                    Self::Range(span.first),
                    usize::try_from(span.count()?).ok()?,
                ))
            }
            _ => None,
        }
    }

    pub(super) fn word(&self, i: usize) -> Option<direct::Word> {
        use direct::Word;
        match self {
            Self::Flat(xs, skip) => Word::number(&xs[skip + i]),
            Self::Words(xs) => Some(Word::Int(xs[i])),
            Self::Reals(xs) => Some(Word::Float(xs[i] as u64)),
            Self::Bits(xs) => Some(Word::Bit(xs[i] != 0)),
            Self::Range(first) => Some(Word::Int(first.checked_add(i64::try_from(i).ok()?)?)),
        }
    }

    fn fill(&self, done: usize, target: &mut [i64]) -> Option<()> {
        match self {
            Self::Words(xs) => target.copy_from_slice(&xs[done..done + target.len()]),
            Self::Reals(_) | Self::Bits(_) => return None,
            Self::Flat(xs, skip) => {
                let from = skip + done;
                let to = from + target.len();
                for (slot, x) in target.iter_mut().zip(xs.range(from..to)) {
                    let V::Small(v) = x else { return None };
                    *slot = *v;
                }
            }
            Self::Range(first) => {
                let start = first.checked_add(i64::try_from(done).ok()?)?;
                start.checked_add((target.len() - 1) as i64)?;
                for (i, slot) in target.iter_mut().enumerate() {
                    *slot = start + i as i64;
                }
            }
        }
        Some(())
    }
}
