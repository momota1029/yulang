//! A straight-line iteration with one append reads the current prefix
//! and produces the next element and the next parameters. Grow the private
//! vector only after all scalar checks in the row have passed.
use super::*;

const OPS: usize = 12;
const PARAMS: usize = 4;

// Keep the temporary block and its drop paths out of the interpreter's
// stack frame. None declines before mutation. A failed run, Some(None),
// must discard the private state instead of interpreting the loop twice.
#[inline(never)]
pub(in super::super) fn try_run(
    body: &Template,
    prepared: &Prepared,
    values: &[i64],
    start: i64,
    len: usize,
    state: &mut [i64],
    buffer: &mut memory::Buffer,
) -> Option<Option<Outcome>> {
    if body.can_break
        || body.stop.is_some()
        || !matches!(body.arrays.as_slice(), [a] if a.writes == 1 && a.pushes == 1)
    {
        return None;
    }
    let block = Append::bind(&body.plan, prepared, values, start, buffer.len())?;
    Some(block.run(start, len, values, state, buffer))
}

struct Append {
    index: u8,
    reads: SmallVec<[(u8, usize); 4]>,
    lengths: SmallVec<[(u8, usize); 2]>,
    arithmetic: SmallVec<[Step; OPS]>,
    value: u8,
    transfer: SmallVec<[(u8, u8); PARAMS]>,
}

impl Append {
    // Rebind to this invocation: offsets, length and even whether a
    // read consumes the value just appended may change between calls.
    #[inline(never)]
    fn bind(plan: &Plan, p: &Prepared, values: &[i64], start: i64, initial: usize) -> Option<Self> {
        if !plan.mapped.is_empty()
            || plan.nodes.len() > 256
            || p.code.len() > OPS
            || p.carried.len() != plan.outputs.len()
            || p.carried.len() > PARAMS
        {
            return None;
        }
        let mut slots = [0u8; 256];
        let mut positions = [None; 256];
        for (i, x) in slots[..plan.nodes.len()].iter_mut().enumerate() {
            *x = i as u8;
            positions[i] = match plan.nodes[i].op {
                Op::Constant(_) | Op::Input(_) => Some(Position::Fixed(values[i])),
                Op::Index => Some(Position::Row(start)),
                _ => None,
            };
        }
        let mut reads = SmallVec::<[(u8, usize); 4]>::new();
        let mut lengths = SmallVec::<[(u8, usize); 2]>::new();
        let mut arithmetic = SmallVec::new();
        let mut value = None;
        for &(id, op) in &p.code {
            let dst = u8::try_from(id).ok()?;
            match op {
                Code::Push(0, src) if value.is_none() => value = Some(slots[src as usize]),
                Code::Peek(0, src) => {
                    let Position::Row(at) = positions[src as usize]? else {
                        return None;
                    };
                    let at = usize::try_from(at).ok()?;
                    // At row j the old length is initial+j and this read
                    // addresses at+j. Only a preceding push owns equality.
                    if at < initial && reads.len() < reads.capacity() {
                        reads.push((dst, at));
                    } else if at == initial {
                        slots[id as usize] = value?;
                    } else {
                        return None;
                    }
                }
                Code::Size(0) if lengths.len() < lengths.capacity() => {
                    let n = initial + usize::from(value.is_some());
                    positions[id as usize] = Some(Position::Row(i64::try_from(n).ok()?));
                    lengths.push((dst, n));
                }
                _ => {
                    positions[id as usize] = Position::derive(op, &positions);
                    arithmetic.push(Step::decode(id, op, &|i| slots.get(i).copied())?);
                }
            }
        }
        let mut transfer = SmallVec::new();
        for (j, &(id, slot)) in p.carried.iter().enumerate() {
            if slot != j {
                return None;
            }
            transfer.push((slots[id], slots[plan.outputs[j]]));
        }
        Some(Self {
            index: p.index as u8,
            reads,
            lengths,
            arithmetic,
            value: value?,
            transfer,
        })
    }

    #[inline(never)]
    fn run(
        &self,
        start: i64,
        len: usize,
        values: &[i64],
        state: &mut [i64],
        buffer: &mut memory::Buffer,
    ) -> Option<Outcome> {
        if state.len() != self.transfer.len() {
            return None;
        }
        let words = buffer.append_window(len)?;
        let mut bank: Bank = [0; 256];
        bank[..values.len()].copy_from_slice(values);
        for j in 0..len {
            bank[self.index as usize] = start + j as i64;
            for &(dst, at) in &self.reads {
                bank[dst as usize] = words[at + j];
            }
            for &(dst, n) in &self.lengths {
                bank[dst as usize] = (n + j) as i64;
            }
            for (&(dst, _), &x) in self.transfer.iter().zip(state.iter()) {
                bank[dst as usize] = x;
            }
            Step::run(&self.arithmetic, &mut bank)?;
            words.push(bank[self.value as usize]);
            for (&(_, src), dst) in self.transfer.iter().zip(state.iter_mut()) {
                *dst = bank[src as usize];
            }
        }
        Some(Outcome::Done)
    }
}

// Row(a) denotes a+j at iteration j. The original arithmetic remains
// in the block, so even a later overflow abandons the private result.
#[derive(Clone, Copy)]
enum Position {
    Fixed(i64),
    Row(i64),
}

impl Position {
    fn derive(op: Code, positions: &[Option<Self>]) -> Option<Self> {
        use Position::*;
        let at = |i: u16| positions[i as usize];
        match op {
            Code::Add(a, b) => match (at(a)?, at(b)?) {
                (Row(x), Fixed(y)) | (Fixed(y), Row(x)) => Some(Row(x.checked_add(y)?)),
                (Fixed(x), Fixed(y)) => Some(Fixed(x.checked_add(y)?)),
                _ => None,
            },
            Code::Sub(a, b) => match (at(a)?, at(b)?) {
                (Row(x), Fixed(y)) => Some(Row(x.checked_sub(y)?)),
                (Fixed(x), Fixed(y)) | (Row(x), Row(y)) => Some(Fixed(x.checked_sub(y)?)),
                _ => None,
            },
            _ => None,
        }
    }
}

#[cfg(test)]
mod tests;
