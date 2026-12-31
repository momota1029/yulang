//! All instructions except Commit write private temporary slots. Keep
//! the current item live on failure, even after a successful Store source.
use super::*;

pub(super) fn run<const TRACE: bool>(
    plan: &Plan,
    window: &mut Window,
    memory: &mut (impl Storage + ?Sized),
    rows: std::ops::Range<usize>,
) -> usize {
    let bank = &mut window.slots;
    let end = rows.end;
    for done in rows {
        bank[ITEM as usize] = window.first + done as i64;
        let mut pc = 0;
        loop {
            let op = plan.code[pc];
            pc += 1;
            match op {
                Op::Binary(dst, kind, op, x, y) => {
                    let (a, b) = (bank[x as usize], bank[y as usize]);
                    let Some(value) = super::super::portable::apply(kind, op, a, b) else {
                        return done;
                    };
                    bank[dst as usize] = value;
                }
                Op::Division(dst, op, x, y) => {
                    let Some(v) = op.checked(bank[x as usize], bank[y as usize]) else {
                        return done;
                    };
                    bank[dst as usize] = v;
                }
                Op::Compare(c, skip) => {
                    let (a, b) = (bank[c.x as usize], bank[c.y as usize]);
                    let real = |x| f64::from_bits(x as u64);
                    let mut bit = i64::from(match c.test {
                        Predicate::WordEqual => a == b,
                        Predicate::WordLess => a < b,
                        Predicate::RealEqual => real(a) == real(b),
                        Predicate::RealLess => real(a) < real(b),
                    });
                    // ComparedBranch.branch: materialize both values
                    // before branching, even if one is used only later.
                    bank[c.dst as usize] = bit;
                    if let Some(dst) = c.inverse {
                        bit ^= 1;
                        bank[dst.get() as usize] = bit;
                    }
                    if skip != 0 && bit == 0 {
                        pc = skip as usize;
                    }
                }
                Op::Lookup(dst, which, i) => {
                    let index = bank[i as usize];
                    if memory.lookup(bank, dst, which, index).is_none() {
                        return done;
                    }
                }
                Op::Forward(dst, i, at, new, old) => {
                    let src = if bank[i as usize] == bank[at as usize] {
                        new
                    } else {
                        old
                    };
                    bank[dst as usize] = bank[src as usize];
                }
                Op::Not(dst, bit) => bank[dst as usize] = bank[bit as usize] ^ 1,
                Op::Unless(c, no) => {
                    if bank[c as usize] == 0 {
                        pc = no as usize;
                    }
                }
                Op::Stop => return done,
                Op::Commit(exit) => {
                    let exit = &plan.exits[exit as usize];
                    if memory.commit(bank, exit).is_none() {
                        return done;
                    }
                    if TRACE {
                        bank[PRIMITIVES as usize] += exit.calls as i64;
                    }
                    match exit.writes.as_slice() {
                        [] => (),
                        &[(dst, x)] => bank[dst as usize] = bank[x as usize],
                        &[(a, x), (b, y)] => {
                            let (u, v) = (bank[x as usize], bank[y as usize]);
                            bank[a as usize] = u;
                            bank[b as usize] = v;
                        }
                        changes => {
                            let mut next = [0; MAX_FIELDS];
                            for (value, &(_, src)) in next.iter_mut().zip(changes) {
                                *value = bank[src as usize];
                            }
                            for (value, &(dst, _)) in next.into_iter().zip(changes) {
                                bank[dst as usize] = value;
                            }
                        }
                    }
                    break;
                }
            }
        }
    }
    end
}

// The plan fixes the storage layout before entering the loop. A read
// defines one contiguous group of slots and a failed commit writes nothing.
pub(super) trait Storage {
    fn lookup(&self, bank: &mut Bank, dst: Slot, which: Slot, index: i64) -> Option<()>;
    fn commit(&mut self, bank: &mut Bank, exit: &Exit) -> Option<()>;
}

impl Storage for [memory::Column<'_>] {
    #[inline]
    fn lookup(&self, bank: &mut Bank, dst: Slot, which: Slot, index: i64) -> Option<()> {
        bank[dst as usize] = self[which as usize].get(index)?;
        Some(())
    }

    // Every completed iteration takes this branch, even when there
    // is no indexed store. Keep the single dense write in run as well.
    #[inline(always)]
    fn commit(&mut self, bank: &mut Bank, exit: &Exit) -> Option<()> {
        match exit.indexed {
            Some(Indexed::One(which, i, x)) => {
                self[which as usize].write(bank[i as usize], bank[x as usize])
            }
            Some(Indexed::Many(stores)) => memory::commit_many(self, bank, stores.as_slice()),
            Some(Indexed::Range(fill)) => fill.commit(bank, self),
            None => Some(()),
        }
    }
}

impl Fill {
    fn commit(self, bank: &mut Bank, memory: &mut [memory::Column<'_>]) -> Option<()> {
        let word = |slot: Slot| bank[slot as usize];
        let first = word(self.first);
        let end = word(self.end);
        if first > end || (!self.inclusive && first == end) {
            return Some(());
        }
        let last = end - i64::from(!self.inclusive);
        let n = last.checked_sub(first)?.checked_add(1)?;
        let count = word(self.count).checked_add(n)?;
        if count > MAX_CELLS as i64 {
            return None;
        }
        let stride = word(self.stride);
        let start = first.checked_mul(stride)?;
        let finish = last.checked_mul(stride)?;
        let col = &mut memory[self.column as usize];
        let value = word(self.value);
        // StridedWrites.endpoints: the last index and a successful
        // first write suffice even for a decreasing or constant index.
        col.get(finish)?;
        col.expand_uniform()?;
        col.write(start, value)?;
        let memory::Column::Write(xs) = col else {
            unreachable!()
        };
        let mut at = start;
        for _ in 1..n {
            at += stride;
            xs[at as usize] = value;
        }
        bank[self.count as usize] = count;
        Some(())
    }
}
