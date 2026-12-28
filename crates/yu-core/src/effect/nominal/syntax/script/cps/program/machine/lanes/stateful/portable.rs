//! All instructions except Commit write private temporary slots. Keep
//! the current item live on failure, even after a successful Store source.
use super::*;

pub(super) fn run<const TRACE: bool>(
    plan: &Plan,
    window: &mut Window,
    mut memory: Memory<'_>,
) -> usize {
    let bank = &mut window.slots;
    for done in 0..window.len {
        bank[ITEM as usize] = window.first + done as i64;
        let mut pc = 0;
        loop {
            let op = plan.code[pc];
            pc += 1;
            match op {
                Op::Binary(dst, op, x, y) => {
                    let (a, b) = (bank[x as usize], bank[y as usize]);
                    let value = match op {
                        Arithmetic::Add => a.checked_add(b),
                        Arithmetic::Sub => a.checked_sub(b),
                        Arithmetic::Mul => a.checked_mul(b),
                        Arithmetic::Eq => Some(i64::from(a == b)),
                        Arithmetic::Less => Some(i64::from(a < b)),
                        Arithmetic::Greater => Some(i64::from(a > b)),
                        _ => None,
                    };
                    let Some(value) = value else {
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
                Op::CompareReal(dst, op, x, y) => {
                    let (a, b) = (bank[x as usize], bank[y as usize]);
                    let Some(v) = super::super::portable::apply(Kind::Real, op, a, b) else {
                        return done;
                    };
                    bank[dst as usize] = v;
                }
                Op::Lookup(dst, which, i) => {
                    let Some(word) = memory[which as usize].get(bank[i as usize]) else {
                        return done;
                    };
                    bank[dst as usize] = word;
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
                    if let Some((which, i, x)) = exit.indexed
                        && memory[which as usize]
                            .write(bank[i as usize], bank[x as usize])
                            .is_none()
                    {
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
    window.len
}
