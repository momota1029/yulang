//! Recognize independent monotone updates on one back edge. Every
//! instruction on the edge must contribute to the simultaneous update.
use super::*;

#[derive(Debug)]
pub(in super::super::super) struct Batch {
    pub counter: usize,
    pub deltas: Box<[(usize, Delta)]>,
}

#[derive(Debug, Clone, Copy)]
pub(in super::super::super) enum Delta {
    Constant(i64),
    Counter(i64),
}

fn local(x: Src) -> Option<u32> {
    match x {
        Src::Local(i) | Src::Take(i) => Some(i),
        _ => None,
    }
}

impl Batch {
    pub(super) fn recognize(p: &Program, steps: &[Step]) -> Option<Self> {
        let Step::Eval(pc, branch) = steps[0] else {
            return None;
        };
        let Instr::Binary(d, Arithmetic::Eq, x, Src::Small(0)) = p.code[pc] else {
            return None;
        };
        let counter = local(x)?;
        let Step::Unless(test, _, mut body) = steps[branch] else {
            return None;
        };
        if local(test) != Some(d) {
            return None;
        }
        let mut updates = SmallVec::<[(u32, u32, Delta); LIMIT]>::new();
        while let Step::Eval(pc, next) = steps[body] {
            let Instr::Binary(dst, op, x, y) = p.code[pc] else {
                return None;
            };
            if updates.len() >= LIMIT || updates.last().is_some_and(|u| u.0 >= dst) {
                return None;
            }
            let sign = match op {
                Arithmetic::Add => 1,
                Arithmetic::Sub => -1,
                _ => return None,
            };
            let delta = match y {
                Src::Small(n) => Delta::Constant(sign * i64::from(n)),
                _ if local(y) == Some(counter) => Delta::Counter(sign),
                _ => return None,
            };
            updates.push((dst, local(x)?, delta));
            body = next;
        }
        let Step::Tail {
            args,
            edge: Edge::Ordinary,
            next: 0,
            ..
        } = steps[body]
        else {
            return None;
        };
        if counter > args.count {
            return None;
        }
        let mut deltas = Vec::new();
        for (i, &src) in args.slice(p).iter().enumerate() {
            let slot = i as u32 + 1;
            let from = local(src)?;
            if from == slot {
                if slot == counter {
                    return None;
                }
                continue;
            }
            let j = updates
                .iter()
                .position(|&(dst, input, _)| dst == from && input == slot)?;
            let delta = updates.swap_remove(j).2;
            if slot == counter {
                if !matches!(delta, Delta::Constant(-1)) {
                    return None;
                }
            } else {
                deltas.push((slot as usize, delta));
            }
        }
        if !updates.is_empty() {
            return None;
        }
        Some(Self {
            counter: counter as usize,
            deltas: deltas.into(),
        })
    }
}
