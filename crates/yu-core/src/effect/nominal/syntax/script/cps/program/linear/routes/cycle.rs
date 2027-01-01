//! Compose one traversal in SSA order, including the permutations at
//! strict calls. The distinguished parameter is transported by the graph
//! and never occurs as an operand of an arithmetic instruction.
use super::super::super::series::{Input, Series};
use super::*;

#[derive(Debug)]
pub(in super::super::super) struct Cycle {
    pub counter: usize,
    pub edges: SmallVec<[(u32, usize, Edge); 2]>,
    pub series: Series,
}

fn local(x: Src) -> Option<usize> {
    match x {
        Src::Local(i) | Src::Take(i) => Some(i as usize),
        _ => None,
    }
}

impl Cycle {
    pub(super) fn read(
        p: &Program,
        steps: &[Step],
        width: usize,
        shot: usize,
    ) -> Option<Box<Self>> {
        let mut code = Series::default();
        let mut edges = SmallVec::<[_; 2]>::new();
        let mut args = SmallVec::<[Input; LIMIT]>::new();
        // Preserve source positions while composing calls. The graph
        // forbids reading the shot, so only numeric inputs need columns.
        for i in 0..width {
            args.push(if i == shot {
                Input::Literal(0)
            } else {
                Input::Slot((i - usize::from(i > shot)) as u8)
            });
        }
        let mut previous = None;
        let mut counter = 0;
        let mut at = 0;
        loop {
            let Step::Eval(pc, branch) = steps[at] else {
                return None;
            };
            let Instr::Binary(dst, test, x, Src::Small(stop)) = p.code[pc] else {
                return None;
            };
            let Step::Unless(flag, yes, no) = steps[branch] else {
                return None;
            };
            if local(flag)? != dst as usize || dst as usize != args.len() + 1 {
                return None;
            }
            at = match (test, stop) {
                (Arithmetic::Eq, 0) | (Arithmetic::Less, 1) => no,
                (Arithmetic::Greater, 0) => yes,
                _ => return None,
            };
            let slot = local(x)?.checked_sub(1)?;
            let index = *args.get(slot)?;
            if let Some(last) = previous {
                if code.shift(last, index)? != -1 {
                    return None;
                }
            } else {
                counter = slot;
            }
            previous = Some(index);

            let mut slots = [None; SLOTS];
            for (i, &arg) in args.iter().enumerate() {
                slots[i + 1] = Some(arg);
            }
            let mut top = dst as usize + 1;
            let read = |src, slots: &[Option<Input>]| match src {
                Src::Small(n) => Some(Input::Literal(n)),
                _ => *slots.get(local(src)?)?,
            };
            while let Step::Eval(pc, next) = steps[at] {
                let (d, value) = match p.code[pc] {
                    Instr::Binary(d, op, a, b) => (
                        d,
                        code.push(op, read(a, &slots[..top])?, read(b, &slots[..top])?)?,
                    ),
                    Instr::Copy(d, src) => (d, read(src, &slots[..top])?),
                    _ => return None,
                };
                if d as usize > top {
                    return None;
                }
                slots[d as usize] = Some(value);
                top = d as usize + 1;
                at = next;
            }
            let Step::Tail {
                id,
                args: actual,
                slot,
                edge,
                next,
            } = steps[at]
            else {
                return None;
            };
            args.clear();
            for &x in actual.slice(p) {
                args.push(read(x, &slots[..top])?);
            }
            edges.push((id, slot, edge));
            if next == 0 {
                if args.len() != width || code.shift(index, args[counter])? != -1 {
                    return None;
                }
                // The entry point includes the shot index. Remove its
                // placeholder only on a complete return to that point.
                if slot != shot {
                    return None;
                }
                args.remove(shot);
                return Some(Box::new(Self {
                    counter,
                    edges,
                    series: code.finish(&args),
                }));
            }
            if edges.len() == 4 {
                return None;
            }
            at = next;
        }
    }
}
