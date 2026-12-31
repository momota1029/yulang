//! Decode only immutable call sites. A miss belongs to the selected
//! branch, so an effect in a sibling cannot hide a pure update.
use super::*;
use std::cmp::Ordering;

impl Plan {
    pub(super) fn read(p: &Program, id: u32) -> Option<Box<Self>> {
        let f = &p.functions[id as usize];
        let Instr::Case(Src::Local(tree @ 1..=2), _, _) = p.code[f.pc] else {
            return None;
        };
        if f.lexical != 0
            || f.records != 0
            || f.delayed != 0
            || f.erased != 0
            || !f.lists.is_empty()
        {
            return None;
        }
        // Keep source order, including unsupported arms. A later arm
        // with an equal label cannot bypass an earlier one.
        let mut arms = Vec::new();
        let mut pc = f.pc;
        while let Some(&Instr::Case(Src::Local(subject), i, miss)) = p.code.get(pc) {
            if subject != tree || miss <= pc || pc - f.pc > 32 {
                break;
            }
            let arm = match p.cases[i as usize].payload {
                None => Arm::Base(pc + 1),
                Some(3) => node(p, id, tree, pc + 1).unwrap_or(Arm::Miss),
                _ => Arm::Miss,
            };
            arms.push((i, arm));
            pc = miss;
        }
        Some(Box::new(Self {
            tree,
            arms: arms.into_boxed_slice(),
        }))
    }
}

fn node(p: &Program, id: u32, tree: u32, pc: usize) -> Option<Arm> {
    let Instr::Unpack(3, Src::Local(3), width @ 2..=6) = *p.code.get(pc)? else {
        return None;
    };
    let mut lower = Lower {
        p,
        id,
        tree,
        width,
        code: Vec::new(),
    };
    lower.branch(pc + 1, 7);
    Some(Arm::Node {
        width,
        choices: lower.code.into_boxed_slice(),
    })
}

struct Lower<'a> {
    p: &'a Program,
    id: u32,
    tree: u32,
    width: u32,
    code: Vec<Choice>,
}

impl Lower<'_> {
    // Eight instruction visits including the terminal. Seven binary
    // tests yield at most 255 entries, so both targets fit in one byte.
    fn branch(&mut self, pc: usize, left: u8) -> u8 {
        let slot = self.code.len();
        self.code.push(Choice::Miss);
        let choice = self.decode(pc, left).unwrap_or(Choice::Miss);
        self.code[slot] = choice;
        slot as u8
    }

    fn decode(&mut self, pc: usize, left: u8) -> Option<Choice> {
        let p = self.p;
        let other = 3 - self.tree;
        match *p.code.get(pc)? {
            Instr::Binary(dst, op, x, y) if left != 0 => {
                let Instr::Unless(cond, miss) = *p.code.get(pc + 1)? else {
                    return None;
                };
                if dst != 3 + self.width || local(cond)? != dst || miss <= pc + 1 {
                    return None;
                }
                let test = match op {
                    Arithmetic::Less => Ordering::Less,
                    Arithmetic::Greater => Ordering::Greater,
                    Arithmetic::Eq => Ordering::Equal,
                    _ => return None,
                };
                // Zero names the key, one through width the product fields.
                let operand = |src| match local(src)? {
                    i if i == other => Some(0),
                    i if (3..3 + self.width).contains(&i) => Some((i - 2) as u8),
                    _ => None,
                };
                let (lhs, rhs) = (operand(x)?, operand(y)?);
                let yes = self.branch(pc + 2, left - 1);
                let no = if miss == pc + 2 {
                    yes
                } else {
                    self.branch(miss, left - 1)
                };
                Some(Choice::Compare {
                    lhs,
                    rhs,
                    test,
                    yes,
                    no,
                })
            }
            Instr::Return(s) if local(s)? == self.tree => Some(Choice::Finish(Step::Keep)),
            Instr::Call {
                dest,
                function: Src::Function(child),
                args,
                tail: false,
                edge: edge @ (Edge::Invoke | Edge::Ordinary),
            } if child == self.id && args.count == 2 && dest == self.width + 3 => {
                let operands = args.slice(p);
                if local(operands[other as usize - 1])? != other {
                    return None;
                }
                let next = local(operands[self.tree as usize - 1])?.checked_sub(3)?;
                let (ctor, operands) = constructor(p, pc + 1)?;
                if next >= self.width || operands.len() != self.width as usize {
                    return None;
                }
                // The recursive result replaces exactly one field. The
                // constructor may change the tag, but no other operand.
                for (index, &src) in operands.iter().enumerate() {
                    let expected = if index == next as usize {
                        dest
                    } else {
                        3 + index as u32
                    };
                    if local(src)? != expected {
                        return None;
                    }
                }
                Some(Choice::Finish(Step::Child {
                    ctor,
                    index: next as u8,
                    edge,
                }))
            }
            _ => None,
        }
    }
}
