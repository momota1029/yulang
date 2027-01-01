//! Determine demand for the current shot from a bounded straight-line
//! prefix. Leave other arms on the general packet path.
use super::*;

#[derive(Debug)]
pub(in super::super) enum Shallow {
    Discard(u32),
    Once(Reply),
    Split(Box<Split>),
    Via(Box<Forward>),
}

#[derive(Debug)]
pub(in super::super) struct Split {
    pub test: Src,
    pub at: usize,
    pub arms: [(usize, Option<Reply>); 2],
}

#[derive(Debug)]
pub(in super::super) struct Reply {
    pub width: u32,
    pub call: usize,
    pub input: Src,
    pub tail: bool,
    pub after: usize,
    // Preserve payload and the dead shot slot for the rest of this arm.
    pub pending: bool,
}

impl Shallow {
    pub(in super::super) fn select(
        code: &[Instr],
        operands: &[Src],
        pc: usize,
        width: u32,
    ) -> Option<Self> {
        Self::prefix(code, operands, pc, width, true)
    }

    fn prefix(
        code: &[Instr],
        operands: &[Src],
        pc: usize,
        width: u32,
        branch: bool,
    ) -> Option<Self> {
        let shot = width.checked_add(1)?;
        let start = shot.checked_add(1)?;
        let mut top = start;
        // Bound work at link time, including for arms that share code.
        for (offset, &op) in code.get(pc..)?.iter().take(17).enumerate() {
            let safe = |x| match x {
                Src::Local(i) | Src::Take(i) | Src::Shot(i) => i != shot && i < top,
                _ => true,
            };
            let dst = match op {
                Instr::Return(x) | Instr::Leave(x) if safe(x) => return Some(Self::Discard(width)),
                Instr::Copy(d, x) if d == width && safe(x) => return Some(Self::Discard(width)),
                Instr::Copy(d, x) | Instr::Not(d, x) if safe(x) => d,
                Instr::Binary(d, _, x, y) if safe(x) && safe(y) => d,
                Instr::Call {
                    dest,
                    function: f @ (Src::Shot(i) | Src::Take(i)),
                    args,
                    tail,
                    edge: Edge::Ordinary,
                } if i == shot && args.count == 1 => {
                    let input = *operands.get(args.first as usize)?;
                    if !safe(input) {
                        return None;
                    }
                    let call = pc + offset;
                    // Exit propagation can turn both the copy and the
                    // following jump into returns (or delimiter exits).
                    let (after, pending) = match code.get(call + 1..)? {
                        _ if dest == width => (call + 1, false),
                        [Instr::Copy(w, Src::Local(x)), ..] if *w == width && *x == dest => {
                            (call + 2, false)
                        }
                        [
                            Instr::Return(Src::Local(x)),
                            Instr::Return(Src::Local(w)),
                            ..,
                        ]
                        | [Instr::Leave(Src::Local(x)), Instr::Leave(Src::Local(w)), ..]
                            if *x == dest && *w == width =>
                        {
                            (call + 2, false)
                        }
                        // Only Take proves the shot dead after the call.
                        // No computed temporary may survive at this join.
                        _ if dest == start && matches!(f, Src::Take(_)) => (call + 1, true),
                        _ => return None,
                    };
                    return Some(Self::Once(Reply {
                        width,
                        call,
                        input,
                        tail,
                        after,
                        pending,
                    }));
                }
                Instr::Unless(test, no) if branch && safe(test) => {
                    // No temporary from the test can be live in a reply.
                    let at = pc + offset;
                    let arms = [no, at + 1].map(|start| {
                        (
                            start,
                            match Self::prefix(code, operands, start, width, false) {
                                Some(Self::Once(plan)) => Some(plan),
                                _ => None,
                            },
                        )
                    });
                    if arms.iter().all(|(_, p)| p.is_none()) {
                        return None;
                    }
                    return Some(Self::Split(Box::new(Split { test, at, arms })));
                }
                Instr::Call { .. } | Instr::Argument(..) => {
                    let pass = Forward::select(code, operands, pc + offset, width, top)?;
                    return Some(Self::Via(Box::new(pass)));
                }
                _ => return None,
            };
            // No writes below the shot, no escaping alias of the shot.
            if dst < start || dst > top {
                return None;
            }
            top = dst.checked_add(1)?;
        }
        None
    }
}
