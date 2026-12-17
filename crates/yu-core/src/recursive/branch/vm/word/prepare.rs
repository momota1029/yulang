//! Prepare a checked scalar image once. Relocate forward jumps after
//! fusing pure reads. A target can enter the first read, never its tail.
use super::{Cmd, Source, Word, WordPlan};
use crate::recursive::branch::{Instruction as I, Op, Program, Step};

impl WordPlan {
    pub(crate) fn prepare(program: &Program, steps: &[Step]) -> Option<Self> {
        if program.relocation.is_some() {
            // Shared string appends never contain integer operations.
            return None;
        }
        if steps.iter().any(|op| {
            !matches!(
                op,
                Step::Eval(_) | Step::Set { .. } | Step::Unless { .. } | Step::Jump(_)
            )
        }) {
            return None;
        }
        let image = program.image();
        // A second representation only pays for itself in arithmetic code.
        if !image.bodies.iter().any(|b| {
            b.code.iter().any(|op| {
                matches!(
                    op,
                    I::Op(Op::Add | Op::Sub | Op::Mul | Op::Less | Op::Greater | Op::Eq)
                )
            })
        }) {
            return None;
        }
        let mut sites = Vec::new();
        let bodies = image
            .bodies
            .iter()
            .map(|body| tape(&body.code, &mut sites))
            .collect::<Option<_>>()?;
        Some(Self { bodies })
    }
}

#[derive(Default)]
struct Site {
    target: bool,
    tail: bool,
    offset: usize,
}

fn source(i: &I) -> Option<Source> {
    Some(match i {
        I::Capture(i) => Source::Cell(*i),
        I::Load(i) => Source::Local(*i),
        I::Push(v) => Source::Literal(Word::pack(v.clone())),
        _ => return None,
    })
}

fn tape(code: &[I], sites: &mut Vec<Site>) -> Option<Vec<Cmd>> {
    sites.clear();
    sites.resize_with(code.len(), Site::default);
    // Successors of scalar jumps are strictly later in the same body.
    // Resolve all chains of jumps to Return in one backwards walk.
    for (pc, i) in code.iter().enumerate().rev() {
        match *i {
            I::Return => sites[pc].tail = true,
            I::Jump(to) | I::JumpUnless(to) => {
                sites[to].target = true;
                sites[pc].tail = matches!(i, I::Jump(_)) && sites[to].tail;
            }
            _ => (),
        }
    }
    let mut out = Vec::new();
    let mut pc = 0;
    while pc < code.len() {
        sites[pc].offset = out.len();
        let cmd = match &code[pc] {
            i @ (I::Capture(_) | I::Load(_) | I::Push(_)) => {
                let x = source(i)?;
                if let Some(I::Op(op)) = code.get(pc + 2)
                    && !sites[pc + 1].target
                    && !sites[pc + 2].target
                    && let Some(y) = source(&code[pc + 1])
                {
                    pc += 2;
                    Cmd::Pair(x, y, *op)
                } else {
                    Cmd::Get(x)
                }
            }
            I::Op(op) => Cmd::Op(*op),
            I::Invoke(slot) => Cmd::Invoke {
                slot: *slot,
                tail: sites[pc + 1].tail,
            },
            I::Jump(to) => Cmd::Jump(*to),
            I::JumpUnless(to) => Cmd::Unless(*to),
            I::Cast(base) => Cmd::Cast(*base),
            I::Display => Cmd::Display,
            I::Stop => Cmd::Stop,
            I::Return => Cmd::Return,
            _ => return None,
        };
        out.push(cmd);
        pc += 1;
    }
    for op in &mut out {
        if let Cmd::Jump(to) | Cmd::Unless(to) = op {
            *to = sites[*to].offset;
        }
    }
    Some(out)
}

#[cfg(test)]
mod jump_tests;
