//! Sum independent local resumptions over a range. Every item installs
//! its own handler. No continuation, guard or installation number escapes.
use super::*;
use direct::Word;
use linear::routes::{Routes, Step};

fn closed(f: &Function) -> bool {
    matches!(f.entry, Entry::Code)
        && f.lexical == 0
        && f.records | f.erased | f.delayed == 0
        && f.lists.is_empty()
}

// A thunk may combine captures and local results, but never multiply
// two varying terms. Operand values are checked by shallow::input.
fn affine(instr: &Instr) -> bool {
    let integer = |x| matches!(x, Src::Small(_) | Src::Local(_) | Src::Take(_) | Src::Up(_));
    match *instr {
        Instr::Copy(_, x) => integer(x),
        Instr::Binary(_, Arithmetic::Add | Arithmetic::Sub, x, y) => integer(x) && integer(y),
        Instr::Binary(_, Arithmetic::Mul, Src::Small(_), x)
        | Instr::Binary(_, Arithmetic::Mul, x, Src::Small(_)) => integer(x),
        _ => false,
    }
}

impl Routes {
    // Cycle::read already checked the guards, countdown and affine body
    // on each edge. Locate the actual exit, including a partial last
    // turn. Reject any further branch, even if both endpoints agree.
    fn range_exit(&self, p: &Program, pass: &linear::Forward, fixed: Option<i32>) -> Option<usize> {
        let (index, period) = if let Some(batch) = &self.batch {
            (batch.counter.checked_sub(1)?, 1)
        } else {
            let cycle = self.cycle.as_ref()?;
            for &(id, _, _) in &cycle.edges {
                if !closed(&p.functions[id as usize]) {
                    return None;
                }
            }
            (cycle.counter, cycle.edges.len())
        };
        let n = match *pass.args.get(index)? {
            Src::Small(n) => n,
            Src::Local(2) | Src::Take(2) => fixed?,
            _ => return None,
        };
        if !(1..=65536).contains(&n) {
            return None;
        }
        let mut at = 0;
        for left in (0..=n as usize % period).rev() {
            let Step::Eval(pc, branch) = self.steps[at] else {
                return None;
            };
            let Step::Unless(_, yes, no) = self.steps[branch] else {
                return None;
            };
            let (exit, mut body) = match p.code[pc] {
                Instr::Binary(_, Arithmetic::Eq, _, Src::Small(0))
                | Instr::Binary(_, Arithmetic::Less, _, Src::Small(1)) => (yes, no),
                Instr::Binary(_, Arithmetic::Greater, _, Src::Small(0)) => (no, yes),
                _ => return None,
            };
            if left == 0 {
                let Step::Reply {
                    input,
                    dest,
                    after,
                    thunk,
                } = self.steps[exit]
                else {
                    return None;
                };
                if let Some((captures, begin, end)) = thunk {
                    if !captures
                        .slice(p)
                        .iter()
                        .all(|x| matches!(x, Src::Local(_) | Src::Take(_) | Src::Small(_)))
                        || !p.code[begin..end].iter().all(affine)
                    {
                        return None;
                    }
                }
                if !matches!(
                    input,
                    Src::Local(_) | Src::Take(_) | Src::Small(_) | Src::Up(_)
                ) || !matches!(p.code.get(after), Some(Instr::Return(Src::Local(j))) if *j == dest)
                {
                    return None;
                }
                return Some(after);
            }
            while let Step::Eval(_, next) = self.steps[body] {
                body = next;
            }
            let Step::Tail { next, .. } = self.steps[body] else {
                return None;
            };
            at = next;
        }
        None
    }
}

// A single comparison and two constant assignments with a common join.
// The slot containing the selection stays live across the request.
struct Choice {
    cut: i64,
    left: i32,
    right: i32,
}

impl Choice {
    fn read(p: &Program, pc: usize) -> Option<Self> {
        let [
            Instr::Binary(2, op, Src::Local(1), Src::Small(b)),
            Instr::Unless(Src::Local(2), no),
            Instr::Copy(2, Src::Small(yes)),
            Instr::Jump(join),
            Instr::Copy(2, Src::Small(other)),
            Instr::Enter(_, 3),
            ..,
        ] = *p.code.get(pc..)?
        else {
            return None;
        };
        if no != pc + 4 || join != pc + 5 {
            return None;
        }
        let (cut, left, right) = match op {
            Arithmetic::Less => (i64::from(b), yes, other),
            Arithmetic::Greater => (i64::from(b) + 1, other, yes),
            _ => return None,
        };
        Some(Self { cut, left, right })
    }
}

impl Program {
    pub(in super::super::super) fn starts_request(&self, pc: usize) -> bool {
        matches!(self.code.get(pc), Some(Instr::Enter(..))) || Choice::read(self, pc).is_some()
    }
}

// The item and payload coincide. With a comparison, register 2 holds
// the selected constant and the payload moves to register 3.
#[derive(Clone, Copy)]
struct Row {
    item: i64,
    fixed: Option<i32>,
}

impl Row {
    fn slot(self) -> u32 {
        if self.fixed.is_some() { 3 } else { 2 }
    }

    fn read(self, x: Src, response: i64) -> Option<i64> {
        match x {
            Src::Local(1) | Src::Take(1) => Some(self.item),
            Src::Local(j) | Src::Take(j) if j == self.slot() => Some(response),
            Src::Local(2) | Src::Take(2) => Some(self.fixed?.into()),
            Src::Small(n) => Some(n.into()),
            _ => None,
        }
    }

    // A resumed Leave returns directly to the arm, skipping the normal clause.
    fn suffix(self, code: &[Instr], mut value: i64) -> Option<i64> {
        for instr in code.iter().take(9) {
            match *instr {
                Instr::Leave(Src::Local(j)) if j == self.slot() => return Some(value),
                Instr::Binary(j, op, x, y) if j == self.slot() && affine(instr) => {
                    let Word::Int(n) = Word::whole(self.read(x, value)?, op, self.read(y, value)?)?
                    else {
                        return None;
                    };
                    value = n;
                }
                _ => return None,
            }
        }
        None
    }
}

struct Line {
    lo: i64,
    base: i64,
    slope: i128,
    guards: usize,
}

impl Line {
    fn new(lo: i64, hi: i64, endpoint: impl Fn(i64) -> Option<(i64, usize)>) -> Option<Self> {
        let (base, guards) = endpoint(lo)?;
        let slope = if lo == hi {
            0
        } else {
            let (end, other) = endpoint(hi)?;
            let span = i128::from(hi) - i128::from(lo);
            let rise = i128::from(end) - i128::from(base);
            if guards != other || span < 0 || rise % span != 0 {
                return None;
            }
            rise / span
        };
        Some(Self {
            lo,
            base,
            slope,
            guards,
        })
    }
}

pub(in super::super::super) struct Replies {
    first: Line,
    second: Option<Line>,
    pub serial: usize,
    pub activation: usize,
}

impl Replies {
    pub fn coefficients(&self, first: i64) -> Option<(i64, i128)> {
        let line = if first == self.first.lo {
            &self.first
        } else {
            self.second.as_ref().filter(|l| l.lo == first)?
        };
        Some((line.base, line.slope))
    }

    pub fn cut(&self) -> Option<i64> {
        self.second.as_ref().map(|line| line.lo)
    }

    pub fn at(&self, x: i64) -> Option<i64> {
        let line = self
            .second
            .as_ref()
            .filter(|line| x >= line.lo)
            .unwrap_or(&self.first);
        let d = i128::from(x) - i128::from(line.lo);
        i128::from(line.base)
            .checked_add(d.checked_mul(line.slope)?)?
            .try_into()
            .ok()
    }
}

impl<const TRACE: bool> Machine<'_, TRACE> {
    pub(in super::super::super) fn local_replies(
        &self,
        target: u32,
        root: u32,
        budget: usize,
        len: usize,
        bounds: impl FnOnce() -> Option<(i64, i64, bool)>,
    ) -> Option<Replies> {
        let p = self.p;
        let f = &p.functions[target as usize];
        let choice = Choice::read(p, f.pc);
        let start = if choice.is_some() { f.pc + 5 } else { f.pc };
        let [
            Instr::Enter(table, width),
            Instr::Send(dst, key, Src::Local(1) | Src::Take(1)),
            rest @ ..,
        ] = p.code.get(start..)?
        else {
            return None;
        };
        if TRACE
            || self.debugging
            || self.crossings != 0
            || root == SCALAR
            || !closed(f)
            || f.arity != 1
            || *width != 2 + u32::from(choice.is_some())
            || width != dst
        {
            return None;
        }
        let handler = &p.handlers[*table];
        let port = &p.ports[*key];
        let arm = handler.arms.iter().find(|a| a.operation == *key)?;
        if handler.owner != Some(target as usize)
            || !arm.keep
            || arm.transfer.is_some()
            || !matches!(port.argument, None | Some(Shape::Number(Base::Int)))
            || !matches!(port.reply, None | Some(Shape::Number(Base::Int)))
        {
            return None;
        }
        let plan = arm.shallow.as_deref()?;
        let segment = |lo, hi, fixed| match plan {
            linear::Shallow::Once(direct)
                if direct.width == *width
                    && direct.tail
                    && !direct.pending
                    && direct.call == arm.pc
                    && matches!(p.code.get(direct.after), Some(Instr::Return(Src::Local(j))) if j == width) =>
            {
                Line::new(lo, hi, |item| {
                    let row = Row { item, fixed };
                    let value = row.read(direct.input, item)?;
                    Some((row.suffix(rest, value)?, 0))
                })
            }
            linear::Shallow::Via(pass)
                if pass.width == *width && pass.end == arm.pc && pass.tail && !pass.curried =>
            {
                let Src::Function(id) = pass.target else {
                    return None;
                };
                if !closed(&p.functions[id as usize]) {
                    return None;
                }
                let linear::Dispatch::Branch(slots) = linear::Dispatch::get(p, id)? else {
                    return None;
                };
                if slots.len() != pass.args.len() {
                    return None;
                }
                let routes = slots
                    .get(pass.shot)?
                    .get_or_init(|| Routes::build(p, id, pass.shot))
                    .as_ref()?;
                let exit = routes.range_exit(p, pass, fixed)?;
                // The callback and its owner have already been charged.
                let owner = Return {
                    pc: 0,
                    width: 0,
                    root,
                    cost: 0,
                    boundaries: 0,
                    local: (0, 0),
                };
                Line::new(lo, hi, |item| {
                    let row = Row { item, fixed };
                    let result = self.follow::<true>(
                        pass,
                        Some(owner),
                        V::Function(id),
                        id,
                        routes,
                        |arg| row.read(arg, item).map(V::Small),
                    )?;
                    if result.after != Some(exit) || result.extra > budget {
                        return None;
                    }
                    let V::Small(reply) = result.answer else {
                        return None;
                    };
                    Some((row.suffix(rest, reply)?, result.guards.count))
                })
            }
            _ => None,
        };
        let (lo, hi, contiguous) = bounds()?;
        let (first, second) = match choice {
            Some(c) if lo < c.cut && c.cut <= hi => {
                if !contiguous {
                    return None;
                }
                (
                    segment(lo, c.cut - 1, Some(c.left))?,
                    Some(segment(c.cut, hi, Some(c.right))?),
                )
            }
            Some(c) => (
                segment(lo, hi, Some(if lo < c.cut { c.left } else { c.right }))?,
                None,
            ),
            None => (segment(lo, hi, None)?, None),
        };
        let serial = self.serial.checked_add(len)?;
        let mut activation = self.activation;
        let mut left = len;
        if let Some(next) = &second {
            left = usize::try_from(next.lo.checked_sub(lo)?).ok()?;
            activation =
                activation.checked_add(next.guards.checked_mul(len.checked_sub(left)?)?)?;
        }
        activation = activation.checked_add(first.guards.checked_mul(left)?)?;
        activation.checked_add(1)?;
        Some(Replies {
            first,
            second,
            serial,
            activation,
        })
    }
}
