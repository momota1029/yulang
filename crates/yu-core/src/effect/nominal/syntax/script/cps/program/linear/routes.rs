//! Follow a distinguished parameter through strict tail calls. All
//! outgoing edges are internal to this graph, including recursive ones.
//! In particular no OnceLock ever waits for a second function's summary.
use super::*;
use forward::LIMIT;

const STOP: u8 = 1;
const REPLY: u8 = 2;
const GENERAL: u8 = 4;
const BUDGET: usize = 128;
pub(in super::super) const SLOTS: usize = 24;

#[derive(Debug)]
pub(in super::super) struct Routes {
    pub steps: Box<[Step]>,
    pub batch: Option<Batch>,
    pub cycle: Option<Box<cycle::Cycle>>,
}

#[derive(Clone, Copy, Debug)]
pub(in super::super) enum Step {
    General,
    Stop(Src),
    Eval(usize, usize),
    Unless(Src, usize, usize),
    Tail {
        id: u32,
        args: Args,
        slot: usize,
        edge: Edge,
        next: usize,
    },
    Reply {
        input: Src,
        dest: u32,
        after: usize,
        thunk: Option<(Args, usize, usize)>,
    },
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct Point {
    id: u32,
    shot: u32, // one-based local
    pc: usize,
}

#[derive(Default)]
struct Graph {
    points: Vec<Point>,
    incoming: Vec<SmallVec<[usize; 2]>>,
}

impl Graph {
    fn intern(&mut self, point: Point) -> Option<usize> {
        if let Some(i) = self.points.iter().position(|x| *x == point) {
            return Some(i);
        }
        let i = self.points.len();
        if i == BUDGET {
            return None;
        }
        self.points.push(point);
        self.incoming.push(SmallVec::new());
        Some(i)
    }

    fn step(&mut self, p: &Program, i: usize) -> Option<Step> {
        let here @ Point { id, shot, pc } = self.points[i];
        let arity = p.functions[id as usize].arity as u32;
        let alias = |x| matches!(x, Src::Local(j) | Src::Take(j) if j == shot);
        let safe = |x| match x {
            Src::Local(j) | Src::Take(j) => j != 0 && j != shot && j < SLOTS as u32,
            Src::Small(_) | Src::Bit(_) | Src::Unit | Src::Const(_) | Src::Up(_) => true,
            _ => false,
        };
        let temp = |d| d > arity && d < SLOTS as u32;
        let mut edge_to = |point| {
            let j = self.intern(point)?;
            self.incoming[j].push(i);
            Some(j)
        };
        let op = *p.code.get(pc)?;
        match op {
            Instr::Copy(d, x) | Instr::Not(d, x) if temp(d) && safe(x) => (),
            Instr::Binary(d, _, x, y) if temp(d) && safe(x) && safe(y) => (),
            Instr::Unless(x, no) if safe(x) => {
                return Some(Step::Unless(
                    x,
                    edge_to(Point { pc: pc + 1, ..here })?,
                    edge_to(Point { pc: no, ..here })?,
                ));
            }
            Instr::Return(x) if safe(x) => return Some(Step::Stop(x)),
            Instr::Call {
                function: Src::Function(next),
                args,
                tail: true,
                edge: edge @ (Edge::Ordinary | Edge::Invoke),
                ..
            } => {
                let g = strict(p, next)?;
                if g.arity != args.count as usize {
                    return None;
                }
                let xs = args.slice(p);
                let slot = xs.iter().position(|&x| alias(x))?;
                if xs.iter().enumerate().any(|(j, &x)| j != slot && !safe(x)) {
                    return None;
                }
                let next_pc = edge_to(Point {
                    id: next,
                    shot: slot as u32 + 1,
                    pc: g.pc,
                })?;
                return Some(Step::Tail {
                    id: next,
                    args,
                    slot,
                    edge,
                    next: next_pc,
                });
            }
            Instr::Argument(..) | Instr::Jump(_) => {
                // A non-ready argument is a closed, nullary computation.
                // Its captures and the result must be independent of k.
                let mut at = pc;
                let thunk = if let Instr::Jump(end) = op {
                    let Instr::Closure(d, job, args) = *p.code.get(end)? else {
                        return None;
                    };
                    let f = p.functions.get(job as usize)?;
                    if !temp(d)
                        || f.pc != pc + 1
                        || f.arity != 0
                        || f.charged
                        || !matches!(f.depth, Depth::Closed)
                        || args.count as usize > LIMIT
                        || !(2..=18).contains(&end.checked_sub(pc)?)
                        || !args.slice(p).iter().copied().all(safe)
                        || !matches!(p.code.get(end+1),Some(Instr::Argument(dst,_,Src::Local(x),false)) if *dst==d && *x==d)
                    {
                        return None;
                    }
                    at = end + 1;
                    Some((args, f.pc, end - 1))
                } else {
                    None
                };
                let Instr::Argument(d, Src::Local(k), x, ready) = *p.code.get(at)? else {
                    return None;
                };
                if k != shot || !temp(d) || ready == thunk.is_some() || !safe(x) {
                    return None;
                }
                let Instr::Call {
                    dest,
                    function,
                    args,
                    tail,
                    edge: Edge::Ordinary,
                } = *p.code.get(at + 1)?
                else {
                    return None;
                };
                if dest != d
                    || !alias(function)
                    || (!tail && function != Src::Take(k))
                    || args.slice(p) != [Src::Local(d)]
                {
                    return None;
                }
                let input = if let Some((_, _, last)) = thunk {
                    let Instr::Return(v) = *p.code.get(last)? else {
                        return None;
                    };
                    v
                } else {
                    x
                };
                return Some(Step::Reply {
                    input,
                    dest,
                    after: at + 2,
                    thunk,
                });
            }
            _ => return None,
        }
        Some(Step::Eval(pc, edge_to(Point { pc: pc + 1, ..here })?))
    }
}

fn strict(p: &Program, id: u32) -> Option<&Function> {
    let f = p.functions.get(id as usize)?;
    ((1..=LIMIT).contains(&f.arity) && f.delayed | f.erased == 0 && matches!(f.entry, Entry::Code))
        .then_some(f)
}

impl Routes {
    pub(in super::super) fn build(p: &Program, id: u32, slot: usize) -> Option<Self> {
        let f = strict(p, id)?;
        if slot >= f.arity {
            return None;
        }
        let mut graph = Graph::default();
        graph.intern(Point {
            id,
            shot: slot as u32 + 1,
            pc: f.pc,
        })?;
        let mut steps = Vec::new();
        let mut exits = Vec::new();
        let mut work = Vec::new();
        while steps.len() < graph.points.len() {
            let i = steps.len();
            let step = graph.step(p, i).unwrap_or(Step::General);
            let mask = match step {
                Step::Stop(_) => STOP,
                Step::Reply { .. } => REPLY,
                Step::General => GENERAL,
                _ => 0,
            };
            if mask != 0 {
                work.push(i);
            }
            steps.push(step);
            exits.push(mask);
        }
        // Least fixed point. At most three new bits per program point.
        while let Some(i) = work.pop() {
            for &j in &graph.incoming[i] {
                if exits[i] & !exits[j] != 0 {
                    exits[j] |= exits[i];
                    work.push(j);
                }
            }
        }
        // An exitless cycle proves nothing. Abandon a general-only path
        // immediately, even if it first performs a long pure computation.
        for (step, mask) in steps.iter_mut().zip(exits) {
            if mask & (STOP | REPLY) == 0 {
                *step = Step::General;
            }
        }
        if matches!(steps[0], Step::General) {
            return None;
        }
        let batch = Batch::recognize(p, &steps);
        let cycle = if batch.is_none() {
            cycle::Cycle::read(p, &steps, f.arity, slot)
        } else {
            None
        };
        Some(Self {
            steps: steps.into(),
            batch,
            cycle,
        })
    }
}

mod batch;
mod cycle;
pub(in super::super) use batch::{Batch, Delta};
pub(in super::super) use cycle::Cycle;
