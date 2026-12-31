//! Select straight-line integer computations for column evaluation.
//! Work from register dependencies. The sequential loop stays in
//! place as the continuation on a non-word value or overflow.
use super::*;
use smallvec::{SmallVec, smallvec};

#[cfg_attr(not(target_family = "wasm"), derive(Serialize, Deserialize))]
pub(super) struct Plan {
    pub sequence: Src,
    pub position: u32,
    pub exit: usize,
    pub destination: Destination,
    pub ops: Vec<Op>,
    pub output: Input,
    pub reduce: Option<(Arithmetic, bool)>,
    pub calls: usize,
}

#[derive(Clone, Copy)]
#[cfg_attr(not(target_family = "wasm"), derive(Serialize, Deserialize))]
pub(super) enum Destination {
    Map { acc: u32, function: u32 },
    Fold { acc: u32, function: u32 },
    State(Src),
}

#[derive(Clone, Copy, PartialEq, Eq)]
#[cfg_attr(not(target_family = "wasm"), derive(Serialize, Deserialize))]
pub(super) enum Input {
    Column(usize),
    Uniform(Src),
    Acc,
}

#[cfg_attr(not(target_family = "wasm"), derive(Serialize, Deserialize))]
pub(super) struct Op(pub Arithmetic, pub Input, pub Input);

#[derive(Clone, Copy)]
pub(super) enum Loop {
    For,
    Apply { fun: Src, acc: u32, mapping: bool },
}

pub(super) fn select(p: &mut Program, sites: Vec<(usize, Loop)>) {
    for (pc, kind) in sites {
        if let Some(plan) = plan(p, pc, kind) {
            let id = p.plans.len() as u32;
            p.plans.push(plan);
            p.code[pc] = Instr::Batch(id);
        } else if let Loop::Apply { fun, acc, mapping } = kind {
            p.code[pc] = if mapping {
                Instr::Map(fun, acc)
            } else {
                Instr::Reduce(fun, acc)
            };
        } else if matches!(p.code[pc + 2], Instr::Enter(..))
            || matches!(
                p.code.get(pc + 2..pc + 4),
                Some([Instr::Unpack(_, _, 2), Instr::Enter(..)])
            )
        {
            // A for body returning no state can still perform checks.
            p.code[pc] = Instr::Bounds;
        }
    }
}

fn plan(p: &Program, pc: usize, kind: Loop) -> Option<Plan> {
    let Instr::Step(item, sequence, Src::Local(position), exit) = p.code[pc + 1] else {
        return None;
    };
    let mut b = Builder {
        p,
        ops: Vec::new(),
        fuel: 64,
        calls: 0,
    };
    let lane = Input::Column(0);
    let (destination, mut output) = match kind {
        Loop::Apply {
            fun: Src::Function(id),
            acc,
            mapping,
        } if mapping => (
            Destination::Map { acc, function: id },
            b.apply(id, smallvec![lane])?,
        ),
        Loop::Apply {
            fun: Src::Function(id),
            acc,
            ..
        } => (
            Destination::Fold { acc, function: id },
            b.apply(id, smallvec![Input::Acc, lane])?,
        ),
        Loop::For => {
            let Instr::Enter(_, _) = p.code[pc + 2] else {
                return None;
            };
            let mut frame = Frame {
                start: item,
                slots: smallvec![lane],
                state: None,
            };
            let result = b.code(pc + 3, &mut frame)?;
            (Destination::State(frame.state?.0), result)
        }
        _ => return None,
    };
    // Only the last operation may depend on the previous row.
    // Keep its operand order, including for subtraction.
    let mut reduce = None;
    if output == Input::Column(b.ops.len())
        && let Some(Op(op, x, y)) = b.ops.last()
    {
        let reverse = *y == Input::Acc;
        if reverse || *x == Input::Acc {
            output = if reverse { *x } else { *y };
            reduce = Some((*op, reverse));
            b.ops.pop();
        }
    }
    if output == Input::Acc
        || b.ops
            .iter()
            .any(|Op(_, x, y)| *x == Input::Acc || *y == Input::Acc)
    {
        return None;
    }
    Some(Plan {
        sequence,
        position,
        exit,
        destination,
        ops: b.ops,
        output,
        reduce,
        calls: b.calls,
    })
}

type Slots = SmallVec<[Input; 8]>;

struct Frame {
    // A function starts at its first parameter. A for body starts
    // at the item, with the surrounding registers still in scope.
    start: u32,
    slots: Slots,
    state: Option<(Src, Input)>,
}

impl Frame {
    fn read(&self, x: Src) -> Option<Input> {
        match x {
            Src::Local(i) if i >= self.start => self.slots.get((i - self.start) as usize).copied(),
            Src::Local(1..) | Src::Up(_) if self.start > 1 => Some(Input::Uniform(x)),
            Src::Unit | Src::Small(_) | Src::Const(_) | Src::Global(_) => Some(Input::Uniform(x)),
            _ => None,
        }
    }

    fn cell(&mut self, r: Src) -> Option<&mut Input> {
        if self.start == 1 || !self.stable(r) {
            return None;
        }
        let (old, val) = self.state.get_or_insert((r, Input::Acc));
        (*old == r).then_some(val)
    }

    fn stable(&self, x: Src) -> bool {
        matches!(x, Src::Global(_) | Src::Up(_)) || matches!(x,Src::Local(i) if i<self.start)
    }
}

struct Builder<'a> {
    p: &'a Program,
    ops: Vec<Op>,
    fuel: usize,
    calls: usize,
}

impl Builder<'_> {
    // Bounded across the entire inlined call graph, including wrappers.
    fn apply(&mut self, id: u32, slots: Slots) -> Option<Input> {
        let f = &self.p.functions[id as usize];
        if f.charged
            || matches!(f.depth, Depth::Separate | Depth::Reply | Depth::Shared)
            || f.delayed != 0
            || f.arity != slots.len()
            || matches!(f.entry, Entry::Primitive(_))
        {
            return None;
        }
        self.calls += 1;
        self.code(
            f.pc,
            &mut Frame {
                start: 1,
                slots,
                state: None,
            },
        )
    }

    fn code(&mut self, mut pc: usize, frame: &mut Frame) -> Option<Input> {
        use Instr::*;
        loop {
            self.fuel = self.fuel.checked_sub(1)?;
            let op = *self.p.code.get(pc)?;
            pc += 1;
            let (dst, out) = match op {
                Return(x) if frame.start == 1 => return frame.read(x),
                Leave(_) if frame.start > 1 => return Some(frame.state?.1),
                Load(dst, r) => (dst, *frame.cell(r)?),
                Store(r, x, id) if self.p.updates[id as usize].is_empty() => {
                    let value = frame.read(x)?;
                    *frame.cell(r)? = value;
                    continue;
                }
                Copy(dst, x) => (dst, frame.read(x)?),
                Binary(dst, op @ (Arithmetic::Add | Arithmetic::Sub | Arithmetic::Mul), x, y) => {
                    self.ops.push(Op(op, frame.read(x)?, frame.read(y)?));
                    (dst, Input::Column(self.ops.len()))
                }
                Call {
                    dest,
                    function: Src::Function(id),
                    args,
                    edge: Edge::Ordinary,
                    ..
                } => {
                    let inputs = args
                        .slice(self.p)
                        .iter()
                        .map(|&x| frame.read(x))
                        .collect::<Option<_>>()?;
                    (dest, self.apply(id, inputs)?)
                }
                _ => return None,
            };
            let slot = dst.checked_sub(frame.start)? as usize;
            if slot > frame.slots.len() {
                return None;
            }
            frame.slots.truncate(slot);
            frame.slots.push(out);
        }
    }
}
