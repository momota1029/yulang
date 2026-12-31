//! Interpret the straight-line part of a strict reducer once. A lookup
//! forks the symbolic register file at the two option tags. Both paths
//! end in a checked write to the same tree and key or return the new
//! accumulator fields of a read-only fold.
use super::*;

mod lookup;
mod pairs;
pub(super) use lookup::Lookup;

const LIMIT: usize = 16;
pub(super) type Bank = [i64; LIMIT];

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Input {
    Item,
    Field(usize),
    Old,
    Number(i64),
    Result(usize),
}

#[derive(Clone, Copy)]
pub(super) enum Op {
    Binary(Arithmetic),
    Division(real::IntegerDivision),
}

pub(super) type Code = SmallVec<[(Op, Input, Input); 4]>;

pub(super) struct Arm {
    pub code: Code,
    pub value: Input,
}

pub(super) enum Action {
    Insert(Input),
    Update { hit: Arm, miss: Arm },
}

pub(super) struct Plan {
    pub map: Ordered,
    pub prefix: Code,
    pub key: Input,
    pub action: Action,
    pub pair: bool,
}

impl Plan {
    pub fn lower(p: &Program, pc: usize, up: &[V]) -> Option<Self> {
        let mut state = State::new(p, pc, up);
        let (prefix, map, key, end) = state.path(None)?;
        let action = match end {
            ExitPoint::Store(v) => Action::Insert(v),
            ExitPoint::Lookup(dst, just, nil) => {
                let arm = |label, present| {
                    let mut scope = state.clone();
                    let (code, insert, k, ExitPoint::Store(value)) =
                        scope.path(Some((dst, label, present)))?
                    else {
                        return None;
                    };
                    if scope.pair != state.pair
                        || k != key
                        || insert.node != map.node
                        || insert.empty != map.empty
                        || !matches!(insert.op, MapOp::Insert)
                    {
                        return None;
                    }
                    Some(Arm { code, value })
                };
                Action::Update {
                    hit: arm(just, true)?,
                    miss: arm(nil, false)?,
                }
            }
        };
        Some(Self {
            map,
            prefix,
            key,
            action,
            pair: state.pair,
        })
    }
}

#[derive(Clone)]
struct State<'a> {
    p: &'a Program,
    pc: usize,
    up: &'a [V],
    first_temp: usize,
    pair: bool,
    regs: [Option<Input>; LIMIT],
    next: usize,
}

enum ExitPoint {
    Lookup(u32, u32, u32),
    Store(Input),
}

impl<'a> State<'a> {
    fn new(p: &'a Program, pc: usize, up: &'a [V]) -> Self {
        let mut state = State {
            p,
            pc,
            up,
            first_temp: 3,
            pair: false,
            regs: [None; LIMIT],
            next: 0,
        };
        state.regs[2] = Some(Input::Item);
        state
    }

    fn read(&self, src: Src) -> Option<Input> {
        match src {
            Src::Local(i) | Src::Take(i) => *self.regs.get(i as usize)?,
            Src::Small(n) => Some(Input::Number(n.into())),
            Src::Up(i) => match self.up.get(i as usize)? {
                V::Small(n) => Some(Input::Number(*n)),
                _ => None,
            },
            _ => None,
        }
    }

    // Machine::write discards the suffix, even for a plain Copy.
    fn write(&mut self, dst: u32, value: Option<Input>) -> Option<()> {
        let i = dst as usize;
        if !(self.first_temp..LIMIT).contains(&i) {
            return None;
        }
        self.regs[i..].fill(None);
        self.regs[i] = value;
        Some(())
    }

    fn emit(&mut self, code: &mut Code, op: Op, x: Src, y: Src) -> Option<Input> {
        if self.next >= LIMIT {
            return None;
        }
        code.push((op, self.read(x)?, self.read(y)?));
        self.next += 1;
        Some(Input::Result(self.next - 1))
    }

    fn path(
        &mut self,
        option: Option<(u32, u32, bool)>,
    ) -> Option<(Code, Ordered, Input, ExitPoint)> {
        use Instr::*;
        let (
            code,
            Call {
                dest,
                function: Src::Function(id),
                args,
                tail,
                edge: Edge::Ordinary,
            },
        ) = self.prefix(option)?
        else {
            return None;
        };
        let f = self.p.functions.get(id as usize)?;
        let Entry::Ordered(map) = f.entry else {
            return None;
        };
        if f.records != 0 || f.arity != args.count as usize || f.lexical != 0 {
            return None;
        }
        let (key, value) = match (map.op, args.slice(self.p)) {
            (MapOp::Get { nil, just }, [Src::Local(1), x]) if !tail && option.is_none() => {
                let key = self.read(*x)?;
                self.write(dest, None)?;
                return Some((code, map, key, ExitPoint::Lookup(dest, just, nil)));
            }
            (MapOp::Insert, [Src::Local(1) | Src::Take(1), x, y]) => (x, y),
            (MapOp::Put, [Src::Up(0), Src::Local(1) | Src::Take(1), x, y]) if self.pair => (x, y),
            _ => return None,
        };
        if !matches!(self.p.code.get(self.pc),Some(Return(Src::Local(i)|Src::Take(i))) if *i==dest)
        {
            return None;
        }
        Some((
            code,
            map,
            self.read(*key)?,
            ExitPoint::Store(self.read(*value)?),
        ))
    }

    fn prefix(&mut self, mut option: Option<(u32, u32, bool)>) -> Option<(Code, Instr)> {
        use Instr::*;
        let mut code = Code::new();
        for _ in 0..24 {
            let instr = *self.p.code.get(self.pc)?;
            self.pc += 1;
            let (dst, val) = match instr {
                Unpack(3, Src::Take(2) | Src::Local(2), 2)
                    if self.first_temp == 3 && option.is_none() && !self.pair && self.next == 0 =>
                {
                    self.pair = true;
                    self.write(3, Some(Input::Field(0)))?;
                    (4, Input::Field(1))
                }
                Case(Src::Local(i), index, miss) if miss >= self.pc => {
                    let (slot, label, present) = option?;
                    let arm = self.p.cases.get(index as usize)?;
                    if slot != i {
                        return None;
                    }
                    if arm.name != self.p.tags.get(label as usize)?.name {
                        self.pc = miss;
                        continue;
                    }
                    let Some(payload) = arm.payload else { continue };
                    if !present {
                        return None;
                    }
                    (payload, Input::Old)
                }
                Copy(dst, src) => (dst, self.read(src)?),
                Jump(to) if to >= self.pc => {
                    self.pc = to;
                    continue;
                }
                Binary(dst, op @ (Arithmetic::Add | Arithmetic::Sub | Arithmetic::Mul), x, y) => {
                    (dst, self.emit(&mut code, Op::Binary(op), x, y)?)
                }
                Primitive(dst, Builtin::Native(op), args, _) => {
                    let &[x, y] = args.slice(self.p) else {
                        return None;
                    };
                    (
                        dst,
                        self.emit(
                            &mut code,
                            Op::Division(real::IntegerDivision::primitive(op)?),
                            x,
                            y,
                        )?,
                    )
                }
                Call { .. } | Build(..) | Return(_) => return Some((code, instr)),
                _ => return None,
            };
            if option.is_some_and(|(slot, _, _)| slot >= dst) {
                option = None;
            }
            self.write(dst, Some(val))?;
        }
        None
    }
}

impl Input {
    #[inline]
    fn integer(self, bank: &Bank, item: &V, old: Option<&V>) -> Option<i64> {
        let v = match self {
            Self::Item => item,
            Self::Old => old?,
            Self::Number(x) => return Some(x),
            Self::Result(i) => return Some(bank[i]),
            Self::Field(_) => &self.read(bank, item, old)?,
        };
        if let V::Small(x) = v { Some(*x) } else { None }
    }

    pub(super) fn read(self, bank: &Bank, item: &V, old: Option<&V>) -> Option<V> {
        match self {
            Self::Item => Some(item.clone()),
            Self::Field(i) => item.at(i).ok(),
            Self::Old => old.cloned(),
            Self::Number(x) => Some(V::Small(x)),
            Self::Result(i) => Some(V::Small(bank[i])),
        }
    }
}

// Evaluate even unused instructions. A non-integer, overflow or zero
// denominator must return to the original program before publication.
pub(super) fn evaluate(
    code: &Code,
    offset: usize,
    bank: &mut Bank,
    item: &V,
    old: Option<&V>,
) -> Option<()> {
    for (i, &(op, a, b)) in code.iter().enumerate() {
        let x = a.integer(bank, item, old)?;
        let y = b.integer(bank, item, old)?;
        bank[offset + i] = match op {
            Op::Binary(Arithmetic::Add) => x.checked_add(y)?,
            Op::Binary(Arithmetic::Sub) => x.checked_sub(y)?,
            Op::Binary(Arithmetic::Mul) => x.checked_mul(y)?,
            Op::Division(div) => div.checked(x, y)?,
            _ => return None,
        };
    }
    Some(())
}

// A wrapper can compute the key, but the other argument must be the
// unchanged accumulator and the next instruction must return the call.
pub(in super::super) struct Key {
    code: Code,
    key: Input,
    pair: bool,
}

impl Key {
    pub fn item() -> Self {
        Self {
            code: Code::new(),
            key: Input::Item,
            pair: false,
        }
    }

    pub fn lower(p: &Program, pc: usize, up: &[V]) -> Option<(Self, u32, u32, CallMode)> {
        let mut state = State::new(p, pc, up);
        let (
            code,
            Instr::Call {
                dest,
                function: Src::Function(id),
                args,
                tail,
                edge: Edge::Ordinary,
            },
        ) = state.prefix(None)?
        else {
            return None;
        };
        if !matches!(p.code.get(state.pc),Some(Instr::Return(Src::Local(i)|Src::Take(i))) if *i==dest)
        {
            return None;
        }
        let (tree, key) = match args.slice(p) {
            [Src::Local(1) | Src::Take(1), k] => (1, state.read(*k)?),
            [k, Src::Local(1) | Src::Take(1)] => (2, state.read(*k)?),
            _ => return None,
        };
        Some((
            Self {
                code,
                key,
                pair: state.pair,
            },
            id,
            tree,
            CallMode {
                tail,
                edge: Edge::Ordinary,
            },
        ))
    }

    pub fn run(&self, item: &V) -> Option<V> {
        if item.mobile() || self.pair && !matches!(item,V::Tuple(fields,false) if fields.len()==2) {
            return None;
        }
        let mut bank = Bank::default();
        evaluate(&self.code, 0, &mut bank, item, None)?;
        self.key.read(&bank, item, None)
    }
}
