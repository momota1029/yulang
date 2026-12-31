//! Interpret the checked loop symbolically. Mutating a VM slot produces
//! a fresh definition. Only the selected continuation can consume it.
use super::*;

mod arrays;
mod available;
mod control;
mod functions;
mod inner;
mod tail;
use cache::{Guard, Location};
use functions::Callee;
mod effects;
mod joins;
mod products;
mod rows;
pub(super) mod short;

pub(super) fn build<const TRACE: bool>(
    m: &Machine<'_, TRACE>,
    site: Site,
) -> Option<(Template, Bindings)> {
    let p = m.p;
    let mut b = Builder {
        m,
        p,
        item: 0,
        functions: Vec::new(),
        stack: SmallVec::new(),
        body: Template {
            pc: m.pc,
            site: Some(site),
            ..Template::default()
        },
        args: Bindings::default(),
        roots: SmallVec::new(),
        inputs: SmallVec::new(),
        products: Vec::new(),
        names: Vec::new(),
        handlers: Vec::new(),
        budget: 512,
        response: None,
        available: available::Available::default(),
        spare: SmallVec::new(),
    };
    // A column traversal starts with its index, addressing and reads.
    // Reserve the common short plan before emitting the first definition.
    if matches!(
        site,
        Site::Fold {
            column: Some(_),
            ..
        } | Site::Map {
            column: Some(_),
            ..
        }
    ) {
        b.body.plan.nodes.reserve(16);
    }
    let index = b.emit(Kind::Int, Op::Index)?;
    let mut k = Continuation::default();
    k.slots.push(Term::Value(index));
    match site {
        Site::Loop { item, exit, column } => {
            b.item = item;
            k.slots[0] = b.element(column, index)?;
            let mut enter = m.pc + 1;
            if matches!(p.code.get(enter), Some(Instr::Unpack(..))) {
                b.statements(&mut k, enter, enter + 1)?;
                enter += 1;
            }
            b.iteration(&mut k, m.pc, enter, exit, item.checked_sub(1)?, 0)?;
        }
        Site::Fold { fun, acc, column } => {
            let seed = b.accumulator(acc)?;
            let x = b.element(column, index)?;
            let callee = b.input(fun)?;
            let result = b.apply(&mut k, callee, vec![seed, x], CallMode::default(), 0)?;
            b.carry(&mut k, result)?;
            b.body.result = Some(0);
        }
        Site::Map { fun, column } => {
            let x = b.element(column, index)?;
            let callee = b.input(fun)?;
            let result = b.apply(&mut k, callee, vec![x], CallMode::default(), 0)?;
            b.collect(result)?;
        }
        Site::Recursion(counter) => b.cycle(&mut k, counter, index)?,
    }
    if b.body.cells.is_empty()
        && b.body.arrays.is_empty()
        && b.body.handler.is_none()
        && b.body.result.is_none()
        && b.body.plan.mapped.is_empty()
    {
        return None;
    }
    // Direct reads of a cell's storage must not be hoisted as uniforms.
    // Two references to one cell already share the same version slot.
    for &(src, _) in &b.inputs {
        if let Src::Local(i) = src
            && (b.body.cells.iter().any(|&(pos, _)| pos == i as usize)
                || b.body.arrays.iter().any(|a| a.offset == i as usize))
        {
            return None;
        }
    }
    b.body.installs = k.installs;
    b.body.plan.outputs = (0..b.roots.len()).map(|i| k.current(&b, i)).collect();
    Some((b.body, b.args))
}

struct Builder<'m, 'p, const TRACE: bool> {
    m: &'m Machine<'p, TRACE>,
    p: &'p Program,
    item: u32,
    body: Template,
    args: Bindings,
    roots: SmallVec<[Id; 4]>,
    inputs: SmallVec<[(Src, Term); 2]>,
    functions: Vec<Callee>,
    stack: SmallVec<[usize; 8]>,
    products: Vec<Vec<Term>>,
    names: Vec<Arc<[Arc<str>]>>,
    handlers: Vec<usize>,
    response: Option<linear::Response<'m>>,
    available: available::Available,
    spare: SmallVec<[Continuation; 2]>,
    budget: usize,
}

// This is not a captured VM stack. The continuation is consumed by
// a tail transfer. Its only fork is a pair of mutually exclusive edges.
#[derive(Default)]
struct Continuation {
    slots: Vec<Term>,
    versions: Vec<Id>,
    installs: usize,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Term {
    Value(Id),
    Object(usize),
    Column(usize, usize),
    Array(usize, usize),
    Function(usize),
    Tuple(usize),
    Record(usize, usize),
    List(usize),
    // Only the first length entries are members of the selected list.
    Prefix(usize, Id),
    // Finite range expansion is private to unrolling, never a list result.
    Range(usize),
    Unit,
    // A value whose representation is not available after the join.
    // It must be overwritten before any instruction can inspect it.
    Dead,
}

impl Term {
    fn id(self) -> Option<Id> {
        if let Self::Value(i) = self {
            Some(i)
        } else {
            None
        }
    }
}

impl Continuation {
    fn write(&mut self, item: u32, dst: u32, value: Term) -> Option<()> {
        let i = dst.checked_sub(item)? as usize;
        if i > self.slots.len() || i >= 128 {
            return None;
        }
        self.slots.truncate(i);
        self.slots.push(value);
        Some(())
    }

    fn current<const T: bool>(&self, b: &Builder<'_, '_, T>, slot: usize) -> Id {
        self.versions.get(slot).copied().unwrap_or(b.roots[slot])
    }

    fn bind<const T: bool>(&mut self, b: &Builder<'_, '_, T>, slot: usize, x: Id) -> Option<()> {
        if b.kind(x) != b.kind(b.roots[slot]) {
            return None;
        }
        self.versions
            .extend_from_slice(&b.roots[self.versions.len()..]);
        self.versions[slot] = x;
        Some(())
    }
}

impl<const T: bool> Builder<'_, '_, T> {
    fn emit(&mut self, kind: Kind, op: Op) -> Option<Id> {
        let nodes = &mut self.body.plan.nodes;
        let id = nodes.len();
        if id >= MAX_NODES {
            return None;
        }
        nodes.push(Node { kind, op });
        Some(id)
    }

    fn kind(&self, x: Id) -> Kind {
        self.body.plan.nodes[x].kind
    }

    fn literal(&mut self, x: Word) -> Option<Id> {
        let (kind, bits) = Kind::pack(x)?;
        self.value(kind, Op::Constant(bits))
    }

    fn as_float(&mut self, x: Id) -> Option<Id> {
        match self.kind(x) {
            Kind::Real => Some(x),
            Kind::Int => self.value(Kind::Real, Op::ToFloat(x)),
            Kind::Bit => None,
        }
    }

    fn binary(&mut self, op: Arithmetic, x: Id, y: Id) -> Option<Id> {
        // CheckedFloat.pair. The input guards fix the representations
        // for this plan. Convert only on the edge that uses both values.
        let (x, y) = match (self.kind(x), self.kind(y)) {
            (Kind::Real, Kind::Int) => (x, self.as_float(y)?),
            (Kind::Int, Kind::Real) => (self.as_float(x)?, y),
            (a, b) if a == b => (x, y),
            _ => return None,
        };
        let kind = self.kind(x);
        if (kind == Kind::Bit && op != Arithmetic::Eq)
            || (op == Arithmetic::Div && kind != Kind::Real)
        {
            return None;
        }
        if let (Op::Constant(a), Op::Constant(b)) =
            (self.body.plan.nodes[x].op, self.body.plan.nodes[y].op)
            && let Some(v) = kind.unpack(a).binary(op, kind.unpack(b))
        {
            return self.literal(v);
        }
        // The operands have already been emitted, including any checked
        // reads. Only discard an operation that cannot overflow. In
        // particular these identities must not change a floating zero.
        if kind == Kind::Int {
            match (op, self.body.plan.nodes[x].op, self.body.plan.nodes[y].op) {
                (Arithmetic::Add | Arithmetic::Sub, _, Op::Constant(0))
                | (Arithmetic::Mul, _, Op::Constant(1)) => return Some(x),
                (Arithmetic::Add, Op::Constant(0), _) | (Arithmetic::Mul, Op::Constant(1), _) => {
                    return Some(y);
                }
                _ => {}
            }
        }
        let result = match op {
            Arithmetic::Less | Arithmetic::Greater | Arithmetic::Eq => Kind::Bit,
            _ => kind,
        };
        self.value(result, Op::Binary(op, x, y))
    }

    fn divide(&mut self, op: real::IntegerDivision, x: Id, y: Id) -> Option<Id> {
        if self.kind(x) != Kind::Int || self.kind(y) != Kind::Int {
            return None;
        }
        self.value(Kind::Int, Op::Divide(op, x, y))
    }

    fn read(&mut self, k: &Continuation, src: Src) -> Option<Term> {
        let src = match src {
            Src::Take(i) => Src::Local(i),
            _ => src,
        };
        match src {
            Src::Local(i) if i >= self.item => {
                let t = *k.slots.get((i - self.item) as usize)?;
                (t != Term::Dead).then_some(t)
            }
            Src::Unit => Some(Term::Unit),
            Src::Local(i) if i + 1 == self.item => None, // The VM cursor changes on the back edge.
            Src::Up(i) if !self.stack.is_empty() => {
                let f = &self.functions[*self.stack.last()?];
                f.captures.get(i as usize).copied()
            }
            Src::Local(_)
            | Src::Up(_)
            | Src::Small(_)
            | Src::Const(_)
            | Src::Bit(_)
            | Src::Function(_)
            | Src::Global(_) => self.input(src),
            _ => None,
        }
    }

    fn initial(&mut self, i: u32) -> Option<usize> {
        let offset = i as usize;
        let slot = self.root(Word::number(self.m.regs.get(self.m.base + offset)?)?)?;
        self.body.cells.push((offset, slot));
        Some(slot)
    }

    fn root(&mut self, word: Word) -> Option<usize> {
        let slot = self.roots.len();
        if slot >= 16 {
            return None;
        }
        let (kind, bits) = Kind::pack(word)?;
        let id = self.emit(kind, Op::State(slot))?;
        self.roots.push(id);
        self.args.state.push(bits);
        Some(slot)
    }

    fn location(&mut self, r: Src) -> Option<usize> {
        let (Src::Local(i) | Src::Take(i)) = r else {
            return None;
        };
        if i + 1 >= self.item {
            return None;
        }
        let pos = self.m.cell(r).ok()?;
        let offset = pos.checked_sub(self.m.base)?;
        if offset >= self.item as usize - 1 {
            return None;
        }
        if !self.body.references.contains(&(i, offset)) {
            self.body.references.push((i, offset));
        }
        Some(offset)
    }

    fn cell(&mut self, offset: usize) -> Option<usize> {
        if let Some(&(_, slot)) = self.body.cells.iter().find(|&&(o, _)| o == offset) {
            return Some(slot);
        }
        let slot = self.root(Word::number(self.m.regs.get(self.m.base + offset)?)?)?;
        self.body.cells.push((offset, slot));
        Some(slot)
    }
}
