//! Walk all forward paths of the function once. Inlined helpers and
//! argument thunks have their own register names. A self call is a jump
//! to the entry with new arguments and possibly a result continuation.
use super::*;

mod calls;
mod effects;
use cache::Binding;

pub(super) fn compile<'a, const TRACE: bool>(
    vm: &'a Machine<'_, TRACE>,
    id: u32,
    tree: usize,
) -> Option<Template> {
    let f = &vm.p.functions[id as usize];
    if tree >= f.arity || f.arity > ARGS || !eligible(f) {
        return None;
    }
    let mut b = Builder {
        vm,
        tree,
        children: 0,
        id,
        params: Terms::new(),
        plan: Template {
            id,
            code: Vec::new(),
            width: ARGS,
            bindings: Vec::new(),
            handler: None,
            references: Vec::new(),
            grants: Vec::new(),
            #[cfg(all(feature = "jit", target_pointer_width = "64"))]
            heat: native::Heat::default(),
        },
        fixed: 0,
        mobile_tuple: false,
        functions: Vec::new(),
        tuples: Vec::new(),
        next: ARGS as u16,
        fuel: 256,
        recursive: false,
    };
    let callee = b.import(Src::Local(0))?;
    for (i, arg) in vm.regs[vm.base + 1..].iter().enumerate() {
        let param = if Cell::input(arg).is_some() {
            b.plan.bindings.push(Binding::Argument(i));
            Term::Value(Name(i as u16))
        } else {
            b.import(Src::Local(1 + i as u32))?
        };
        b.params.push(param);
    }
    if b.params.len() != f.arity {
        return None;
    }
    let mut path = vec![Frame::new(f.pc, id, callee, &b.params, 0)];
    let mut pending = Vec::new();
    loop {
        b.follow(&mut path, &mut pending)?;
        let Some((at, other, next, children)) = pending.pop() else {
            break;
        };
        let target = b.plan.code.len();
        match &mut b.plan.code[at] {
            Step::Case(_, _, _, miss) | Step::Unless(_, miss) => *miss = target,
            _ => return None,
        }
        path = other;
        b.next = next;
        b.children = children;
    }
    (b.recursive && !(b.mobile_tuple && b.plan.handler.is_some())).then_some(b.plan)
}

fn eligible(f: &Function) -> bool {
    matches!(f.entry, Entry::Code) && f.delayed | f.erased | f.records == 0 && f.lists.is_empty()
}

struct Builder<'a, 'p, const TRACE: bool> {
    vm: &'a Machine<'p, TRACE>,
    id: u32,
    tree: usize,
    children: u128,
    params: Terms,
    plan: Template,
    fixed: u16,
    mobile_tuple: bool,
    functions: Vec<Callable>,
    tuples: Vec<Terms>,
    next: u16,
    fuel: usize,
    recursive: bool,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Term {
    Value(Name),
    Code(u32),
    Width,
    Function(usize),
    Tuple(usize),
}

impl Term {
    fn value(self) -> Option<Name> {
        if let Self::Value(x) = self {
            Some(x)
        } else {
            None
        }
    }
}

type Terms = SmallVec<[Term; 4]>;
type Pending = Vec<(usize, Vec<Frame>, u16, u128)>;

#[derive(Clone)]
struct Callable {
    id: u32,
    up: Terms,
    prefix: Terms,
}

#[derive(Clone)]
struct Frame {
    pc: usize,
    root: u32,
    regs: SmallVec<[Term; 12]>,
    dest: u32,
}

impl Frame {
    fn new(pc: usize, root: u32, callee: Term, args: &[Term], dest: u32) -> Self {
        let mut regs = SmallVec::new();
        regs.push(callee);
        regs.extend_from_slice(args);
        Self {
            pc,
            root,
            regs,
            dest,
        }
    }

    fn put(&mut self, dst: u32, value: Term) -> Option<()> {
        let at = dst as usize;
        if at == 0 || at > self.regs.len() {
            return None;
        }
        self.regs.truncate(at);
        self.regs.push(value);
        Some(())
    }
}

impl<'a, const TRACE: bool> Builder<'a, '_, TRACE> {
    // Only specialize recursive calls on strict subvalues of the
    // scrutinee. In particular, retrying the same tree with a different
    // counter or a captured tree cannot keep this loop running.
    fn child(&self, x: Name) -> bool {
        x.0 < 128 && self.children & (1 << x.0) != 0
    }

    fn project(&mut self, parent: Name, dst: u16) {
        if parent.0 as usize == self.tree || self.child(parent) {
            self.children |= 1 << dst;
        }
    }

    fn reserve(&mut self, n: u16) -> Option<u16> {
        let index = self.next;
        self.next = index.checked_add(n)?;
        if self.next > 128 {
            return None;
        }
        self.plan.width = self.plan.width.max(self.next as usize);
        Some(index)
    }

    fn bind(&mut self, frame: &mut Frame, dst: u32) -> Option<u16> {
        let name = self.reserve(1)?;
        frame.put(dst, Term::Value(Name(name)))?;
        Some(name)
    }

    fn read(&mut self, frame: &Frame, x: Src) -> Option<Term> {
        match x {
            Src::Local(i) | Src::Take(i) => frame.regs.get(i as usize).copied(),
            Src::Up(i) => {
                let Term::Function(n) = frame.regs[0] else {
                    return None;
                };
                self.functions[n].up.get(i as usize).copied()
            }
            Src::Function(id) => Some(Term::Code(id)),
            Src::Small(n) => self.literal(Word::Int(n as i64)),
            Src::Unit => self.literal(Word::Unit),
            Src::Bit(b) => self.literal(Word::Bit(b)),
            Src::Global(_) | Src::Const(_) => self.import(x),
            _ => None,
        }
    }

    fn args(&mut self, frame: &Frame, args: Args) -> Option<Terms> {
        if args.count > 16 {
            return None;
        }
        args.slice(self.vm.p)
            .iter()
            .map(|&x| self.read(frame, x))
            .collect()
    }

    fn follow(&mut self, path: &mut Vec<Frame>, pending: &mut Pending) -> Option<()> {
        use super::Step;
        use Instr::*;
        let p = self.vm.p;
        loop {
            self.fuel = self.fuel.checked_sub(1)?;
            let frame = path.last_mut()?;
            let op = *p.code.get(frame.pc)?;
            frame.pc += 1;
            let step = match op {
                Case(x, arm, to) => {
                    let x = self.read(frame, x)?.value()?;
                    self.fork(path, pending, to)?;
                    let payload = match p.cases[arm as usize].payload {
                        Some(i) => Some(self.bind(path.last_mut()?, i)?),
                        None => None,
                    };
                    if let Some(dst) = payload {
                        self.project(x, dst);
                    }
                    Step::Case(x, arm, payload, 0)
                }
                Unless(x, to) => {
                    let test = self.read(frame, x)?.value()?;
                    self.fork(path, pending, to)?;
                    Step::Unless(test, 0)
                }
                Jump(to) if to >= frame.pc => {
                    frame.pc = to;
                    continue;
                }
                Copy(dst, src) => {
                    let x = self.read(frame, src)?;
                    frame.put(dst, x)?;
                    continue;
                }
                Unpack(dst, src, n) if (1..=16).contains(&n) => {
                    let x = self.read(frame, src)?;
                    if let Term::Tuple(t) = x {
                        let fields = &self.tuples[t];
                        if fields.len() != n as usize {
                            return None;
                        }
                        for (i, &field) in fields.iter().enumerate() {
                            frame.put(dst + i as u32, field)?;
                        }
                        continue;
                    }
                    let x = x.value()?;
                    let start = self.reserve(n as u16)?;
                    for i in 0..n {
                        self.project(x, start + i as u16);
                        frame.put(dst + i, Term::Value(Name(start + i as u16)))?;
                    }
                    Step::Unpack(x, start, n as u16)
                }
                Project(dst, src, key) => {
                    let Projection::Item(i) = p.projections[key as usize] else {
                        return None;
                    };
                    let x = self.read(frame, src)?;
                    if let Term::Tuple(t) = x {
                        frame.put(dst, *self.tuples[t].get(i)?)?;
                        continue;
                    }
                    let x = x.value()?;
                    let dst = self.bind(frame, dst)?;
                    self.project(x, dst);
                    Step::Item(x, i, dst)
                }
                Build(dst, shape) => {
                    let Product::Tuple(args) = p.products[shape as usize] else {
                        return None;
                    };
                    let fields = self.args(frame, args)?;
                    frame.put(dst, Term::Tuple(self.tuples.len()))?;
                    self.tuples.push(fields);
                    continue;
                }
                Send(dst, key, payload) => {
                    let payload = self.read(frame, payload)?.value()?;
                    let dst = self.bind(frame, dst)?;
                    if self.send(key, payload, dst)? {
                        return Some(());
                    }
                    continue;
                }
                Load(dst, x) => {
                    let cell = self.state(frame, x)?;
                    Step::Load(cell, self.bind(frame, dst)?)
                }
                Store(r, x, path) if p.updates[path as usize].is_empty() => {
                    Step::Store(self.state(frame, r)?, self.read(frame, x)?.value()?)
                }
                Width(dst, key) => {
                    // Width is pure, and only an opaque witness here. It
                    // cannot escape as data or influence an arithmetic op.
                    let rule = p.widths.get(key as usize)?;
                    if rule.owner != Src::Local(0) {
                        return None;
                    }
                    self.args(frame, rule.inputs)?;
                    frame.put(dst, Term::Width)?;
                    continue;
                }
                Cast(dst, x, _) | Widen(dst, x, ..) if p.requires_float(op) => {
                    let value = self.read(frame, x)?.value()?;
                    Step::ToFloat(value, self.bind(frame, dst)?)
                }
                Widen(dst, x, witness, _) => {
                    if !matches!(witness, Src::Minimum(_))
                        && self.read(frame, witness)? != Term::Width
                    {
                        return None;
                    }
                    // Widen always leaves V::Float untouched regardless of
                    // the selected width. For any other value retry the VM.
                    let value = self.read(frame, x)?.value()?;
                    frame.put(dst, Term::Value(value))?;
                    Step::RequireFloat(value)
                }
                Binary(dst, op, x, y) => {
                    let a = self.read(frame, x)?.value()?;
                    let b = self.read(frame, y)?.value()?;
                    Step::Binary(a, op, b, self.bind(frame, dst)?)
                }
                Not(dst, x) => {
                    let x = self.read(frame, x)?.value()?;
                    Step::Not(x, self.bind(frame, dst)?)
                }
                Primitive(dst, Builtin::Native(op), args, _) => {
                    let terms = self.args(frame, args)?;
                    let dst = self.bind(frame, dst)?;
                    match (op, terms.as_slice()) {
                        (primitive::Op::Length, [x]) => Step::Length(x.value()?, dst),
                        (_, [x, y]) => Step::Divide(
                            x.value()?,
                            real::IntegerDivision::primitive(op)?,
                            y.value()?,
                            dst,
                        ),
                        _ => return None,
                    }
                }
                Closure(dst, id, args) => {
                    let up = self.args(frame, args)?;
                    let f = self.closure(id, up, Terms::new());
                    frame.put(dst, f)?;
                    continue;
                }
                Argument(dst, callee, src, ready) => {
                    let target = self.read(frame, callee)?;
                    self.strict(target)?;
                    let value = self.read(frame, src)?;
                    if ready {
                        frame.put(dst, value)?;
                    } else {
                        // Force only after checking the receiving parameter.
                        self.call(path, value, Terms::new(), dst, CallMode::default())?;
                    }
                    continue;
                }
                Call {
                    dest,
                    function,
                    args,
                    tail,
                    edge,
                } => {
                    let callee = self.read(frame, function)?;
                    let inputs = self.args(frame, args)?;
                    if self.call(path, callee, inputs, dest, CallMode { tail, edge })? {
                        return Some(());
                    }
                    continue;
                }
                Return(x) => {
                    let term = self.read(frame, x)?;
                    let dest = path.pop()?.dest;
                    if let Some(frame) = path.last_mut() {
                        frame.put(dest, term)?;
                        continue;
                    }
                    self.plan.code.push(Step::Return(term.value()?));
                    return Some(());
                }
                Missing => {
                    self.plan.code.push(Step::Reject);
                    return Some(());
                }
                _ => return None,
            };
            self.plan.code.push(step);
        }
    }

    fn fork(&self, path: &[Frame], pending: &mut Pending, to: usize) -> Option<()> {
        if to < path.last()?.pc || pending.len() >= 32 {
            return None;
        }
        let mut other = path.to_vec();
        other.last_mut()?.pc = to;
        pending.push((self.plan.code.len(), other, self.next, self.children));
        Some(())
    }
}
