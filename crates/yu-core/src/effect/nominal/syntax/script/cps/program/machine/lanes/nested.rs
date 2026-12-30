//! Abstract the outer callback over an unknown row. Only an invariant
//! inner sequence and a single traversal can be lifted. The inner
//! result may be returned directly, or combined with the outer seed by
//! one checked arithmetic operation after an independent reduction.
use super::*;
use std::num::NonZeroUsize;

#[derive(Clone, Copy)]
enum Binding<'a> {
    Data(&'a V),
    Int(i64),
    Span(i64, usize),
    Row,
    Seed,
    Empty,
    Callback,
    Result,
    Combined,
}

impl Binding<'_> {
    fn integer(self) -> Option<i64> {
        match self {
            Self::Int(x) => Some(x),
            Self::Data(V::Small(x)) => Some(*x),
            _ => None,
        }
    }
}

struct Frame<'a> {
    captures: &'a [V],
    constants: &'a [V],
    locals: SmallVec<[Binding<'a>; 12]>,
}

impl<'a> Frame<'a> {
    fn read(&self, x: Src) -> Option<Binding<'a>> {
        match x {
            Src::Small(i) => Some(Binding::Int(i.into())),
            Src::Const(i) => Some(Binding::Data(self.constants.get(i as usize)?)),
            Src::Up(i) => Some(Binding::Data(self.captures.get(i as usize)?)),
            // A last use reads the same value before releasing the slot.
            Src::Local(i) | Src::Take(i) if i != 0 => self.locals.get(i as usize - 1).copied(),
            _ => None,
        }
    }
}

struct Inner<'a> {
    function: u32,
    captures: SmallVec<[V; 4]>,
    row: Option<u32>,
    columns: Source<'a>,
    width: usize,
    cast: Option<Base>,
    reset: Option<Word>,
    combine: Option<(Arithmetic, bool)>,
}

// Cache the proof obligations and typed operations only. A changed
// callee, partial application or representation must satisfy all of
// them again before we can run any code with the new captures.
pub(super) struct Template {
    function: u32,
    row: Option<u32>,
    item: Kind,
    plan: real::Guarded,
    code: Rc<Kernel>,
}

impl Engine {
    fn bind<const TRACE: bool>(
        &mut self,
        p: &Program,
        inner: &Inner,
        seed: Option<Kind>,
        item: Kind,
    ) -> Option<(Rc<Kernel>, [i64; real::SLOTS])> {
        let mut words = [Word::Unit; real::SLOTS];
        for entry in &self.templates {
            if entry.function == inner.function
                && entry.row == inner.row
                && entry.item == item
                && entry.code.fold.then(|| entry.code.result()) == seed
                && entry.plan.bind(p, &inner.captures, &mut words).is_some()
                && let Some(args) = entry.code.arguments(&words)
            {
                return Some((entry.code.clone(), args));
            }
        }
        let body = &p.functions[inner.function as usize];
        let plan = real::specialize::<TRACE>(p, body, &inner.captures)?;
        plan.bind(p, &inner.captures, &mut words)?;
        let code = Rc::new(Kernel::lower(&plan, &words, seed, item, inner.row)?);
        let args = code.arguments(&words)?;
        if self.templates.len() < 8 {
            self.templates.push(Template {
                function: inner.function,
                row: inner.row,
                item,
                plan,
                code: code.clone(),
            });
        }
        Some((code, args))
    }
}

fn project<'a, const MAP: bool>(
    p: &Program,
    f: &Function,
    up: &'a [V],
    constants: &'a [V],
    first: i64,
) -> Option<Inner<'a>> {
    use Binding::*;
    let mut frame = Frame {
        captures: up,
        constants,
        locals: SmallVec::new(),
    };
    if !MAP {
        frame.locals.push(Seed);
    }
    frame.locals.push(Row);
    let mut callee = None;
    let mut traversal: Option<Inner> = None;
    let mut pc = f.pc;
    for _ in 0..32 {
        let (dst, value) = match *p.code.get(pc)? {
            Instr::Copy(d, x) => (d, frame.read(x)?),
            Instr::Project(d, x, field) => {
                let Data(obj) = frame.read(x)? else {
                    return None;
                };
                let Projection::Named(name) = &p.projections[field as usize] else {
                    return None;
                };
                (d, Data(obj.named_field(name).ok()?))
            }
            Instr::Range(d, lo, hi, inclusive) => {
                let start = frame.read(lo)?.integer()?;
                let end = frame.read(hi)?.integer()?;
                let size = i128::from(end) - i128::from(start) + i128::from(inclusive);
                (d, Span(start, usize::try_from(size).ok()?))
            }
            Instr::Build(d, idx) if matches!(&p.products[idx as usize], Product::List(items) if items.is_empty()) => {
                (d, Empty)
            }
            Instr::Jump(to) if to > pc => {
                pc = to;
                continue;
            }
            Instr::Closure(d, id, args) if callee.is_none() && traversal.is_none() => {
                let inner = p.functions.get(id as usize)?;
                if !inner.numeric
                    || inner.arity != f.arity
                    || args.count as usize > real::inputs::LIMIT
                {
                    return None;
                }
                let mut captures = SmallVec::new();
                let mut row = None;
                for &arg in args.slice(p) {
                    let v = match frame.read(arg)? {
                        Data(v) => v.clone(),
                        Int(x) => V::Small(x),
                        Row if row.is_none() => {
                            row = Some(captures.len() as u32);
                            V::Small(first)
                        }
                        _ => return None,
                    };
                    captures.push(v);
                }
                callee = Some((id, captures, row));
                (d, Callback)
            }
            Instr::Map(fun, d) | Instr::Reduce(fun, d) if traversal.is_none() => {
                if matches!(p.code[pc], Instr::Map(..)) != MAP
                    || !matches!(frame.read(fun)?, Callback)
                {
                    return None;
                }
                let reset = match (MAP, frame.read(Src::Local(d))?) {
                    (true, Empty) | (false, Seed) => None,
                    (false, Int(n)) => Some(Word::Int(n)),
                    (false, Data(v)) => Some(Word::number(v)?),
                    _ => return None,
                };
                let Instr::Step(_, seq, position, exit) = *p.code.get(pc + 1)? else {
                    return None;
                };
                if frame.read(position)?.integer()? != 0 || exit <= pc + 1 {
                    return None;
                }
                let (columns, width) = match frame.read(seq)? {
                    Span(start, n) => (Source::Range(start), n),
                    Data(v) => Source::from(v)?,
                    _ => return None,
                };
                let (function, captures, row) = callee.take()?;
                traversal = Some(Inner {
                    function,
                    captures,
                    row,
                    columns,
                    width,
                    cast: None,
                    reset,
                    combine: None,
                });
                // The original Step loop has no other observable
                // outputs. Do not infer anything about its temporaries.
                pc = exit;
                frame.locals.truncate((d as usize).checked_sub(1)?);
                frame.locals.push(Result);
                continue;
            }
            Instr::Binary(d, op, a, b)
                if !MAP
                    && matches!(
                        op,
                        Arithmetic::Add | Arithmetic::Sub | Arithmetic::Mul | Arithmetic::Div
                    ) =>
            {
                let inner = traversal.as_mut()?;
                if inner.reset.is_none() || inner.combine.is_some() {
                    return None;
                }
                let reverse = match (frame.read(a)?, frame.read(b)?) {
                    (Seed, Result) => false,
                    (Result, Seed) => true,
                    _ => return None,
                };
                inner.combine = Some((op, reverse));
                (d, Combined)
            }
            Instr::Cast(d, x, i) if matches!(frame.read(x)?, Result | Combined) => {
                let layout = &p.conversions[i as usize];
                let shape = match (MAP, layout) {
                    (true, Shape::List(item)) => item.as_ref(),
                    (false, item) => item,
                    _ => return None,
                };
                let Shape::Number(base) = shape else {
                    return None;
                };
                let cast = &mut traversal.as_mut()?.cast;
                if cast.is_some_and(|v| v != *base) {
                    return None;
                }
                *cast = Some(*base);
                (d, frame.read(x)?)
            }
            Instr::Return(x) => {
                let inner = traversal?;
                return match (frame.read(x)?, inner.reset, inner.combine) {
                    (Result, None, None) | (Combined, Some(_), Some(_)) => Some(inner),
                    _ => None,
                };
            }
            _ => return None,
        };
        let index = (dst as usize).checked_sub(1)?;
        if index > frame.locals.len() {
            return None;
        }
        frame.locals.truncate(index);
        frame.locals.push(value);
        pc += 1;
    }
    None
}

impl<const TRACE: bool> Machine<'_, TRACE> {
    pub(in super::super) fn nested<const MAP: bool>(
        &mut self,
        id: u32,
        up: &[V],
        seq: Src,
        value: Word,
    ) -> Option<V> {
        let f = &self.p.functions[id as usize];
        if f.strict != Some(id) || f.next.is_some() {
            return None;
        }
        let sequence = self.read(seq).ok()?;
        let (source, height) = Source::from(&sequence)?;
        if height < 16 {
            return None;
        }
        let Word::Int(first) = source.word(0)? else {
            return None;
        };
        let inner = project::<MAP>(self.p, f, up, &self.constants, first)?;
        let width = NonZeroUsize::new(inner.width)?;
        let n = height.checked_mul(inner.width)?;
        if !(128..=MAX_CELLS).contains(&n) {
            return None;
        }
        let (rows, ty) = Axis::prepare(&source, 0, height)?;
        if ty != Kind::Int {
            return None;
        }
        let (cols, item) = Axis::prepare(&inner.columns, 0, inner.width)?;
        let grid = Grid {
            columns: SmallVec::new(),
            rows,
            cols,
            height,
            width: inner.width,
        };
        let seed = if MAP { None } else { Some(Kind::of(value)?) };
        let engine = self.lanes.get_or_insert_with(Default::default);
        let (code, env) = engine.bind::<TRACE>(self.p, &inner, seed, item)?;
        if inner.cast.is_some_and(|t| t != code.result().base()) {
            return None;
        }
        let mut data = Vec::new();
        let init = if let Some(k) = seed {
            k.pack(value)?
        } else {
            data.try_reserve_exact(n).ok()?;
            0
        };
        let (acc, route) = if let Some((op, reverse)) = inner.combine {
            let kind = seed?;
            if kind == Kind::Bit
                || code.result() != kind
                || (op == Arithmetic::Div && kind != Kind::Real)
            {
                return None;
            }
            let finish = portable::RowEnd {
                op,
                reverse,
                seed: kind.pack(inner.reset?)?,
            };
            let acc = engine.portable.blocks(
                &code,
                &grid,
                &env,
                scalar(init),
                &mut data,
                Some(finish),
            )?;
            (acc, Route::Portable)
        } else {
            engine.run(&code, &grid, &env, scalar(init), &mut data, None)?
        };
        if TRACE {
            self.report.grouped_steps += n;
            route.count(&mut self.report, n);
            let calls = n * code.counts.0;
            self.report.calls += height + n + calls;
            self.report.nested_numeric += calls;
            self.report.numeric_calls += calls;
            self.report.tails += n * code.counts.1;
            self.report.callback_plans += n;
            self.report.repeated_steps += n - 1;
            if MAP {
                self.report.numeric_calls += n;
                self.report.mapped += n;
            } else {
                self.report.reduced += n;
            }
        }
        Some(if MAP {
            V::packed(code.result().base(), data, Some(width))
        } else {
            code.result().unpack(acc[0]).expand()
        })
    }
}
