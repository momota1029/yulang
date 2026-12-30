//! Resolve the immutable inputs at this traversal only. No borrowed
//! value or register number from the current activation is cached.
use super::*;

pub(in super::super::super) struct Bound<'a> {
    pub plan: Guarded,
    pub values: Vec<&'a V>,
    pub projections: &'a [Projection],
    pub prefix_base: Option<Base>,
    pub prepend: bool,
}

pub(super) struct Context<'a> {
    pub globals: &'a [Option<V>],
    pub outer: &'a [V],
    pub item: u8,
    pub second: Option<u32>,
    pub reduction: Option<short::Reduction>,
    pub select: bool,
    pub prepend: Option<bool>,
    pub prefix_base: Option<Base>,
}

pub(in super::super::super) fn bind<'a, const TRACE: bool>(
    p: &'a Program,
    id: u32,
    up: &'a [V],
    globals: &'a [Option<V>],
    seeds: usize,
    select: bool,
) -> Option<Bound<'a>> {
    let f = p.functions.get(id as usize)?;
    if !strict(p, f, id) || seeds >= SLOTS {
        return None;
    }
    // A selected prefix is opaque. Its incoming representation and
    // every appended item are checked by Engine::aligned, including
    // the type required by the parameter (SelectedArgument.recheck).
    let prefix_base = match f.lists.as_slice() {
        [] => None,
        [(0, Shape::List(element))] if select => {
            let Shape::Number(base @ (Base::Int | Base::Float | Base::Bool)) = element.as_ref()
            else {
                return None;
            };
            Some(*base)
        }
        _ => return None,
    };
    let curried = f.next.is_some();
    if (curried && seeds < 2) || f.arity != 1 + usize::from((select || seeds != 0) && !curried) {
        return None;
    }
    let mut b = Builder::new(p, seeds + 1, Some(up), TRACE);
    b.traversal = Some(Context {
        globals,
        outer: &[],
        item: seeds as u8,
        second: f.next,
        reduction: None,
        select,
        prefix_base,
        prepend: None,
    });
    if select {
        if seeds != 0 {
            return None;
        }
        b.locals.insert(1, Name::Prefix);
    }
    if seeds > 1 {
        let values: SmallVec<[Name; 4]> = (0..seeds as u8).map(Name::Value).collect();
        let tuple = b.fields(&values)?;
        b.locals.clear();
        b.locals.extend([Name::Empty, tuple]);
        if !curried {
            b.locals.push(Name::Value(seeds as u8));
        }
    }
    let code = b.lower(f.pc)?;
    if b.traversal.as_ref()?.second.is_some()
        || code.tuple != (seeds > 1 || select)
        || code.outputs.len() != (if select { 2 } else { seeds.max(1) })
    {
        return None;
    }
    Some(Bound {
        plan: Guarded {
            code,
            inputs: b.inputs.into_boxed_slice(),
        },
        values: b.borrowed,
        projections: &p.projections,
        prefix_base: b.traversal.as_ref()?.prefix_base,
        prepend: b.traversal.as_ref()?.prepend.unwrap_or(false),
    })
}

fn strict(p: &Program, f: &Function, id: u32) -> bool {
    // Primitive selection can replace a forwarding call in place.
    // The entry still names the old strict target. Lower the actual
    // instructions and keep all parameter and operand checks.
    f.records == 0
        && f.strict.is_some_and(|entry| {
            entry == id || matches!(p.code.get(f.pc), Some(Instr::Primitive(..)))
        })
}

fn scalar_parameters(p: &Program, f: &Function, id: u32) -> bool {
    strict(p, f, id) && f.lists.is_empty()
}

impl Builder<'_> {
    pub(super) fn selecting(&self) -> bool {
        self.stack.is_empty() && self.traversal.as_ref().is_some_and(|t| t.select)
    }

    // The original list is opaque. A spread can only stand for
    // the whole accumulator, and all arms must agree on its side.
    pub(super) fn list_step(&mut self, product: u32) -> Option<Name> {
        let Product::List(parts) = &self.p.products[product as usize] else {
            return None;
        };
        let (prefix, item, front) = match *parts.as_slice() {
            [(x, false)] => return Some(Name::Singleton(self.read(x)?.index()?)),
            [(xs, true), (x, false)] => (xs, x, false),
            [(x, false), (xs, true)] => (xs, x, true),
            _ => return None,
        };
        if !matches!(self.read(prefix)?, Name::Prefix) {
            return None;
        }
        let value = self.read(item)?.index()?;
        self.extend_list(value, front)
    }

    pub(super) fn extend_list(&mut self, slot: u8, front: bool) -> Option<Name> {
        let side = &mut self.traversal.as_mut()?.prepend;
        (*side.get_or_insert(front) == front).then_some(Name::Extended(slot))
    }

    // The prefix must already have the requested representation.
    // Engine::aligned checks the result and packs each original word
    // against it. Only the new value can need widening.
    pub(super) fn cast_selection(&mut self, input: Name, to: Base) -> Option<Name> {
        let expected = &mut self.traversal.as_mut()?.prefix_base;
        if *expected.get_or_insert(to) != to {
            return None;
        }
        match input {
            Name::Prefix => Some(input),
            Name::Extended(x) => {
                let pos = self.slot()?;
                self.ops.push(Op::Cast(pos, x, to));
                Some(Name::Extended(pos))
            }
            _ => None,
        }
    }

    // The incoming list is opaque. Only an unchanged prefix or one
    // extra value can escape. A false bit discards the placeholder.
    pub(super) fn selection(&mut self, value: Name) -> Option<Output> {
        let (payload, keep) = match value {
            Name::Prefix => (self.traversal.as_ref()?.item, false),
            Name::Extended(i) => (i, true),
            _ => return None,
        };
        let mask = self.slot()?;
        self.ops.push(Op::Bit(mask, keep));
        Some(Output {
            tuple: true,
            positions: smallvec![payload, mask],
        })
    }

    // A destructuring stage can return the closure that consumes
    // the item. Both stages must lower under one instruction budget.
    pub(super) fn second_stage(&mut self, name: Name) -> Option<usize> {
        let Name::Environment(id, _) = name else {
            return None;
        };
        let context = self.traversal.as_mut()?;
        let f = self.p.functions.get(id as usize)?;
        if context.second.take()? != id
            || !scalar_parameters(self.p, f, id)
            || f.arity != 1
            || f.next.is_some()
        {
            return None;
        }
        self.locals.clear();
        self.locals.extend([name, Name::Value(context.item)]);
        Some(f.pc)
    }

    pub(super) fn eligible(&self, id: u32) -> bool {
        let f = &self.p.functions[id as usize];
        // The full body must lower within the shared instruction
        // budget. A partial stage can only return a private closure.
        f.numeric || (self.traversal.is_some() && scalar_parameters(self.p, f, id))
    }

    pub(super) fn column(&mut self, source: Src, index: Src, field: Option<u32>) -> Option<Name> {
        use inputs::Kind::Column;
        self.traversal.as_ref()?;
        let read = inputs::Read {
            turn: self.reduction_read(),
            index: self.read(index)?.index()?,
            field,
        };
        let Name::Borrowed(i) = self.read(source)? else {
            return None;
        };
        let i = i as usize;
        let Column(slot, index) = &mut self.inputs[i].kind else {
            return None;
        };
        if *index.get_or_insert(read) == read {
            return Some(Name::Value(*slot));
        }
        // Reuse an input only at the same position and projection.
        // Adjacent differences and distinct fields need separate slots.
        let path = self.inputs[i].path;
        for input in &self.inputs[i + 1..] {
            if input.path == path
                && let Column(slot, Some(at)) = input.kind
                && at == read
            {
                return Some(Name::Value(slot));
            }
        }
        if self.inputs.len() >= inputs::LIMIT {
            return None;
        }
        let slot = self.slot()?;
        self.inputs.push(inputs::Input {
            path,
            kind: Column(slot, Some(read)),
        });
        self.borrowed.push(self.borrowed[i]);
        Some(Name::Value(slot))
    }

    pub(super) fn fields(&mut self, values: &[Name]) -> Option<Name> {
        let first = self.save(values)?;
        Some(Name::Fields(Args {
            first,
            count: values.len() as u32,
        }))
    }
}
