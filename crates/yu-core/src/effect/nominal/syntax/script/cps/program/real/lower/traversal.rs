//! Resolve the immutable inputs at this traversal only. No borrowed
//! value or register number from the current activation is cached.
use super::*;

pub(in super::super::super) struct Bound<'a> {
    pub plan: Guarded,
    pub values: Vec<&'a V>,
}

pub(super) struct Context<'a> {
    pub globals: &'a [Option<V>],
    item: u8,
    second: Option<u32>,
}

pub(in super::super::super) fn bind<'a, const TRACE: bool>(
    p: &'a Program,
    id: u32,
    up: &'a [V],
    globals: &'a [Option<V>],
    seeds: usize,
) -> Option<Bound<'a>> {
    let f = p.functions.get(id as usize)?;
    if !strict(f, id) || seeds >= SLOTS {
        return None;
    }
    let curried = f.next.is_some();
    if (curried && seeds < 2) || f.arity != 1 + usize::from(seeds != 0 && !curried) {
        return None;
    }
    let mut b = Builder::new(p, seeds + 1, Some(up), TRACE);
    b.traversal = Some(Context {
        globals,
        item: seeds as u8,
        second: f.next,
    });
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
        || code.tuple != (seeds > 1)
        || code.outputs.len() != seeds.max(1)
    {
        return None;
    }
    Some(Bound {
        plan: Guarded {
            code,
            inputs: b.inputs.into_boxed_slice(),
        },
        values: b.borrowed,
    })
}

fn strict(f: &Function, id: u32) -> bool {
    f.strict == Some(id) && f.records == 0 && f.lists.is_empty()
}

impl Builder<'_> {
    // A destructuring stage can return the closure that consumes
    // the item. Both stages must lower under one instruction budget.
    pub(super) fn second_stage(&mut self, name: Name) -> Option<usize> {
        let Name::Environment(id, _) = name else {
            return None;
        };
        let context = self.traversal.as_mut()?;
        let f = self.p.functions.get(id as usize)?;
        if context.second.take()? != id || !strict(f, id) || f.arity != 1 || f.next.is_some() {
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
        f.numeric || (self.traversal.is_some() && strict(f, id))
    }

    pub(super) fn column(&mut self, source: Src, index: Src) -> Option<Name> {
        let item = self.traversal.as_ref()?.item;
        if self.read(index)?.index()? != item {
            return None;
        }
        let Name::Borrowed(i) = self.read(source)? else {
            return None;
        };
        let inputs::Kind::Column(slot) = self.inputs[i as usize].kind else {
            return None;
        };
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
