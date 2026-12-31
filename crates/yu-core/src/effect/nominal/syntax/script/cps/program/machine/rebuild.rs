//! A call which follows one child, then plugs the result into a
//! constructor in the return position. Read only the selected path.
//! No parent changes during the descent. Unsupported branches return to
//! the unmodified instruction stream with the original arguments.
use super::*;
use value::Components;
mod fold;
mod plan;
#[cfg(test)]
mod tests;

#[derive(Debug)]
pub(in super::super) struct Plan {
    tree: u32,
    arms: Box<[(u32, Arm)]>,
}

#[derive(Debug)]
enum Arm {
    Base(usize),
    Node { width: u32, choices: Box<[Choice]> },
    Miss,
}

#[derive(Debug, Clone, Copy)]
enum Choice {
    Compare {
        lhs: u8,
        rhs: u8,
        test: std::cmp::Ordering,
        yes: u8,
        no: u8,
    },
    Finish(Step),
    Miss,
}

#[derive(Debug, Clone, Copy)]
enum Step {
    Child { ctor: u32, index: u8, edge: Edge },
    Keep,
}

struct Parent {
    tag: u32,
    child: u8,
}

pub(super) struct Change {
    pub(super) input: usize,
    parents: SmallVec<[Parent; 32]>,
    replacement: V,
}
impl Change {
    // The checked path contains no caller references. The root is the
    // exact argument that was inspected. Copying a shared prefix makes
    // its original children shared too, all the way to the edited slot.
    pub(super) fn apply(self, p: &Program, mut root: V) -> V {
        let mut place = &mut root;
        for parent in self.parents {
            let V::Variant(entry, false) = place else {
                unreachable!()
            };
            let (tag, child) = Rc::make_mut(entry);
            if !Arc::ptr_eq(tag, &p.tags[parent.tag as usize]) {
                *tag = p.tags[parent.tag as usize].clone();
            }
            let Some(V::Tuple(fields, false)) = child else {
                unreachable!()
            };
            place = &mut Rc::make_mut(fields)[parent.child as usize];
        }
        *place = self.replacement;
        root
    }
}

fn local(src: Src) -> Option<u32> {
    match src {
        Src::Local(i) | Src::Take(i) => Some(i),
        _ => None,
    }
}

fn constructor(p: &Program, pc: usize) -> Option<(u32, &[Src])> {
    let [
        Instr::Call {
            dest,
            function: Src::Function(id),
            args,
            tail: true,
            edge: Edge::Ordinary,
        },
        Instr::Return(ret),
        ..,
    ] = *p.code.get(pc..)?
    else {
        return None;
    };
    if local(ret)? != dest {
        return None;
    }
    let ctor = &p.functions[id as usize];
    let Entry::Variant(_) = ctor.entry else {
        return None;
    };
    (args.count as usize == ctor.arity).then(|| (id, args.slice(p)))
}

// The current recursive root can change the charge for an otherwise
// transparent constructor. Never retain that decision across invocations.
fn free_tag(p: &Program, id: u32, root: u32) -> Option<u32> {
    let ctor = &p.functions[id as usize];
    let Entry::Variant(tag) = ctor.entry else {
        return None;
    };
    let mode = CallMode {
        edge: Edge::Ordinary,
        tail: true,
    };
    (ctor.enter(p, id, Some(root), mode).0 == 0).then_some(tag)
}

// A base arm has no bindings. Its constructor can contain either
// parameter and nullary tags built by this arm, in operand order.
fn base(
    p: &Program,
    mut pc: usize,
    root: u32,
    params: [&V; 2],
    tags: &mut SmallVec<[(u32, V); 4]>,
) -> Option<V> {
    let mut count = 0;
    while let Some(&Instr::Tag(dst, k, None)) = p.code.get(pc) {
        if count == 4 || dst as usize != 3 + count {
            return None;
        }
        // A repeated base case can share its immutable nullary values.
        // Never read a stale slot from a different branch.
        if tags.get(count).is_none_or(|(tag, _)| *tag != k) {
            tags.truncate(count);
            tags.push((k, V::tagged(p.tags[k as usize].clone(), None)));
        }
        count += 1;
        pc += 1;
    }
    let read = |s| match local(s)? {
        1 => Some(params[0].clone()),
        2 => Some(params[1].clone()),
        i => tags[..count]
            .get(i.checked_sub(3)? as usize)
            .map(|(_, v)| v.clone()),
    };
    if let Some(&Instr::Return(src)) = p.code.get(pc) {
        return read(src);
    }
    let (ctor, args) = constructor(p, pc)?;
    let tag = free_tag(p, ctor, root)?;
    let mut values = Components::with_capacity(args.len());
    for &src in args {
        values.push(read(src)?);
    }
    Some(V::tagged(
        p.tags[tag as usize].clone(),
        Some(V::components(values)),
    ))
}

// None rejects the path. A successful choice either keeps this
// subtree or selects a single child and a constructor for its parent.
fn choose(choices: &[Choice], fields: &[V], key: &V) -> Option<Step> {
    let read = |i: u8| if i == 0 { key } else { &fields[i as usize - 1] };
    let mut pc = 0;
    loop {
        match choices[pc] {
            Choice::Compare {
                lhs,
                rhs,
                test,
                yes,
                no,
            } => {
                let cmp = match (read(lhs), read(rhs)) {
                    (V::Small(a), V::Small(b)) => a.cmp(b),
                    (x, y) => x.text().ok()?.cmp(y.text().ok()?),
                };
                pc = if cmp == test { yes } else { no } as usize;
            }
            Choice::Finish(step) => return Some(step),
            Choice::Miss => return None,
        }
    }
}

impl<const TRACE: bool> Machine<'_, TRACE> {
    pub(super) fn rebuild(&self, id: u32, mode: CallMode, args: &[V]) -> Option<Change> {
        if args.iter().any(V::mobile) {
            return None;
        }
        let p = self.p;
        let f = &p.functions[id as usize];
        let plan = f.rebuild.get_or_init(|| Plan::read(p, id)).as_deref()?;
        let tree = plan.tree;
        let key = &args[(2 - tree) as usize];
        let mut t = &args[tree as usize - 1];
        let mut budget = self.depth.checked_sub(self.used)?;
        let mut caller = self.calls.last().map(|r| r.root);
        let mut mode = mode;
        let mut path = SmallVec::new();
        let result = loop {
            let V::Variant(label, false) = t else {
                return None;
            };
            let (cost, root) = f.enter(p, id, caller, mode);
            budget = budget.checked_sub(cost)?;
            let (_, arm) = plan
                .arms
                .iter()
                .find(|(i, _)| p.cases[*i as usize].name == label.0.name)?;
            let (fields, choices) = match arm {
                Arm::Base(pc) => {
                    let params = if tree == 1 { [t, key] } else { [key, t] };
                    break base(p, *pc, root, params, &mut SmallVec::new())?;
                }
                Arm::Node { width, choices } => {
                    let V::Tuple(fields, false) = label.1.as_ref()? else {
                        return None;
                    };
                    if fields.len() != *width as usize {
                        return None;
                    }
                    (fields, choices)
                }
                Arm::Miss => return None,
            };
            let Step::Child { ctor, index, edge } = choose(choices, fields, key)? else {
                break t.clone();
            };
            if path.len() >= 256 {
                return None;
            }
            let tag = free_tag(p, ctor, root)?;
            path.push(Parent { tag, child: index });
            t = &fields[index as usize];
            caller = Some(root);
            mode = CallMode { tail: false, edge };
        };
        Some(Change {
            input: tree as usize,
            parents: path,
            replacement: result,
        })
    }
}
