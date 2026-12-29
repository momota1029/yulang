//! Evaluate only the facts available at a loop header. Besides the
//! empty cases, the two heads have exactly three possible relations.
//! A register stores an origin, never an example value or a guessed key.
use super::*;

pub(super) fn plan(p: &Program, id: u32, out: usize) -> Option<Plan> {
    let fun = p.functions.get(id as usize)?;
    let tail = CallMode {
        tail: true,
        edge: Edge::Ordinary,
    };
    if fun.arity != 3
        || fun.lexical != 0
        || fun.delayed != 0
        || fun.erased != 0
        || !fun.charged
        || !matches!(fun.entry, Entry::Code)
        || fun.enter(p, id, Some(id), tail) != (0, id)
    {
        return None;
    }
    let (a, b) = inputs(out);
    let trace = |has, order| {
        Path {
            p,
            id,
            has,
            order,
            a,
            b,
            out,
        }
        .trace(fun.pc)
    };
    let pair = |order| trace([true, true], order);
    let plan = Plan {
        pair: [
            pair(Ordering::Less)?,
            pair(Ordering::Equal)?,
            pair(Ordering::Greater)?,
        ],
        single: [
            trace([true, false], Ordering::Equal)?,
            trace([false, true], Ordering::Equal)?,
        ],
        done: trace([false, false], Ordering::Equal)?,
    };
    plan.pair
        .iter()
        .chain(&plan.single)
        .any(|x| matches!(x, Action::Step { .. }))
        .then_some(plan)
}

struct Path<'a> {
    p: &'a Program,
    id: u32,
    has: [bool; 2],
    order: Ordering,
    a: usize,
    b: usize,
    out: usize,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Term {
    Input(usize),
    Head(usize),
    Tail(usize),
    Bit(bool),
    One(usize),
    Out,
    Added(usize),
    Appended(usize),
    Dead,
}

impl Path<'_> {
    fn trace(&self, mut pc: usize) -> Option<Action> {
        use Term::*;
        let p = self.p;
        let mut slots = SmallVec::<[Term; 12]>::from_elem(Out, 3);
        slots[self.a] = Input(0);
        slots[self.b] = Input(1);
        for _ in 0..64 {
            let mut read = |src: Src| {
                let (Src::Local(i) | Src::Take(i)) = src else {
                    return None;
                };
                let slot = slots.get_mut(i.checked_sub(1)? as usize)?;
                let v = *slot;
                if matches!(src, Src::Take(_)) {
                    *slot = Dead;
                }
                (v != Dead).then_some(v)
            };
            let (dst, value) = match *p.code.get(pc)? {
                Instr::ListCase(dst, src, test, miss) if miss > pc => {
                    let Input(i) = read(src)? else {
                        return None;
                    };
                    let keep = dst.checked_sub(1)? as usize;
                    if keep > slots.len() {
                        return None;
                    }
                    slots.truncate(keep);
                    let hit = match test {
                        ListTest::Exact(0) => !self.has[i],
                        ListTest::AtLeast(1) | ListTest::HeadTail => self.has[i],
                        _ => return None,
                    };
                    if hit && matches!(test, ListTest::HeadTail) {
                        slots.extend([Head(i), Tail(i)]);
                    }
                    pc = if hit { pc + 1 } else { miss };
                    continue;
                }
                Instr::Build(dst, index) => {
                    let Product::List(items) = p.products.get(index as usize)? else {
                        return None;
                    };
                    let &[(x, false)] = items.as_slice() else {
                        return None;
                    };
                    let Head(i) = read(x)? else {
                        return None;
                    };
                    (dst, One(i))
                }
                Instr::Binary(dst, op, x, y) => {
                    let value = match (read(x)?, op, read(y)?) {
                        (Out, Arithmetic::Add, One(i)) => Added(i),
                        (Out, Arithmetic::Add, Input(i)) => Appended(i),
                        (Head(i), op, Head(j)) => {
                            let cmp = match i.cmp(&j) {
                                Ordering::Equal => Ordering::Equal,
                                Ordering::Less => self.order,
                                Ordering::Greater => self.order.reverse(),
                            };
                            Bit(match op {
                                Arithmetic::Less => cmp.is_lt(),
                                Arithmetic::Greater => cmp.is_gt(),
                                Arithmetic::Eq => cmp.is_eq(),
                                _ => return None,
                            })
                        }
                        _ => return None,
                    };
                    (dst, value)
                }
                Instr::Not(dst, x) => {
                    let Bit(b) = read(x)? else {
                        return None;
                    };
                    (dst, Bit(!b))
                }
                Instr::Copy(dst, x) => (dst, read(x)?),
                Instr::Jump(to) if to > pc => {
                    pc = to;
                    continue;
                }
                Instr::Unless(x, to) if to > pc => {
                    let Bit(b) = read(x)? else {
                        return None;
                    };
                    pc = if b { pc + 1 } else { to };
                    continue;
                }
                Instr::Call {
                    function: Src::Function(id),
                    tail: true,
                    edge: Edge::Ordinary,
                    args,
                    ..
                } if id == self.id => {
                    let args = args.slice(p);
                    if args.len() != 3 {
                        return None;
                    }
                    let mut advance = [false; 2];
                    for (i, pos) in [self.a, self.b].into_iter().enumerate() {
                        advance[i] = match read(args[pos])? {
                            Input(j) if i == j => false,
                            Tail(j) if i == j => true,
                            _ => return None,
                        };
                    }
                    let emit = match read(args[self.out])? {
                        Out => None,
                        Added(i) => Some(i),
                        _ => return None,
                    };
                    // Cursors.consume. The same test also rules out a
                    // step in the empty/empty state.
                    return advance
                        .contains(&true)
                        .then_some(Action::Step { emit, advance });
                }
                Instr::Return(x) => {
                    return Some(Action::Finish(match read(x)? {
                        Out => None,
                        Appended(i) => Some(i),
                        _ => return None,
                    }));
                }
                _ => return None,
            };
            let keep = dst.checked_sub(1)? as usize;
            if keep > slots.len() {
                return None;
            }
            slots.truncate(keep);
            slots.push(value);
            pc += 1;
        }
        None
    }
}
