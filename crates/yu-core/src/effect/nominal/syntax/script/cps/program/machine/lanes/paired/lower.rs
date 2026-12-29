//! Evaluate only the facts available at a loop header. Besides the
//! empty cases, the two heads have exactly three possible relations.
//! A register stores an origin, never an example value or a guessed key.
use super::*;

pub(super) fn start(p: &Program, id: u32) -> Option<usize> {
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
    Some(fun.pc)
}

pub(super) fn plan(p: &Program, id: u32, out: usize) -> Option<Plan> {
    let pc = start(p, id)?;
    let (a, b) = inputs(out);
    let trace = |has, order| {
        Path {
            p,
            id,
            has,
            kind: KindOfPath::Compare(order),
            a,
            b,
            out,
        }
        .trace(pc)?
        .compare()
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

#[derive(Clone, Copy)]
enum KindOfPath {
    Compare(Ordering),
    Split { positive: bool },
}

struct Path<'a> {
    p: &'a Program,
    id: u32,
    has: [bool; 2],
    kind: KindOfPath,
    a: usize,
    b: usize,
    out: usize,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Term {
    Count,
    Zero,
    UnitStep,
    Previous,
    Pair(bool),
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

enum Exit {
    Again(Term, Term, Term),
    Done(Term),
}

impl Exit {
    fn compare(self) -> Option<Action> {
        use Term::*;
        match self {
            Self::Again(a, b, output) => {
                let mut advance = [false; 2];
                for (i, value) in [a, b].into_iter().enumerate() {
                    advance[i] = match value {
                        Input(j) if i == j => false,
                        Tail(j) if i == j => true,
                        _ => return None,
                    };
                }
                let emit = match output {
                    Out => None,
                    Added(i) => Some(i),
                    _ => return None,
                };
                // Cursors.consume also rules out a step at empty/empty.
                advance
                    .contains(&true)
                    .then_some(Action::Step { emit, advance })
            }
            Self::Done(Out) => Some(Action::Finish(None)),
            Self::Done(Appended(i)) => Some(Action::Finish(Some(i))),
            _ => None,
        }
    }
}

pub(super) fn split(p: &Program, id: u32, [a, b, out]: [usize; 3]) -> Option<bool> {
    use Term::*;
    let pc = start(p, id)?;
    let trace = |more, positive| {
        Path {
            p,
            id,
            has: [more, false],
            kind: KindOfPath::Split { positive },
            a,
            b,
            out,
        }
        .trace(pc)
    };
    // For a nonnegative counter this is the only possible transition.
    // The head is opaque. No comparison of elements is needed or allowed.
    let Exit::Again(Tail(0), Previous, Added(0)) = trace(true, true)? else {
        return None;
    };
    let Exit::Done(Pair(swap)) = trace(true, false)? else {
        return None;
    };
    for positive in [false, true] {
        let Exit::Done(Pair(order)) = trace(false, positive)? else {
            return None;
        };
        if order != swap {
            return None;
        }
    }
    Some(swap)
}

impl Path<'_> {
    fn trace(&self, mut pc: usize) -> Option<Exit> {
        use Term::*;
        let p = self.p;
        let mut slots = SmallVec::<[Term; 12]>::from_elem(Out, 3);
        slots[self.a] = Input(0);
        slots[self.b] = match self.kind {
            KindOfPath::Compare(_) => Input(1),
            KindOfPath::Split { .. } => Count,
        };
        for _ in 0..64 {
            let mut read = |src: Src| {
                match src {
                    Src::Small(0) => return Some(Zero),
                    Src::Small(1) => return Some(UnitStep),
                    _ => (),
                }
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
                    let value = match p.products.get(index as usize)? {
                        Product::List(items) => match items.as_slice() {
                            [] if !self.has[0] && matches!(self.kind, KindOfPath::Split { .. }) => {
                                Input(0)
                            }
                            &[(x, false)] => {
                                let Head(i) = read(x)? else { return None };
                                One(i)
                            }
                            _ => return None,
                        },
                        Product::Tuple(args) if matches!(self.kind, KindOfPath::Split { .. }) => {
                            let &[x, y] = args.slice(p) else { return None };
                            Pair(match (read(x)?, read(y)?) {
                                (Out, Input(0)) => false,
                                (Input(0), Out) => true,
                                _ => return None,
                            })
                        }
                        _ => return None,
                    };
                    (dst, value)
                }
                Instr::Binary(dst, op, x, y) => {
                    let value = match (read(x)?, op, read(y)?) {
                        (Out, Arithmetic::Add, One(i)) => Added(i),
                        (Out, Arithmetic::Add, Input(i)) => Appended(i),
                        (Count, op, rhs) => {
                            let KindOfPath::Split { positive } = self.kind else {
                                return None;
                            };
                            match (op, rhs) {
                                (Arithmetic::Sub, UnitStep) if positive => Previous,
                                (Arithmetic::Eq, Zero) | (Arithmetic::Less, UnitStep) => {
                                    Bit(!positive)
                                }
                                (Arithmetic::Greater, Zero) => Bit(positive),
                                _ => return None,
                            }
                        }
                        (Head(i), op, Head(j)) => {
                            let KindOfPath::Compare(order) = self.kind else {
                                return None;
                            };
                            let cmp = match i.cmp(&j) {
                                Ordering::Equal => Ordering::Equal,
                                Ordering::Less => order,
                                Ordering::Greater => order.reverse(),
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
                    return Some(Exit::Again(
                        read(args[self.a])?,
                        read(args[self.b])?,
                        read(args[self.out])?,
                    ));
                }
                Instr::Return(x) => return Some(Exit::Done(read(x)?)),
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
