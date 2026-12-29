use super::*;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Origin {
    Count,
    Previous,
    State(usize),
    Output,
    Single(usize),
    Extended(usize),
    Literal(i64),
    Dead,
}

// Read an unbranched chain after the zero guard. An intermediate may
// survive in a local, but only the initial or final state can be appended.
pub(super) fn body(p: &Program, constants: &[V], id: u32, output: usize) -> Option<Generate> {
    use self::Origin::*;
    let pc = lower::start(p, id)?;
    let [
        Instr::Binary(4, guard, Src::Local(i), Src::Small(k)),
        Instr::Unless(Src::Local(4), start),
        Instr::Return(Src::Local(j) | Src::Take(j)),
    ] = p.code.get(pc..pc + 3)?
    else {
        return None;
    };
    let count = i.checked_sub(1)? as usize;
    if count >= 3
        || count == output
        || *j as usize != output + 1
        || *start <= pc + 2
        || !matches!((guard, k), (Arithmetic::Eq, 0) | (Arithmetic::Less, 1))
    {
        return None;
    }
    let state = 3 - count - output;
    let mut slots = SmallVec::<[Origin; 10]>::from_slice(&[State(0), State(0), State(0), Dead]);
    slots[count] = Count;
    slots[output] = Output;
    let mut ops = SmallVec::<[Update; 4]>::new();
    for op in p.code.get(*start..)?.iter().take(20) {
        let mut read = |x: Src| match x {
            Src::Small(n) => Some(Literal(i64::from(n))),
            Src::Const(i) => match constants.get(i as usize)? {
                V::Small(n) => Some(Literal(*n)),
                _ => None,
            },
            Src::Take(i) | Src::Local(i) => {
                let cell = slots.get_mut(i.checked_sub(1)? as usize)?;
                let origin = *cell;
                if matches!(x, Src::Take(_)) {
                    *cell = Dead;
                }
                (origin != Dead).then_some(origin)
            }
            _ => None,
        };
        let (dst, value) = match *op {
            Instr::Copy(dst, x) => (dst, read(x)?),
            Instr::Binary(dst, b, x, y) => {
                let value = match (read(x)?, b, read(y)?) {
                    (Count, Arithmetic::Sub, Literal(1)) => Previous,
                    (Output, Arithmetic::Add, Single(j)) => Extended(j),
                    (State(j), op, Literal(c)) if j == ops.len() => {
                        ops.push(match op {
                            Arithmetic::Add => Update::Add(c),
                            Arithmetic::Sub => Update::Sub(c),
                            Arithmetic::Mul => Update::Mul(c),
                            _ => return None,
                        });
                        State(j + 1)
                    }
                    _ => return None,
                };
                (dst, value)
            }
            Instr::Primitive(dst, Builtin::Native(kind), args, _) => {
                let &[x, y] = args.slice(p) else {
                    return None;
                };
                let kind = real::IntegerDivision::primitive(kind)?;
                let (State(j), Literal(c)) = (read(x)?, read(y)?) else {
                    return None;
                };
                if j != ops.len() {
                    return None;
                }
                ops.push(Update::Divide(kind, c));
                (dst, State(j + 1))
            }
            Instr::Build(dst, index) => {
                let Product::List(items) = p.products.get(index as usize)? else {
                    return None;
                };
                let &[(x, false)] = items.as_slice() else {
                    return None;
                };
                let State(j) = read(x)? else {
                    return None;
                };
                (dst, Single(j))
            }
            Instr::Call {
                function: Src::Function(callee),
                args,
                tail: true,
                edge: Edge::Ordinary,
                ..
            } if callee == id => {
                let &[a, b, c] = args.slice(p) else {
                    return None;
                };
                let next = [read(a)?, read(b)?, read(c)?];
                let Extended(j) = next[output] else {
                    return None;
                };
                if next[count] != Previous
                    || next[state] != State(ops.len())
                    || j != 0 && j != ops.len()
                {
                    return None;
                }
                return Some(Generate {
                    count,
                    state,
                    ops,
                    before: j == 0,
                });
            }
            _ => return None,
        };
        let keep = dst.checked_sub(1)? as usize;
        if keep > slots.len() {
            return None;
        }
        slots.truncate(keep);
        slots.push(value);
    }
    None
}
