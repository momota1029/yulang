//! Track register origins between a length guard and a two-cursor join.
//! Each non-tail call must be either a verified split or recursion on
//! one of its projections with the corresponding length.
use super::super::*;
use super::Tree;
use crate::recursive::branch::primitive::Op;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Origin {
    Count,
    Input,
    Length(usize),
    Halves(bool),
    Slice(usize),
    Solved(usize),
    Empty,
    Dead,
}

pub(super) fn read(p: &Program, id: u32, count_first: bool) -> Option<Tree> {
    use self::Origin::*;
    let f = p.functions.get(id as usize)?;
    if f.arity != 2
        || f.lexical != 0
        || f.delayed != 0
        || f.erased != 0
        || !f.charged
        || !matches!(f.entry, Entry::Code)
    {
        return None;
    }
    let (count, list) = if count_first { (1, 2) } else { (2, 1) };
    let [
        Instr::Binary(3, Arithmetic::Less, Src::Local(i), Src::Small(limit)),
        Instr::Unless(Src::Local(3), body),
        Instr::Return(Src::Local(j) | Src::Take(j)),
    ] = p.code.get(f.pc..f.pc + 3)?
    else {
        return None;
    };
    if *i != count || *j != list || *body <= f.pc + 2 {
        return None;
    }
    let stop = usize::try_from(*limit).ok()?;
    let mut values = SmallVec::<[Origin; 12]>::from_slice(&[Count, Input, Dead]);
    if !count_first {
        values.swap(0, 1);
    }
    let mut divisor = None;
    let mut cut_cost = None;
    let mut child = [None; 2];
    let mut first = None;
    for op in p.code.get(*body..)?.iter().take(24) {
        let mut read = |x: Src| {
            let (Src::Local(i) | Src::Take(i)) = x else {
                return None;
            };
            let cell = values.get_mut(i.checked_sub(1)? as usize)?;
            let origin = *cell;
            if matches!(x, Src::Take(_)) {
                *cell = Dead;
            }
            (origin != Dead).then_some(origin)
        };
        let (dst, value) = match *op {
            Instr::Copy(dst, src) => (dst, read(src)?),
            Instr::Primitive(dst, Builtin::Native(Op::IntDiv), args, _) if divisor.is_none() => {
                let &[src, Src::Small(d)] = args.slice(p) else {
                    return None;
                };
                let d = usize::try_from(d).ok()?;
                // Divide.progress. Every non-leaf has two shorter slices.
                if read(src)? != Count || !(2..=stop).contains(&d) {
                    return None;
                }
                divisor = Some(d);
                (dst, Length(0))
            }
            Instr::Binary(dst, Arithmetic::Sub, x, y)
                if read(x)? == Count && read(y)? == Length(0) =>
            {
                (dst, Length(1))
            }
            Instr::Build(dst, index) if matches!(p.products.get(index as usize)?,Product::List(xs) if xs.is_empty()) => {
                (dst, Empty)
            }
            Instr::Unpack(dst, src, 2) => {
                let Halves(swap) = read(src)? else {
                    return None;
                };
                write(&mut values, dst, Slice(usize::from(swap)))?;
                values.push(Slice(usize::from(!swap)));
                continue;
            }
            Instr::Call {
                dest,
                function: Src::Function(callee),
                args,
                tail,
                edge,
            } if matches!(edge, Edge::Ordinary | Edge::Invoke) => {
                let fun = p.functions.get(callee as usize)?;
                let (cost, root) = fun.enter(p, callee, Some(id), CallMode { tail, edge });
                if root != callee {
                    return None;
                }
                let args = args.slice(p);
                if callee == id && !tail {
                    let &[a, b] = args else {
                        return None;
                    };
                    let pair = [read(a)?, read(b)?];
                    let Length(side) = pair[count as usize - 1] else {
                        return None;
                    };
                    if pair[list as usize - 1] != Slice(side) || child[side].is_some() {
                        return None;
                    }
                    child[side] = Some(cost);
                    first.get_or_insert(side);
                    (dest, Solved(side))
                } else {
                    let &[a, b, c] = args else {
                        return None;
                    };
                    let positions = [read(a)?, read(b)?, read(c)?];
                    let at = |key| positions.iter().position(|&x| x == key);
                    let out = at(Empty)?;
                    if tail {
                        let (a, b) = inputs(out);
                        let Solved(side) = positions[a] else {
                            return None;
                        };
                        if positions[b] != Solved(1 - side) {
                            return None;
                        }
                        return Some(Tree {
                            stop,
                            divisor: divisor?,
                            cut_cost: cut_cost?,
                            child_cost: [child[0]?, child[1]?],
                            finish_cost: cost,
                            right_first: first? == 1,
                            right_input: side == 1,
                            join: lower::plan(p, callee, out)?,
                        });
                    }
                    if cut_cost.is_some() {
                        return None;
                    }
                    let swap = lower::split(p, callee, [at(Input)?, at(Length(0))?, out])?;
                    cut_cost = Some(cost);
                    (dest, Halves(swap))
                }
            }
            _ => return None,
        };
        write(&mut values, dst, value)?;
    }
    None
}

fn write(values: &mut SmallVec<[Origin; 12]>, dst: u32, value: Origin) -> Option<()> {
    let keep = dst.checked_sub(1)? as usize;
    if keep > values.len() {
        return None;
    }
    values.truncate(keep);
    values.push(value);
    Some(())
}
