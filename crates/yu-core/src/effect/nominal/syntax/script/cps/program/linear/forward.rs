//! A function-independent description of an arm handing off its shot,
//! paired at run time with the actual callee's parameter summary.
use super::*;

#[derive(Debug)]
pub(in super::super) struct Forward {
    pub width: u32,
    pub end: usize,
    pub target: Src,
    pub args: Box<[Src]>,
    pub shot: usize,
    pub tail: bool,
    pub after: usize,
    pub curried: bool,
}

impl Forward {
    pub(super) fn select(
        code: &[Instr],
        operands: &[Src],
        pc: usize,
        width: u32,
        top: u32,
    ) -> Option<Self> {
        let local = |i: u32, x| matches!(x, Src::Local(j) | Src::Take(j) | Src::Shot(j) if i == j);
        let actuals = |a: Args| {
            let start = a.first as usize;
            operands.get(start..start + a.count as usize)
        };
        let shot = width + 1;
        let start = shot + 1;
        let call = |i| match *code.get(i)? {
            Instr::Call {
                dest,
                function,
                args,
                tail,
                edge: Edge::Ordinary,
            } => Some((dest, function, actuals(args)?, tail)),
            _ => None,
        };
        let pair;
        let (target, args, tail, after, curried) = match *code.get(pc)? {
            Instr::Call { .. } => {
                let (dest, f, args, tail) = call(pc)?;
                if dest != start || args.len() > LIMIT {
                    return None;
                }
                (f, args, tail, pc + 1, false)
            }
            // An unknown binary function is applied one argument at a
            // time. Only a saturated strict target may erase the partial.
            Instr::Argument(d, f, x, true) if d == start && top == start => {
                let (a, g, xs, false) = call(pc + 1)? else {
                    return None;
                };
                let Instr::Argument(e, h, y, true) = *code.get(pc + 2)? else {
                    return None;
                };
                let (b, j, ys, tail) = call(pc + 3)?;
                if a != d
                    || b != d
                    || e != d + 1
                    || xs != [Src::Local(d)]
                    || ys != [Src::Local(e)]
                    || !local(d, h)
                    || !local(d, j)
                    || !(f == g || matches!(f, Src::Local(i) if local(i, g)))
                {
                    return None;
                }
                pair = [x, y];
                (f, &pair[..], tail, pc + 4, true)
            }
            _ => return None,
        };
        let safe = |x| match x {
            Src::Local(i) | Src::Take(i) | Src::Shot(i) => i < top && i != shot,
            _ => true,
        };
        if !safe(target) {
            return None;
        }
        let index = args.iter().position(|&x| local(shot, x))?;
        if args
            .iter()
            .enumerate()
            .any(|(i, &x)| i != index && !safe(x))
        {
            return None;
        }
        if !tail && !released(code.get(after..)?, shot) {
            return None;
        }
        Some(Self {
            width,
            end: pc,
            target,
            args: args.into(),
            shot: index,
            tail,
            after,
            curried,
        })
    }
}

// Src::Shot as an actual is borrowed. A nontail handoff needs a
// separate proof that the rest of the arm cannot access it.
fn released(code: &[Instr], shot: u32) -> bool {
    let reads = |x| matches!(x, Src::Shot(i) | Src::Local(i) | Src::Take(i) if i == shot);
    for &op in code.iter().take(16) {
        match op {
            Instr::Return(x) | Instr::Leave(x) => return !reads(x),
            // Writing the arm result drops every slot above it.
            Instr::Copy(dst, x) if dst < shot => return !reads(x),
            Instr::Copy(_, x) | Instr::Not(_, x) if !reads(x) => (),
            Instr::Binary(_, _, x, y) if !reads(x) && !reads(y) => (),
            _ => return false,
        }
    }
    false
}

pub(super) const LIMIT: usize = 8;

#[derive(Debug)]
pub(in super::super) struct Helper {
    pub hops: Box<[(u32, usize)]>,
    pub order: Box<[usize]>,
    pub input: Src,
    pub thunk: Option<(Args, usize, usize)>,
    pub after: usize,
}

#[derive(Debug)]
pub(in super::super) enum Dispatch {
    Straight(Helper),
    Branch(Box<[std::sync::OnceLock<Option<routes::Routes>>]>),
}

impl Dispatch {
    // Keep the common permutation case independent of the graph. The
    // graph cache is local to this callee and indexed by the shot slot.
    pub(in super::super) fn get(p: &Program, id: u32) -> Option<&Self> {
        let f = p.functions.get(id as usize)?;
        f.helper
            .get_or_init(|| {
                if let Some(h) = Helper::analyze(p, id) {
                    return Some(Box::new(Self::Straight(h)));
                }
                if !(1..=LIMIT).contains(&f.arity) {
                    return None;
                }
                for op in p.code.get(f.pc..)?.iter().take(17) {
                    match op {
                        Instr::Unless(..) => {
                            return Some(Box::new(Self::Branch(
                                (0..f.arity).map(|_| Default::default()).collect(),
                            )));
                        }
                        Instr::Copy(..) | Instr::Not(..) | Instr::Binary(..) => (),
                        _ => break,
                    }
                }
                None
            })
            .as_deref()
    }
}

impl Helper {
    // Compute the unique callback position backwards through tail
    // permutations. Never recurse into a cache entry being initialized.
    fn analyze(p: &Program, mut id: u32) -> Option<Self> {
        let n = p.functions.get(id as usize)?.arity;
        if !(1..=LIMIT).contains(&n) {
            return None;
        }
        let mut order = (0..n).collect::<SmallVec<[usize; LIMIT]>>();
        let mut chain = SmallVec::<[(u32, [usize; LIMIT]); 4]>::new();
        for _ in 0..LIMIT {
            let f = p.functions.get(id as usize)?;
            if f.arity != n || f.delayed | f.erased != 0 || !matches!(f.entry, Entry::Code) {
                return None;
            }
            let mut pc = f.pc;
            if let Instr::Call {
                function: Src::Function(next),
                args,
                tail: true,
                edge: Edge::Ordinary,
                ..
            } = *p.code.get(pc)?
            {
                if args.count as usize != n {
                    return None;
                }
                let mut permutation = [0; LIMIT];
                let mut seen = 0usize;
                for (i, &x) in args.slice(p).iter().enumerate() {
                    let Src::Local(j) = x else { return None };
                    let j = (j as usize).checked_sub(1)?;
                    if j >= n || seen & (1 << j) != 0 {
                        return None;
                    }
                    seen |= 1 << j;
                    permutation[i] = j;
                }
                let old = order.clone();
                for (i, o) in order.iter_mut().enumerate() {
                    *o = old[permutation[i]];
                }
                chain.push((id, permutation));
                id = next;
                continue;
            }
            let start = n as u32 + 1;
            let thunk = if let Instr::Jump(skip) = *p.code.get(pc)? {
                let Instr::Closure(slot, job, captures) = *p.code.get(skip)? else {
                    return None;
                };
                let g = p.functions.get(job as usize)?;
                if slot != start
                    || g.pc != pc + 1
                    || g.arity != 0
                    || g.charged
                    || !matches!(g.depth, Depth::Closed)
                    || captures.count as usize > LIMIT
                    || !(2..=18).contains(&skip.checked_sub(pc)?)
                {
                    return None;
                }
                pc = skip + 1;
                Some((captures, g.pc, skip - 1))
            } else {
                None
            };
            let Instr::Argument(d, Src::Local(k), x, ready) = *p.code.get(pc)? else {
                return None;
            };
            if d != start || k == 0 || k > n as u32 || ready == thunk.is_some() {
                return None;
            }
            let alias = |x| matches!(x,Src::Local(i)|Src::Take(i)|Src::Shot(i) if i==k);
            let input = if let Some((args, _, last)) = thunk {
                if x != Src::Local(start) || args.slice(p).iter().any(|&x| alias(x)) {
                    return None;
                }
                let Instr::Return(v) = *p.code.get(last)? else {
                    return None;
                };
                v
            } else {
                if alias(x) {
                    return None;
                }
                x
            };
            let Instr::Call {
                dest,
                function,
                args,
                tail,
                edge: Edge::Ordinary,
            } = *p.code.get(pc + 1)?
            else {
                return None;
            };
            // Only a proven last read may leave pending code in the helper.
            if dest != start
                || !alias(function)
                || args.slice(p) != [Src::Local(start)]
                || (!tail && function != Src::Take(k))
            {
                return None;
            }
            let mut index = k as usize - 1;
            let mut hops = vec![(id, index)];
            for (caller, perm) in chain.into_iter().rev() {
                index = perm[index];
                hops.push((caller, index));
            }
            hops.reverse();
            return Some(Self {
                hops: hops.into(),
                order: order.into_boxed_slice(),
                input,
                thunk,
                after: pc + 2,
            });
        }
        None
    }
}
