//! Keep definitions in SSA order, but dispatch only executable operations.
//! Slot numbers stay fixed when we compact the stream. Only branch targets
//! need remapping. A phi reads the slot on the taken edge exclusively.
use super::*;

mod block;
mod fuse;

/// Only constants and slot mappings survive across invocations. Neither
/// an environment nor a partially executed branch can seed the next call.
pub(super) struct Prepared {
    initial: Box<[i64]>,
    inputs: Vec<(Id, usize)>,
    carried: Vec<(Id, usize)>,
    index: Id,
    code: Vec<(u16, Code)>,
}

#[derive(Clone, Copy)]
enum Code {
    Add(u16, u16),
    Sub(u16, u16),
    Mul(u16, u16),
    Eq(u16, u16),
    Less(u16, u16),
    Greater(u16, u16),
    AndLess(u16, u16, u16),
    OrLess(u16, u16, u16),
    AndEq(u16, u16, u16),
    OrEq(u16, u16, u16),
    LessIf(u16, u16, u16),
    LessUnless(u16, u16, u16),
    EqIf(u16, u16, u16),
    EqUnless(u16, u16, u16),
    EqBreak(u16, u16, u16),
    ToFloat(u16),
    Real(Arithmetic, u16, u16),
    Divide(real::IntegerDivision, u16, u16),
    Read(u16, u16),
    Peek(u16, u16),
    Size(u16),
    Write(u16, u16, u16),
    Push(u16, u16),
    BreakIf(u16, u16),
    Not(u16),
    Require(u16),
    If(u16, u16),
    Unless(u16, u16),
    Start,
    Copy(u16),
    Back(u16, u16, u16),
    Jump(u16),
    Phi(u16, u16, u16),
    Stop(u16, u16, u16),
}

// Bind directly into the block's register file. Declining before any
// mutation (None) still permits ordinary interpretation. A failed run
// (Some(None)) must discard the private state instead of replaying it here.
#[inline(never)]
pub(super) fn try_append(
    body: &Template,
    start: i64,
    len: usize,
    args: &mut Bindings,
) -> Option<Option<Outcome>> {
    let [buffer] = args.memory.as_mut_slice() else {
        return None;
    };
    if !args.columns.is_empty() {
        return None;
    }
    let plan = &body.plan;
    let p = body.prepared.get_or_init(|| prepare(plan)).as_ref()?;
    let mut bank = [0; 256];
    let values = bank.get_mut(..p.initial.len())?;
    values.copy_from_slice(&p.initial);
    for &(i, j) in &p.inputs {
        values[i] = *args.inputs.get(j)?;
    }
    let block = block::append::Append::bind(plan, p, values, start, buffer.len())?;
    Some(block.run(start, len, &mut bank, &mut args.state, buffer))
}

// Keep the dispatch loop separate from the caller even when the
// native backend is disabled and there is only one call site.
#[inline(never)]
pub(super) fn run(
    body: &Template,
    start: i64,
    len: usize,
    args: &mut Bindings,
    mapped: &mut [i64],
) -> Option<Outcome> {
    use Code::*;
    let Bindings {
        memory,
        inputs,
        state,
        columns,
    } = args;
    let plan = &body.plan;
    let width = plan.mapped.len();
    if mapped.len() != len.checked_mul(width)? {
        return None;
    }
    let prepared = body.prepared.get_or_init(|| prepare(plan)).as_ref()?;
    let mut views = SmallVec::<[columns::View<'_>; 2]>::new();
    for column in columns {
        views.push(column.view()?);
    }
    let mut storage = SmallVec::<[i64; 32]>::from_slice(&prepared.initial);
    let values = storage.as_mut_slice();
    for &(i, j) in &prepared.inputs {
        values[i] = *inputs.get(j)?;
    }
    let pairs = pair_prefix(plan, prepared, &views, start, len);
    if let Some((rows, slots)) = pairs
        && let Some(block) = block::Block::bind(plan, prepared, slots)
    {
        return match rows {
            value::PairRows::Dense(xs) => block.run(xs, values, state, mapped),
            value::PairRows::Series(w) => {
                if let [seed] = state.as_mut_slice()
                    && let Some(total) = block.reduce_series(rows, values, *seed)
                {
                    *seed = total;
                    return Some(Outcome::Done);
                }
                block.consume(w.iter(), values, state, mapped)
            }
        };
    }
    let mut visits = 0;
    for iter in 0..len {
        values[prepared.index] = start + iter as i64;
        for &(i, j) in &prepared.carried {
            values[i] = state[j];
        }
        let mut pc = 0;
        if let Some((rows, [lo, hi, a, b])) = pairs {
            let index = (start + iter as i64) * 2;
            values[lo] = index;
            values[hi] = index + 1;
            [values[a], values[b]] = rows.get(iter)?;
            pc = 4;
        }
        while let Some(&(id, ref op)) = prepared.code.get(pc) {
            pc += 1;
            let get = |x: u16| values[x as usize];
            values[id as usize] = match *op {
                Add(x, y) => get(x).checked_add(get(y))?,
                Sub(x, y) => get(x).checked_sub(get(y))?,
                Mul(x, y) => get(x).checked_mul(get(y))?,
                Less(x, y) => i64::from(get(x) < get(y)),
                Greater(x, y) => i64::from(get(x) > get(y)),
                Eq(x, y) => i64::from(get(x) == get(y)),
                AndLess(test, x, y) => i64::from(get(test) != 0 && get(x) < get(y)),
                OrLess(test, x, y) => i64::from(get(test) != 0 || get(x) < get(y)),
                AndEq(test, x, y) => i64::from(get(test) != 0 && get(x) == get(y)),
                OrEq(test, x, y) => i64::from(get(test) != 0 || get(x) == get(y)),
                LessIf(x, y, target) | LessUnless(x, y, target) => {
                    let bit = get(x) < get(y);
                    if bit == matches!(op, LessUnless(..)) {
                        pc = target as usize;
                    }
                    i64::from(bit)
                }
                EqIf(x, y, target) | EqUnless(x, y, target) => {
                    let bit = get(x) == get(y);
                    if bit == matches!(op, EqUnless(..)) {
                        pc = target as usize;
                    }
                    i64::from(bit)
                }
                EqBreak(x, y, installs) => {
                    if get(x) == get(y) {
                        return Some(Outcome::Break {
                            iter,
                            installs: installs as usize,
                        });
                    }
                    0
                }
                ToFloat(x) => V::Small(get(x)).exact_real()?.to_bits() as i64,
                Real(op, x, y) => {
                    let a = Kind::Real.unpack(get(x));
                    let b = Kind::Real.unpack(get(y));
                    Kind::pack(a.binary(op, b)?)?.1
                }
                Divide(op, x, y) => op.checked(get(x), get(y))?,
                Read(c, x) => views.get(c as usize)?.get(get(x))?,
                Peek(c, x) => memory[c as usize].read(usize::try_from(get(x)).ok()?)?,
                Size(c) => memory[c as usize].len() as i64,
                Write(c, i, x) => {
                    memory[c as usize].write(usize::try_from(get(i)).ok()?, get(x))?;
                    continue;
                }
                Push(c, x) => {
                    memory[c as usize].push(get(x))?;
                    continue;
                }
                BreakIf(x, installs) => {
                    if get(x) != 0 {
                        return Some(Outcome::Break {
                            iter,
                            installs: installs as usize,
                        });
                    }
                    continue;
                }
                Not(x) => get(x) ^ 1,
                Require(x) => {
                    if get(x) == 0 {
                        return None;
                    }
                    continue;
                }
                Start => {
                    visits = INNER_VISITS;
                    continue;
                }
                Copy(src) => get(src),
                Back(first, width, target) => {
                    // The next arguments occupy a disjoint, contiguous
                    // window. Swaps must use the previous parameter values.
                    if visits <= 1 {
                        return None;
                    }
                    visits -= 1;
                    let end = id as usize;
                    values.copy_within(end - width as usize..end, first as usize);
                    pc = target as usize;
                    continue;
                }
                Unless(test, alternate) => {
                    if get(test) != 0 {
                        pc = alternate as usize;
                    }
                    continue;
                }
                If(test, alternate) => {
                    if get(test) == 0 {
                        pc = alternate as usize;
                    }
                    continue;
                }
                Jump(end) => {
                    pc = end as usize;
                    continue;
                }
                Phi(test, yes, no) => get(if get(test) != 0 { yes } else { no }),
                Stop(value, count, installs) => {
                    return Some(Outcome::Stopped {
                        iter,
                        count: get(count),
                        value: get(value),
                        installs: installs as usize,
                    });
                }
            };
        }
        for (j, &id) in plan.mapped.iter().enumerate() {
            mapped[iter * width + j] = values[id];
        }
        for (dst, &id) in state.iter_mut().zip(&plan.outputs) {
            *dst = values[id];
        }
    }
    Some(Outcome::Done)
}

// A direct row read at entry is unconditional. Prove that both
// addresses fit once for the visible window, then load the two words
// together. Keep both index definitions live for later uses. Computed
// indices and conditional reads retain the individual checks.
fn pair_prefix<'a>(
    plan: &Plan,
    prepared: &Prepared,
    views: &[columns::View<'a>],
    start: i64,
    len: usize,
) -> Option<(value::PairRows<'a>, [usize; 4])> {
    use Code::*;
    let &[
        (lo, Mul(i, two)),
        (hi, Add(x, one)),
        (a, Read(c, y)),
        (b, Read(d, z)),
        ..,
    ] = prepared.code.as_slice()
    else {
        return None;
    };
    if i as usize != prepared.index
        || lo != x
        || lo != y
        || hi != z
        || c != d
        || plan.nodes[two as usize].op != Op::Constant(2)
        || plan.nodes[one as usize].op != Op::Constant(1)
    {
        return None;
    }
    let rows = match views[c as usize] {
        columns::View::Words(words) => value::PairRows::Dense(words.as_chunks::<2>().0),
        columns::View::Pairs(rows) => rows,
        _ => return None,
    };
    let start = usize::try_from(start).ok()?;
    let rows = rows.slice(start..start.checked_add(len)?)?;
    Some((rows, [lo, hi, a, b].map(usize::from)))
}

fn prepare(plan: &Plan) -> Option<Prepared> {
    use Code::*;
    let n = plan.nodes.len();
    let mut initial = vec![0; n];
    let mut inputs = Vec::new();
    let mut carried = Vec::new();
    let mut index = None;
    let mut control = false;
    let mut code = Vec::with_capacity(n);
    // Plans have at most 384 definitions. Check offsets and counts too.
    let short = |x: usize| u16::try_from(x).ok();
    for (i, node) in plan.nodes.iter().enumerate() {
        let op = match node.op {
            Op::Constant(v) => {
                initial[i] = v;
                continue;
            }
            Op::Input(j) => {
                inputs.push((i, j));
                continue;
            }
            Op::State(j) => {
                carried.push((i, j));
                continue;
            }
            Op::Index => {
                if index.replace(i).is_some() {
                    return None;
                }
                continue;
            }
            Op::End => continue,
            Op::Header(_) => Start,
            Op::Parameter(x) | Op::Argument(x) => Copy(short(x)?),
            Op::Repeat(x, true, back) => If(short(x)?, short(back + 1)?),
            Op::Repeat(x, false, back) => Unless(short(x)?, short(back + 1)?),
            Op::Back(header) => {
                control = true;
                let Op::Header(width) = plan.nodes.get(header)?.op else {
                    return None;
                };
                Back(
                    short(header + 1)?,
                    short(width)?,
                    short(header + 1 + width)?,
                )
            }
            Op::Read(c, x) => Read(short(c)?, short(x)?),
            Op::Peek(c, x) => Peek(short(c)?, short(x)?),
            Op::Size(c) => Size(short(c)?),
            Op::Write(c, i, x) => Write(short(c)?, short(i)?, short(x)?),
            Op::Push(c, x) => Push(short(c)?, short(x)?),
            Op::BreakIf(x, installs) => {
                control = true;
                BreakIf(short(x)?, short(installs)?)
            }
            Op::ToFloat(x) => ToFloat(short(x)?),
            Op::Not(x) => Not(short(x)?),
            Op::Require(x) => Require(short(x)?),
            Op::If(test, alt) => {
                control = true;
                If(short(test)?, short(alt + 1)?)
            }
            Op::Else(end) => Jump(short(end + 1)?),
            Op::Phi(test, yes, no) => Phi(short(test)?, short(yes)?, short(no)?),
            Op::Stop {
                value,
                count,
                installs,
            } => Stop(short(value)?, short(count)?, short(installs)?),
            Op::Divide(op, a, b) => Divide(op, short(a)?, short(b)?),
            Op::Binary(op, a, b) => {
                let (x, y) = (short(a)?, short(b)?);
                if plan.nodes[a].kind == Kind::Real {
                    Real(op, x, y)
                } else {
                    match op {
                        Arithmetic::Add => Add(x, y),
                        Arithmetic::Sub => Sub(x, y),
                        Arithmetic::Mul => Mul(x, y),
                        Arithmetic::Less => Less(x, y),
                        Arithmetic::Greater => Greater(x, y),
                        Arithmetic::Eq => Eq(x, y),
                        Arithmetic::Div => return None,
                    }
                }
            }
        };
        let op = if matches!(op, Phi(..))
            && let Some(fused) = fuse::guarded(plan, &code, i, op)
        {
            code.truncate(code.len() - 3);
            fused
        } else {
            op
        };
        code.push((short(i)?, op));
    }
    // Every Else belongs to an If and every Repeat has a Back.
    if control {
        fuse::resolve(plan, &mut code)?;
    }
    Some(Prepared {
        initial: initial.into_boxed_slice(),
        inputs,
        carried,
        index: index?,
        code,
    })
}
