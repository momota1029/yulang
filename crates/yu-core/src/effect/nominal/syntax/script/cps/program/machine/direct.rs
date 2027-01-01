//! The same instructions and return stack, with a copyable register
//! window. On encountering an unsupported operand or instruction the
//! current PC still denotes the *unexecuted* instruction. No replay.
use super::*;

mod branch;
pub(super) mod integer;

#[derive(Clone, Copy)]
pub(super) enum Word {
    Int(i64),
    Width(Union, Option<Base>),
    Minimum(Base),
    Float(u64),
    Bit(bool),
    Unit,
    Function(u32),
    // A non-escaping environment in numeric::Stack only.
    Closure(u32, Args),
    Partial(Args),
    Borrowed(u32),
}

impl Word {
    #[inline(always)]
    pub(super) fn get(regs: &[Self], base: usize, src: Src) -> Option<Self> {
        Some(match src {
            Src::Local(i) | Src::Take(i) => regs[base + i as usize],
            Src::Minimum(b) => Self::Minimum(b),
            Src::Small(i) => Self::Int(i.into()),
            Src::Bit(b) => Self::Bit(b),
            Src::Unit => Self::Unit,
            Src::Peer(id) | Src::Function(id) => Self::Function(id),
            _ => return None,
        })
    }

    #[inline(always)]
    pub(super) fn binary(self, op: Arithmetic, other: Self) -> Option<Self> {
        use Arithmetic::*;
        let (Self::Int(x), Self::Int(y)) = (self, other) else {
            if matches!(self, Self::Float(_)) || matches!(other, Self::Float(_)) {
                let real = |v| match v {
                    Self::Float(bits) => Some(f64::from_bits(bits)),
                    Self::Int(n) => V::Small(n).exact_real(),
                    _ => None,
                };
                let x = real(self)?;
                let y = real(other)?;
                return match op.real(x, y) {
                    Value::Float(bits) => Some(Self::Float(bits)),
                    Value::Bit(b) => Some(Self::Bit(b)),
                    _ => None,
                };
            }
            if let (Self::Bit(a), Eq, Self::Bit(b)) = (self, op, other) {
                return Some(Self::Bit(a == b));
            }
            return None;
        };
        Self::whole(x, op, y)
    }

    #[inline(always)]
    pub(super) fn whole(x: i64, op: Arithmetic, y: i64) -> Option<Self> {
        use Arithmetic::*;
        Some(match op {
            Add => Self::Int(x.checked_add(y)?),
            Sub => Self::Int(x.checked_sub(y)?),
            Mul => Self::Int(x.checked_mul(y)?),
            Less => Self::Bit(x < y),
            Greater => Self::Bit(x > y),
            Eq => Self::Bit(x == y),
            Div => return None,
        })
    }

    #[inline(always)]
    fn operand(regs: &[Self], base: usize, constants: &[V], src: Src) -> Option<Self> {
        match src {
            Src::Const(i) => Self::number(&constants[i as usize]),
            _ => Self::get(regs, base, src),
        }
    }

    // Ordinary integer operations need only the payload. In particular
    // an immediate need not be materialized in a temporary Word.
    #[inline(always)]
    fn direct_binary(
        regs: &[Self],
        base: usize,
        constants: &[V],
        x: Src,
        op: Arithmetic,
        y: Src,
    ) -> Option<Self> {
        let int = |src| match src {
            Src::Small(i) => Some(i64::from(i)),
            Src::Local(i) | Src::Take(i) => match regs[base + i as usize] {
                Self::Int(n) => Some(n),
                _ => None,
            },
            _ => None,
        };
        if let Some(a) = int(x)
            && let Some(b) = int(y)
        {
            return Self::whole(a, op, b);
        }
        Self::mixed_binary(regs, base, constants, x, op, y)
    }

    // Keep float conversion and rounding out of the integer dispatch loop.
    #[inline(never)]
    fn mixed_binary(
        regs: &[Self],
        base: usize,
        constants: &[V],
        x: Src,
        op: Arithmetic,
        y: Src,
    ) -> Option<Self> {
        let a = Self::operand(regs, base, constants, x)?;
        let b = Self::operand(regs, base, constants, y)?;
        a.binary(op, b)
    }

    // A callback may need an activation in the full entry.
    #[inline(always)]
    fn can_pass(self, p: &Program, slot: usize) -> bool {
        !matches!(self, Word::Function(_)) || matches!(p.permissions[slot], Permission::Glob)
    }

    pub(super) fn number(v: &V) -> Option<Self> {
        match *v {
            V::Float(bits) => Some(Self::Float(bits)),
            V::Small(n) => Some(Self::Int(n)),
            V::Bit(b) => Some(Self::Bit(b)),
            _ => None,
        }
    }

    pub(super) fn expand(self) -> V {
        match self {
            Self::Int(n) => V::Small(n),
            Self::Minimum(b) => V::Minimum(b),
            Self::Width(bound, tag) => V::Width(bound, tag),
            Self::Float(bits) => V::Float(bits),
            Self::Bit(b) => V::Bit(b),
            Self::Unit => V::Unit,
            Self::Function(id) => V::Function(id),
            // Direct never creates a private closure. Numeric results
            // must pass Word::result before leaving their window.
            Self::Closure(..) | Self::Partial(_) | Self::Borrowed(_) => {
                unreachable!("private numeric capture")
            }
        }
    }
}

impl<const TRACE: bool> Machine<'_, TRACE> {
    pub(super) fn direct(&mut self) -> Run<()> {
        let regs = &mut self.words;
        regs.clear();
        for x in &self.regs[self.base..] {
            regs.push(match *x {
                V::Small(n) => Word::Int(n),
                V::Float(bits) => Word::Float(bits),
                V::Bit(b) => Word::Bit(b),
                V::Unit => Word::Unit,
                V::Function(id) => Word::Function(id),
                V::Empty | V::List(..) if !TRACE => return self.direct_lists(),
                _ => return Ok(()),
            })
        }
        #[cfg(all(feature = "jit", target_pointer_width = "64"))]
        if !TRACE
            && let Some(engine) = &mut self.lanes
            && let [Word::Function(id), args @ ..] = regs.as_mut_slice()
            && self
                .calls
                .last()
                .is_some_and(|r| r.root == *id && r.local.1 == 0)
            && self.p.functions[*id as usize].pc == self.pc
            && let Some(result) = engine.cycles.run(self.depth - self.used, *id, args)
        {
            return self.returned(result.expand());
        }
        // Observation counts intermediate register windows and all leaf
        // frames. Keep it on the ordinary one-instruction dispatch.
        let (mut base, mut pc) = if !TRACE && let [Word::Function(id), Word::Int(arg)] = regs[..] {
            let Some(next) = self.branch(id, arg)? else {
                return Ok(());
            };
            next
        } else {
            (0, self.pc)
        };
        let mut regs = &mut self.words;
        #[cfg(all(feature = "jit", target_pointer_width = "64"))]
        let mut nested = 10_240usize;
        let mut warmup = 8;
        let code = &self.p.code;
        if TRACE {
            self.report.direct += 1
        }
        loop {
            if TRACE {
                self.report.max_registers = self.report.max_registers.max(self.base + regs.len());
                self.report.max_returns = self.report.max_returns.max(self.calls.len());
            }
            macro_rules! read {
                ($src:expr) => {
                    match Word::operand(regs, base, &self.constants, $src) {
                        Some(x) => x,
                        None => break,
                    }
                };
            }
            let (dst, value) = match code[pc] {
                Instr::Binary(dst, op, x, y) => {
                    let Some(v) = Word::direct_binary(regs, base, &self.constants, x, op, y) else {
                        break;
                    };
                    (dst, v)
                }
                Instr::Cast(dst, x, id) => {
                    let Shape::Number(target) = self.p.conversions[id as usize] else {
                        break;
                    };
                    let Some(value) = read!(x).cast(target) else {
                        break;
                    };
                    (dst, value)
                }
                Instr::Widen(dst, x, Src::Minimum(Base::Float), _) => {
                    let Some(value) = read!(x).cast(Base::Float) else {
                        break;
                    };
                    (dst, value)
                }
                Instr::Primitive(dst, Builtin::Native(op), args, depth) => {
                    // Leave a missing depth allowance, a zero divisor or an
                    // overflowing quotient to the original instruction.
                    let Some(kind) = real::IntegerDivision::primitive(op) else {
                        break;
                    };
                    if depth != 0
                        && self.calls.last().is_some_and(|r| r.root == SCALAR)
                        && self.depth - self.used < depth as usize
                    {
                        break;
                    }
                    let &[x, y] = args.slice(self.p) else { break };
                    let (Word::Int(x), Word::Int(y)) = (read!(x), read!(y)) else {
                        break;
                    };
                    let Some(value) = kind.checked(x, y) else {
                        break;
                    };
                    if TRACE {
                        self.report.calls += 1;
                        self.report.primitives += 1;
                    }
                    (dst, Word::Int(value))
                }
                Instr::Not(dst, x) => {
                    let Word::Bit(b) = read!(x) else { break };
                    (dst, Word::Bit(!b))
                }
                Instr::Copy(dst, x) => (dst, read!(x)),
                Instr::Jump(to) => {
                    pc = to;
                    continue;
                }
                Instr::Unless(x, to) => {
                    let Word::Bit(b) = read!(x) else { break };
                    pc = if b { pc + 1 } else { to };
                    continue;
                }
                Instr::Send(dst, key, src) if !TRACE => {
                    let payload = read!(src);
                    let response = self.immediate_word(key, payload)?;
                    regs = &mut self.words;
                    let Some(word) = response else { break };
                    #[cfg(test)]
                    {
                        self.report.in_place += 1;
                    }
                    (dst, word)
                }
                Instr::Call {
                    dest,
                    function,
                    args,
                    tail,
                    edge,
                } => {
                    // No capturing closure can enter this window. A local
                    // sibling therefore shares only the bare function slot.
                    let id = match function {
                        Src::Function(id) | Src::Peer(id) => id,
                        Src::Local(0) => {
                            let Word::Function(id) = regs[base] else {
                                break;
                            };
                            id
                        }
                        _ => break,
                    };
                    let callee = &self.p.functions[id as usize];
                    if edge == Edge::Conditional
                        || args.count as usize != callee.arity
                        || callee.delayed != 0
                        || matches!(callee.entry, Entry::Primitive(_))
                    {
                        break;
                    }
                    // Abstract arguments must be dropped by the full entry.
                    if callee.erased != 0 {
                        break;
                    }
                    let (cost, root) = callee.enter(
                        self.p,
                        id,
                        self.calls.last().map(|r| r.root),
                        CallMode { tail, edge },
                    );
                    if self.used > self.depth - cost {
                        return Err(RuntimeError::Depth);
                    }
                    let next = if tail { base } else { base + dest as usize };
                    if args.count == 1 {
                        // Keep both the unary read and the two-slot write in the dispatch loop.
                        let x = read!(self.p.operands[args.first as usize]);
                        if !x.can_pass(self.p, callee.grants) {
                            break;
                        }
                        regs.truncate(next);
                        regs.extend_from_slice(&[Word::Function(id), x]);
                    } else if !place_arguments(self.p, &self.constants, regs, base, next, id, args)
                    {
                        break;
                    }
                    if TRACE {
                        self.report.direct += 1;
                        self.report.calls += 1;
                        self.report.tails += usize::from(tail)
                    }
                    self.used += cost;
                    if tail {
                        let frame = self.calls.last_mut().ok_or(Invalid)?;
                        // A repeated call at this PC preserves its depth and
                        // root. Try one bounded integer path per direct entry.
                        if warmup > 0 && cost == 0 && frame.root == root && edge == Edge::Ordinary {
                            warmup -= 1;
                            if warmup == 0 {
                                #[cfg(all(feature = "jit", target_pointer_width = "64"))]
                                if !TRACE && base == 0 && root == id && args.count >= 2 {
                                    self.lanes.get_or_insert_with(Default::default).cycles.warm(
                                        self.p,
                                        &self.constants,
                                        id,
                                        &regs[next + 1..],
                                    );
                                }
                                if let Some(wide) = integer::repeat::<TRACE>(
                                    self.p,
                                    callee.pc,
                                    pc,
                                    &mut regs[next..],
                                    self.base + next,
                                    #[cfg(all(feature = "jit", target_pointer_width = "64"))]
                                    &mut self.lanes,
                                    self.report,
                                ) {
                                    // The stable zero-cost edge preserves this frame.
                                    // Resume at entry: the exit branch may do arbitrary
                                    // work and callers below this window are still live.
                                    debug_assert!(!TRACE);
                                    frame.local = (0, 0);
                                    self.pc = callee.pc;
                                    self.regs.truncate(self.base);
                                    self.regs
                                        .extend(regs[..=next].iter().copied().map(Word::expand));
                                    self.regs
                                        .extend(wide.into_iter().map(|n| V::pack(Value::Num(n))));
                                    self.base += next;
                                    return Ok(());
                                }
                            }
                        }
                        frame.cost += cost;
                        frame.root = root;
                        frame.local = (0, 0);
                    } else {
                        // The caller's arguments and root are still live.
                        // Success replaces this one child. On a miss, the
                        // normal push below sees the original child inputs.
                        #[cfg(all(feature = "jit", target_pointer_width = "64"))]
                        if !TRACE && args.count >= 2 {
                            // Only inspect the root at the threshold. After
                            // a miss, wrapping keeps the check off the hot
                            // path for the rest of this direct execution.
                            nested = nested.wrapping_sub(1);
                            if nested == 0
                                && root == id
                                && next > base
                                && matches!(regs[base], Word::Function(f) if f == id)
                                && let Some(answer) = self
                                    .lanes
                                    .get_or_insert_with(Default::default)
                                    .cycles
                                    .subtree(
                                        self.p,
                                        &self.constants,
                                        id,
                                        &mut regs[next + 1..],
                                        self.depth - self.used,
                                    )
                            {
                                self.used -= cost;
                                regs.truncate(next);
                                regs.push(answer);
                                pc += 1;
                                nested = 1;
                                continue;
                            }
                        }
                        self.calls.push(Return {
                            width: dest,
                            root,
                            pc: pc + 1,
                            cost,
                            boundaries: 0,
                            local: (0, 0),
                        });
                    }
                    base = next;
                    pc = callee.pc;
                    continue;
                }
                Instr::Return(x) => {
                    if base == 0 {
                        let v = read!(x);
                        return self.returned(v.expand());
                    }
                    // A return from a local register is one copy. Keep a
                    // failed read at this PC with the whole frame intact.
                    match x {
                        Src::Local(i) | Src::Take(i) => regs[base] = regs[base + i as usize],
                        _ => regs[base] = read!(x),
                    }
                    let frame = self.calls.pop().ok_or(Invalid)?;
                    self.used -= frame.cost;
                    // The function occupies the return destination.
                    // It is still live, even for a nullary function.
                    regs.truncate(base + 1);
                    pc = frame.pc;
                    base -= frame.width as usize;
                    continue;
                }
                _ => break,
            };
            regs.truncate(base + dst as usize);
            regs.push(value);
            pc += 1;
        }
        if TRACE {
            self.report.expansions += 1
        }
        self.pc = pc;
        self.regs.truncate(self.base);
        self.regs.extend(regs.iter().copied().map(Word::expand));
        self.base += base;
        Ok(())
    }
}

// Snapshot all arguments before overwriting any source. A tail call
// may permute the entire parameter window. A miss leaves it intact.
#[inline(never)]
fn place_arguments(
    p: &Program,
    constants: &[V],
    regs: &mut Vec<Word>,
    base: usize,
    next: usize,
    id: u32,
    args: Args,
) -> bool {
    let grants = p.functions[id as usize].grants;
    let arg = |regs: &[Word], i: usize| {
        let x = p.operands[args.first as usize + i];
        let v = Word::operand(regs, base, constants, x)?;
        v.can_pass(p, grants + i).then_some(v)
    };
    let f = Word::Function(id);
    match args.count {
        2 => {
            let (Some(x), Some(y)) = (arg(regs, 0), arg(regs, 1)) else {
                return false;
            };
            regs.truncate(next);
            regs.extend_from_slice(&[f, x, y]);
        }
        3 => {
            let (Some(x), Some(y), Some(z)) = (arg(regs, 0), arg(regs, 1), arg(regs, 2)) else {
                return false;
            };
            regs.truncate(next);
            regs.extend_from_slice(&[f, x, y, z]);
        }
        n => {
            let start = regs.len();
            regs.push(f);
            for i in 0..n as usize {
                let Some(value) = arg(regs, i) else { break };
                regs.push(value);
            }
            if regs.len() != start + 1 + n as usize {
                regs.truncate(start);
                return false;
            }
            regs.copy_within(start.., next);
            regs.truncate(next + 1 + n as usize);
        }
    }

    true
}
