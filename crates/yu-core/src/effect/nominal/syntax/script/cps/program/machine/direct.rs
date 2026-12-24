//! The same instructions and return stack, with a copyable register
//! window. On encountering an unsupported operand or instruction the
//! current PC still denotes the *unexecuted* instruction. No replay.
use super::*;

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
                V::Bit(b) => Word::Bit(b),
                V::Unit => Word::Unit,
                V::Function(id) => Word::Function(id),
                _ => return Ok(()),
            })
        }
        let mut base: usize = 0;
        let mut pc = self.pc;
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
                    match Word::get(regs, base, $src) {
                        Some(x) => x,
                        None => break,
                    }
                };
            }
            let (dst, value) = match code[pc] {
                Instr::Binary(dst, op, x, y) => {
                    let Some(v) = read!(x).binary(op, read!(y)) else {
                        break;
                    };
                    (dst, v)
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
                Instr::Call {
                    dest,
                    function: Src::Function(id),
                    args,
                    tail,
                    edge,
                } => {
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
                        let x = self.p.operands[args.first as usize];
                        let arg = read!(x);
                        regs.truncate(next);
                        regs.extend([Word::Function(id), arg]);
                    } else {
                        let actuals = args.slice(self.p);
                        let start = regs.len();
                        regs.push(Word::Function(id));
                        for &x in actuals {
                            let Some(arg) = Word::get(regs, base, x) else {
                                break;
                            };
                            regs.push(arg);
                        }
                        if regs.len() != start + 1 + actuals.len() {
                            regs.truncate(start);
                            break;
                        }
                        regs.copy_within(start.., next);
                        regs.truncate(next + 1 + actuals.len());
                    }
                    if TRACE {
                        self.report.direct += 1;
                        self.report.calls += 1;
                        self.report.tails += usize::from(tail)
                    }
                    self.used += cost;
                    if tail {
                        let frame = self.calls.last_mut().ok_or(Invalid)?;
                        frame.cost += cost;
                        frame.root = root;
                        frame.local = (0, 0);
                    } else {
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
                    let v = read!(x);
                    if base == 0 {
                        return self.returned(v.expand());
                    }
                    let frame = self.calls.pop().ok_or(Invalid)?;
                    self.used -= frame.cost;
                    // The function occupies the return destination.
                    // It is still live, even for a nullary function.
                    regs[base] = v;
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
