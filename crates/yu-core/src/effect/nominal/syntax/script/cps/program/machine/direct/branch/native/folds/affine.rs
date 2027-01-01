//! Lower one strict fold callback to an integer update. The only call
//! admitted is a closed local request receiving the element unchanged.
use super::*;

pub(super) struct Plan {
    expr: Form,
    request: Option<(u32, Edge)>,
}

// Leave ordinary single-call joins on the existing checked path. Only
// reversed subtraction there needs an ordered accumulator update.
pub(super) fn accepts_call(p: &Program, id: u32, rest: &[Instr]) -> bool {
    if let [Instr::Binary(_, op, a, b), Instr::Return(_), ..] = rest
        && (op != &Arithmetic::Sub || slot(*a) != Some(3) || slot(*b) != Some(1))
    {
        return false;
    }
    p.starts_request(p.functions[id as usize].pc)
}

impl<const TRACE: bool> Machine<'_, TRACE> {
    pub(super) fn ordered_fold(
        &mut self,
        plan: Plan,
        root: u32,
        budget: usize,
        dst: usize,
        first: i64,
        last: i64,
        len: usize,
    ) -> Option<V> {
        let seed = integer(&self.regs[dst])?;
        let Some((id, edge)) = plan.request else {
            let update = plan.expr.bind(first, 0, 0)?;
            return update.run(len, seed).map(|x| V::pack(Value::Num(x)));
        };
        let (cost, root) = self.p.functions[id as usize].enter(
            self.p,
            id,
            Some(root),
            CallMode { tail: false, edge },
        );
        let replies = self.local_replies(id, root, budget.checked_sub(cost)?, len, || {
            Some((first, last, true))
        })?;
        // Each piece starts at offset zero, even when its first element
        // is negative. The second piece consumes the first one's result.
        let segment = |start, n, x| {
            let (value, slope) = replies.coefficients(start)?;
            plan.expr.bind(start, value, slope)?.run(n, x)
        };
        let value = if let Some(cut) = replies.cut() {
            let left = usize::try_from(cut.checked_sub(first)?).ok()?;
            let x = segment(first, left, seed)?;
            segment(cut, len.checked_sub(left)?, x)?
        } else {
            segment(first, len, seed)?
        };
        // Do not publish even a successful prefix before both the
        // continuation and arithmetic checks have finished.
        self.serial = replies.serial;
        self.activation = replies.activation;
        #[cfg(test)]
        {
            self.report.grouped_steps += len;
        }
        Some(V::pack(Value::Num(value)))
    }
}

impl Plan {
    #[inline(never)]
    pub(super) fn read(p: &Program, pc: usize) -> Option<Self> {
        let mut regs = [Form::ZERO; 8];
        regs[1].factor = 1;
        regs[2].item = 1;
        let mut top = 3;
        let mut request = None;
        for &op in p.code.get(pc..)?.iter().take(17) {
            let read = |x| match x {
                Src::Small(n) => Some(Form {
                    bias: i128::from(n),
                    ..Form::ZERO
                }),
                Src::Local(j) | Src::Take(j) if j != 0 => regs[..top].get(j as usize).copied(),
                _ => None,
            };
            let (dst, expr) = match op {
                Instr::Binary(d, op, x, y) => (d, read(x)?.combine(op, read(y)?)?),
                Instr::Copy(d, x) => (d, read(x)?),
                Instr::Call {
                    dest,
                    function: Src::Function(id),
                    args,
                    tail: false,
                    edge: edge @ (Edge::Ordinary | Edge::Invoke),
                } if request.is_none()
                    && matches!(args.slice(p), [Src::Local(2) | Src::Take(2)])
                    && p.starts_request(p.functions[id as usize].pc) =>
                {
                    request = Some((id, edge));
                    (
                        dest,
                        Form {
                            reply: 1,
                            ..Form::ZERO
                        },
                    )
                }
                Instr::Return(x) => {
                    return Some(Self {
                        expr: read(x)?,
                        request,
                    });
                }
                _ => return None,
            };
            // Registers 1 and 2 remain the original accumulator and item.
            let dst = dst as usize;
            if !(3..=top).contains(&dst) {
                return None;
            }
            *regs.get_mut(dst)? = expr;
            top = dst + 1;
        }
        None
    }
}

// A temporary denotes factor*acc + item*i + reply*answer(i) + bias.
// Keep the request itself even if the expression cancels its value.
#[derive(Clone, Copy)]
struct Form {
    factor: i128,
    item: i128,
    reply: i128,
    bias: i128,
}

impl Form {
    const ZERO: Self = Self {
        factor: 0,
        item: 0,
        reply: 0,
        bias: 0,
    };

    fn constant(self) -> bool {
        self.factor == 0 && self.item == 0 && self.reply == 0
    }

    fn combine(self, op: Arithmetic, other: Self) -> Option<Self> {
        let join = |x: i128, y: i128| match op {
            Arithmetic::Add => x.checked_add(y),
            Arithmetic::Sub => x.checked_sub(y),
            Arithmetic::Mul if self.constant() => self.bias.checked_mul(y),
            Arithmetic::Mul if other.constant() => x.checked_mul(other.bias),
            _ => None,
        };
        Some(Self {
            factor: join(self.factor, other.factor)?,
            item: join(self.item, other.item)?,
            reply: join(self.reply, other.reply)?,
            bias: join(self.bias, other.bias)?,
        })
    }

    fn bind(self, first: i64, reply: i64, slope: i128) -> Option<series::Update> {
        Some(series::Update {
            factor: self.factor,
            bias: self
                .bias
                .checked_add(self.item.checked_mul(i128::from(first))?)?
                .checked_add(self.reply.checked_mul(i128::from(reply))?)?,
            slope: self.item.checked_add(self.reply.checked_mul(slope)?)?,
        })
    }
}

#[cfg(test)]
mod tests;
