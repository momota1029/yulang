//! Substitute a non-escaping CPS transfer at its request. A response
//! consists of two arguments computed from the SAME old state: the value
//! delivered to k, and the state visible to its next request.
use super::*;
use linear::{Eval, Input, Response, Transfer};

struct Resume {
    reply: Term,
    next: Id,
}

struct Arm {
    old: Id,
    payload: Id,
    temps: Vec<Id>,
}

impl<const T: bool> Builder<'_, '_, T> {
    pub(super) fn resume(&mut self, k: &mut Continuation, key: usize, v: Id) -> Option<Term> {
        if self.kind(v) != Kind::Int
            || self
                .handlers
                .iter()
                .any(|&i| self.p.handlers[i].arms.iter().any(|a| a.operation == key))
        {
            return None;
        }
        let handler = if let Some(h) = self.body.handler {
            if h.key != key {
                return None;
            }
            h
        } else {
            let (arm, seed) = self.m.ssa_handler(key)?;
            self.response = Some(arm);
            let h = HandlerState {
                key,
                value: self.root(Word::Int(seed))?,
                count: self.root(Word::Int(0))?,
            };
            self.body.handler = Some(h);
            h
        };
        let mut arm = Arm {
            old: k.current(self, handler.value),
            payload: v,
            temps: Vec::new(),
        };
        let response = self.response.take()?;
        let jump = match &response {
            Response::Direct(t) => arm.tail(self, t)?,
            Response::Branch(choice) => {
                arm.apply(self, &choice.prefix)?;
                let cond = arm.read(self, choice.test)?.id()?;
                let split = self.split(cond)?;
                let yes = arm.tail(self, &choice.yes)?;
                let alt = self.otherwise(split)?;
                arm.temps.truncate(choice.prefix.len());
                let no = arm.tail(self, &choice.no)?;
                self.join(alt)?;
                let reply = match (yes.reply, no.reply) {
                    (Term::Unit, Term::Unit) => Term::Unit,
                    (Term::Value(x), Term::Value(y)) => Term::Value(self.parameter(cond, x, y)?),
                    _ => return None,
                };
                Resume {
                    reply,
                    next: self.parameter(cond, yes.next, no.next)?,
                }
            }
        };
        self.response = Some(response);
        let one = self.literal(Word::Int(1))?;
        let count = self.binary(Arithmetic::Add, k.current(self, handler.count), one)?;
        k.bind(self, handler.count, count)?;
        k.bind(self, handler.value, jump.next)?;
        Some(jump.reply)
    }
}

impl Arm {
    fn read<const T: bool>(&self, b: &mut Builder<'_, '_, T>, x: Input) -> Option<Term> {
        Some(match x {
            Input::Owner(Src::Unit) => Term::Unit,
            Input::Owner(Src::Small(n)) => Term::Value(b.literal(Word::Int(n.into()))?),
            Input::Owner(Src::Bit(x)) => Term::Value(b.literal(Word::Bit(x))?),
            Input::Owner(Src::Local(2)) => Term::Value(self.old),
            Input::Payload => Term::Value(self.payload),
            Input::Temporary(i) => Term::Value(*self.temps.get(i)?),
            _ => return None,
        })
    }

    fn apply<const T: bool>(&mut self, b: &mut Builder<'_, '_, T>, ops: &[Eval]) -> Option<()> {
        for term in ops.get(self.temps.len()..)? {
            b.budget = b.budget.checked_sub(1)?;
            let (Eval::Binary(_, x, y) | Eval::Integer(_, x, y)) = *term else {
                return None;
            };
            let x = self.read(b, x)?.id()?;
            let y = self.read(b, y)?.id()?;
            let z = match *term {
                Eval::Binary(op, ..) => b.binary(op, x, y)?,
                Eval::Integer(op, ..) => b.divide(op, x, y)?,
                _ => return None,
            };
            self.temps.push(z);
        }
        Some(())
    }

    fn tail<const T: bool>(
        &mut self,
        b: &mut Builder<'_, '_, T>,
        transfer: &Transfer,
    ) -> Option<Resume> {
        let [Input::Owner(Src::Unit), out] = *transfer.args.as_slice() else {
            return None;
        };
        self.apply(b, &transfer.operations)?;
        let reply = self.read(b, transfer.reply)?;
        let next = self.read(b, out)?.id()?;
        Some(Resume { reply, next })
    }
}
