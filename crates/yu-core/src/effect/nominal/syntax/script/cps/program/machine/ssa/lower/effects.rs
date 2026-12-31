//! Substitute a non-escaping CPS transfer at its request. The response
//! and optional carry are computed from the same incoming arguments.
use super::*;
use linear::{Choice, Eval, Input, Path, Response, Transfer};

struct Resume {
    reply: Term,
    next: Option<Id>,
}

enum ArmEnd {
    Resume(Resume),
    Stop,
}

struct Arm {
    count: Id,
    installs: usize,
    old: Option<Id>,
    payload: Term,
    temps: Vec<Id>,
}

impl<const T: bool> Builder<'_, '_, T> {
    pub(super) fn handler(&mut self, key: usize) -> Option<HandlerState> {
        if self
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
            let (arm, table, seed) = self.m.ssa_handler(key)?;
            self.response = Some(arm);
            let h = HandlerState {
                table,
                key,
                value: match seed {
                    Some(n) => Some(self.root(Word::Int(n))?),
                    None => None,
                },
                count: self.root(Word::Int(0))?,
            };
            self.body.handler = Some(h);
            h
        };
        Some(handler)
    }

    pub(super) fn resume(&mut self, k: &mut Continuation, key: usize, v: Term) -> Option<Term> {
        match v {
            Term::Unit if self.p.ports[key].argument.is_none() => (),
            Term::Value(x) if self.kind(x) == Kind::Int => (),
            _ => return None,
        }
        let handler = self.handler(key)?;
        let mut arm = Arm {
            count: k.current(self, handler.count),
            installs: k.installs,
            old: handler.value.map(|i| k.current(self, i)),
            payload: v,
            temps: Vec::new(),
        };
        let response = self.response.take()?;
        let jump = match &response {
            Response::Direct(t) => arm.tail(self, t)?,
            Response::Branch(choice) => arm.choice(self, choice)?,
        };
        self.response = Some(response);
        let one = self.literal(Word::Int(1))?;
        let count = self.binary(Arithmetic::Add, arm.count, one)?;
        k.bind(self, handler.count, count)?;
        if let Some(slot) = handler.value {
            k.bind(self, slot, jump.next?)?;
        }
        Some(jump.reply)
    }
}

impl Arm {
    fn choice<const T: bool>(
        &mut self,
        b: &mut Builder<'_, '_, T>,
        choice: &Choice,
    ) -> Option<Resume> {
        self.apply(b, &choice.prefix)?;
        let cond = self.read(b, choice.test)?.id()?;
        let split = b.split(cond)?;
        let yes = self.path(b, &choice.yes)?;
        let alt = b.otherwise(split)?;
        self.temps.truncate(choice.prefix.len());
        let no = self.path(b, &choice.no)?;
        b.join(alt)?;
        // Only live edges supply arguments. A stopping edge does not
        // synthesize a reply or evaluate any part of the continuation.
        let (yes, no) = match (yes, no) {
            (ArmEnd::Resume(x), ArmEnd::Resume(y)) => (x, y),
            (ArmEnd::Stop, ArmEnd::Resume(r)) | (ArmEnd::Resume(r), ArmEnd::Stop) => {
                return Some(r);
            }
            (ArmEnd::Stop, ArmEnd::Stop) => return None,
        };
        let reply = match (yes.reply, no.reply) {
            (Term::Unit, Term::Unit) => Term::Unit,
            (Term::Value(x), Term::Value(y)) => Term::Value(b.parameter(cond, x, y)?),
            _ => return None,
        };
        Some(Resume {
            reply,
            next: match (yes.next, no.next) {
                (Some(x), Some(y)) => Some(b.parameter(cond, x, y)?),
                (None, None) => None,
                _ => return None,
            },
        })
    }

    fn path<const T: bool>(&mut self, b: &mut Builder<'_, '_, T>, path: &Path) -> Option<ArmEnd> {
        match path {
            Path::Resume(t) => Some(ArmEnd::Resume(self.tail(b, t)?)),
            Path::Branch(choice) => Some(ArmEnd::Resume(self.choice(b, choice)?)),
            Path::Stop { operations, result } => {
                self.apply(b, operations)?;
                let (kind, value) = match self.read(b, *result)? {
                    Term::Unit => (Answer::Unit, b.literal(Word::Int(0))?),
                    Term::Value(id) => (Answer::Scalar(b.kind(id)), id),
                    _ => return None,
                };
                if *b.body.stop.get_or_insert(kind) != kind {
                    return None;
                }
                b.emit(
                    b.kind(value),
                    Op::Stop {
                        value,
                        count: self.count,
                        installs: self.installs,
                    },
                )?;
                Some(ArmEnd::Stop)
            }
        }
    }

    fn read<const T: bool>(&self, b: &mut Builder<'_, '_, T>, x: Input) -> Option<Term> {
        Some(match x {
            Input::Owner(Src::Unit) => Term::Unit,
            Input::Owner(Src::Small(n)) => Term::Value(b.literal(Word::Int(n.into()))?),
            Input::Owner(Src::Bit(x)) => Term::Value(b.literal(Word::Bit(x))?),
            Input::Owner(Src::Local(2)) => Term::Value(self.old?),
            Input::Payload => self.payload,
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
        let out = match (self.old, transfer.args.as_slice()) {
            (None, [Input::Owner(Src::Unit)]) => None,
            (Some(_), [Input::Owner(Src::Unit), out]) => Some(*out),
            _ => return None,
        };
        self.apply(b, &transfer.operations)?;
        let reply = self.read(b, transfer.reply)?;
        let next = match out {
            Some(x) => Some(self.read(b, x)?.id()?),
            None => None,
        };
        Some(Resume { reply, next })
    }
}
