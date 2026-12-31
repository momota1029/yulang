//! Use the same verified owner transfers as the loop evaluator. An
//! operation sees one old state. Its two live outputs are a reply to
//! this expression and the state seen by the next operation, including
//! one reached by resuming a parent visit.
use super::*;
use linear::{Choice, Eval, Input, Path, Response, Transfer};

impl<const T: bool> Builder<'_, '_, T> {
    // Resolve logical references against each activation's alias partition.
    pub(super) fn state(&mut self, frame: &Frame, src: Src) -> Option<usize> {
        let name = self.read(frame, src)?.value()?.0.checked_sub(FIXED)?;
        let refs = &mut self.plan.references;
        if let Some(i) = refs.iter().position(|&x| x == name) {
            return Some(i);
        }
        refs.push(name);
        Some(refs.len() - 1)
    }

    // A true result terminates this path with a non-resuming send.
    pub(super) fn send(&mut self, key: usize, payload: Name, dst: u16) -> Option<bool> {
        if self.plan.handler.is_some_and(|h| h.key() != key) {
            return None;
        }
        if let Some(table) = self.vm.abortive_table(key) {
            self.plan.handler = Some(Handler::Abort { key, table });
            self.plan.code.push(Step::Abort(payload));
            return Some(true);
        }
        let (response, table, Some(_)) = self.vm.ssa_handler(key)? else {
            return None;
        };
        self.plan.handler = Some(Handler::Resume { key, table });
        let state = self.reserve(1)?;
        self.plan.code.push(Step::Request(payload, state));
        let mut arm = Arm {
            payload,
            old: Name(state),
            dst,
            temps: SmallVec::new(),
        };
        match response {
            Response::Direct(t) => arm.tail(self, t)?,
            Response::Branch(c) => arm.choice(self, &c)?,
        }
        Some(false)
    }
}

struct Arm {
    payload: Name,
    old: Name,
    dst: u16,
    temps: SmallVec<[Name; 8]>,
}

impl Arm {
    fn read<const T: bool>(&self, b: &mut Builder<'_, '_, T>, input: Input) -> Option<Name> {
        match input {
            Input::Owner(Src::Unit) => b.literal(Word::Unit)?.value(),
            Input::Owner(Src::Small(n)) => b.literal(Word::Int(n.into()))?.value(),
            Input::Owner(Src::Bit(x)) => b.literal(Word::Bit(x))?.value(),
            Input::Owner(Src::Local(2)) => Some(self.old),
            Input::Payload => Some(self.payload),
            Input::Temporary(i) => self.temps.get(i).copied(),
            _ => None,
        }
    }

    fn apply<const T: bool>(&mut self, b: &mut Builder<'_, '_, T>, ops: &[Eval]) -> Option<()> {
        for term in ops.get(self.temps.len()..)? {
            b.fuel = b.fuel.checked_sub(1)?;
            let (Eval::Binary(_, x, y) | Eval::Integer(_, x, y)) = *term else {
                return None;
            };
            let x = self.read(b, x)?;
            let y = self.read(b, y)?;
            let dst = b.reserve(1)?;
            b.plan.code.push(match *term {
                Eval::Binary(op, ..) => Step::Binary(x, op, y, dst),
                Eval::Integer(div, ..) => Step::Divide(x, div, y, dst),
                _ => return None,
            });
            self.temps.push(Name(dst));
        }
        Some(())
    }

    fn tail<const T: bool>(&mut self, b: &mut Builder<'_, '_, T>, t: &Transfer) -> Option<()> {
        let [Input::Owner(Src::Unit), next] = *t.args.as_slice() else {
            return None;
        };
        self.apply(b, &t.operations)?;
        let reply = self.read(b, t.reply)?;
        let next = self.read(b, next)?;
        b.plan.code.push(Step::Resume {
            reply,
            next,
            dst: self.dst,
        });
        Some(())
    }

    fn path<const T: bool>(&mut self, b: &mut Builder<'_, '_, T>, path: &Path) -> Option<()> {
        match path {
            Path::Resume(t) => self.tail(b, t),
            Path::Branch(c) => self.choice(b, c),
            Path::Stop { operations, result } => {
                self.apply(b, operations)?;
                let answer = self.read(b, *result)?;
                b.plan.code.push(Step::Stop(answer));
                Some(())
            }
        }
    }

    fn choice<const T: bool>(&mut self, b: &mut Builder<'_, '_, T>, c: &Choice) -> Option<()> {
        self.apply(b, &c.prefix)?;
        let cond = self.read(b, c.test)?;
        let split = b.plan.code.len();
        b.plan.code.push(Step::Reject);
        self.path(b, &c.yes)?;
        let join = b.plan.code.len();
        b.plan.code.push(Step::Reject);
        b.plan.code[split] = Step::Unless(cond, join + 1);
        self.temps.truncate(c.prefix.len());
        self.path(b, &c.no)?;
        b.plan.code[join] = Step::Jump(b.plan.code.len());
        Some(())
    }
}
