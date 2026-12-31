//! Only constants from the immutable program can outlive a register
//! borrow. A state reference resolves to a live outer cell for this block.
use super::*;

impl<'a, const TRACE: bool> Builder<'_, 'a, TRACE> {
    pub(super) fn read(&mut self, frame: &Frame, src: Src) -> Option<Term> {
        Some(match src {
            Src::Local(i) | Src::Take(i) => *frame.slots.get(i.checked_sub(1)? as usize)?,
            Src::Up(i) => *frame.up.get(i as usize)?,
            Src::Small(x) => Term::Int(self.word(x.into())),
            Src::Bit(b) => Term::Bit(b),
            Src::Global(i) => self.fixed(self.vm.globals.get(i as usize)?.as_ref()?)?,
            Src::Const(i) => match self.vm.p.constants.get(i as usize)? {
                Value::Text(text) => Term::Text(self.text(text)),
                _ => self.fixed(self.vm.constants.get(i as usize)?)?,
            },
            _ => return None,
        })
    }

    pub(super) fn fixed(&mut self, value: &V) -> Option<Term> {
        match *value {
            V::Small(x) => Some(Term::Int(self.word(x))),
            V::Bit(x) => Some(Term::Bit(x)),
            V::Reference(id) => {
                // Only inert outer lists can pass through helper calls.
                let cell = self.vm.state_position(id).ok()?;
                let V::List(0, data) = self.vm.regs[..self.vm.base].get(cell)? else {
                    return None;
                };
                matches!(&**data, value::Sequence::Flat(_, value::Elements::Plain))
                    .then_some(Term::Reference(cell))
            }
            _ => None,
        }
    }

    pub(super) fn args(&mut self, frame: &Frame, args: Args) -> Option<Vec<Term>> {
        if args.count > 16 {
            return None;
        }
        args.slice(self.vm.p)
            .iter()
            .map(|&x| self.read(frame, x))
            .collect()
    }

    pub(super) fn product(&mut self, values: Vec<Term>) -> usize {
        let i = self.products.len();
        self.products.push(values);
        i
    }

    pub(super) fn tuple(&mut self, values: Vec<Term>) -> Term {
        Term::Tuple(self.product(values))
    }

    pub(super) fn pair(&self, value: Term) -> Option<[usize; 2]> {
        let Term::Tuple(i) = value else { return None };
        let [a, b] = self.products[i].as_slice() else {
            return None;
        };
        Some([a.int()?, b.int()?])
    }

    pub(super) fn word(&mut self, n: i64) -> usize {
        let i = self.plan.words.len();
        self.plan.words.push(n);
        i
    }

    pub(super) fn text(&mut self, text: &'a str) -> usize {
        let i = self.plan.texts.len();
        self.plan.texts.push(text);
        i
    }

    pub(super) fn binary(&mut self, x: Term, op: Arithmetic, y: Term) -> Option<Term> {
        let dst = self.word(0);
        match (x, op, y) {
            (Term::Text(a), Arithmetic::Eq, Term::Text(b)) => {
                self.plan.code.push(Action::Same(a, b, dst));
                Some(Term::Test(dst))
            }
            (Term::Int(a), op, Term::Int(b)) => {
                self.plan.code.push(Action::Binary(a, op, b, dst));
                Some(match op {
                    Arithmetic::Add | Arithmetic::Sub | Arithmetic::Mul => Term::Int(dst),
                    Arithmetic::Eq | Arithmetic::Less | Arithmetic::Greater => Term::Test(dst),
                    Arithmetic::Div => return None,
                })
            }
            _ => None,
        }
    }

    pub(super) fn parts(&self, term: Term) -> Option<Vec<Piece>> {
        Some(match term {
            Term::Text(x) => vec![Piece::Text(x)],
            Term::Decimal(x) => vec![Piece::Integer(x)],
            Term::Concat(x) => self.plan.outputs[x].clone(),
            _ => return None,
        })
    }

    pub(super) fn native(&mut self, op: Op, args: &[Term]) -> Option<Term> {
        use Term::*;
        // Partition and Decimal check success before exposing fields.
        // On a miss Step runs the original callback, including nil arms.
        Some(match (op, args) {
            (op, &[Int(x), Int(y)]) => {
                let div = real::IntegerDivision::primitive(op)?;
                let dst = self.word(0);
                self.plan.code.push(Action::Divide(x, div, y, dst));
                Int(dst)
            }
            (Op::Split, &[Text(x), Text(sep)]) => {
                let dst = self.plan.fields.len();
                self.plan.fields.push(Columns::default());
                self.plan.code.push(Action::Split(x, sep, dst));
                Fields(dst)
            }
            (Op::Partition, &[Text(x), Text(sep)]) => {
                let left = self.text("");
                let right = self.text("");
                self.plan.code.push(Action::Partition(x, sep, left));
                self.tuple(vec![Bit(true), Text(left), Text(right)])
            }
            (Op::Trim | Op::TrimStart | Op::TrimEnd, &[Text(x)]) => {
                let dst = self.text("");
                self.plan.code.push(Action::Trim(x, op, dst));
                Text(dst)
            }
            (Op::Decimal, &[Text(x)]) => {
                let dst = self.word(0);
                self.plan.code.push(Action::Decimal(x, dst));
                self.tuple(vec![Bit(true), Int(dst)])
            }
            _ => return None,
        })
    }
}

impl Term {
    pub(super) fn int(self) -> Option<usize> {
        if let Self::Int(i) = self {
            Some(i)
        } else {
            None
        }
    }
}
