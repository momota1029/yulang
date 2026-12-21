//! Register returns contain no handlers. Store them in pop order and
//! allocate only for the fresh prefix on recapture.
use super::{Pending, Return, Scalar, Stats};
use crate::elide::known::Path;
use std::rc::Rc;

const WIDTH: usize = 4;
type Step = (Return, Scalar);

pub(crate) struct Registers {
    path: Path,
    cells: [Option<Step>; WIDTH],
    tail: Option<Cursor>,
}

#[derive(Clone)]
struct Cursor {
    bank: Rc<Registers>,
    offset: usize,
}

pub(super) struct Reader {
    pub path: Path,
    rest: Option<Cursor>,
}

impl Reader {
    pub fn new(path: Path) -> Self {
        Self { path, rest: None }
    }

    pub fn open(bank: Rc<Registers>) -> Self {
        let path = bank.path;
        let rest = if bank.cells[0].is_some() {
            Some(Cursor { bank, offset: 0 })
        } else {
            bank.tail.clone()
        };
        Self { path, rest }
    }

    pub fn pop(&mut self, stats: &mut Stats) -> Option<Step> {
        let cursor = self.rest.as_mut()?;
        let step = cursor.bank.cells[cursor.offset].as_ref().unwrap().clone();
        stats.register_reads += 1;
        cursor.offset += 1;
        if cursor.offset == WIDTH || cursor.bank.cells[cursor.offset].is_none() {
            self.rest = cursor.bank.tail.clone();
        }
        Some(step)
    }

    pub fn capture(&mut self, pending: &Pending, stats: &mut Stats) -> Option<Rc<Registers>> {
        if self.rest.is_none() && matches!(pending, Pending::Base(_)) {
            return None;
        }
        stats.shared_tails += usize::from(self.rest.is_some());
        Some(Registers::save(self.path, pending, self.rest.take(), stats))
    }
}

impl Registers {
    fn save(
        path: Path,
        mut pending: &Pending,
        mut tail: Option<Cursor>,
        stats: &mut Stats,
    ) -> Rc<Self> {
        let cells = std::array::from_fn(|_| {
            let Pending::Frame {
                pc,
                right,
                live,
                outer,
            } = *pending
            else {
                return None;
            };
            pending = outer;
            stats.register_writes += 1;
            stats.joins += 1; // logical return instructions, including packed ones
            Some((
                Return {
                    pc,
                    right,
                    depth: 0,
                },
                live.clone(),
            ))
        });
        if !matches!(pending, Pending::Base(_)) {
            tail = Some(Cursor {
                bank: Self::save(path, pending, tail, stats),
                offset: 0,
            });
        }
        Rc::new(Self { path, cells, tail })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        Code, Frame, Mode,
        Op::*,
        Saved, Stop, Term, V, Word,
        evidence::Context,
        fixtures::{A, B, num},
    };
    use yu_core::effect::nominal::syntax::script::cps::{Input, Primitive};

    fn registers(saved: &Saved) -> &Rc<Registers> {
        let Saved::Flat(frames) = saved else {
            panic!("expected a private capture")
        };
        let [Frame::Registers(bank)] = frames.as_ref() else {
            panic!("expected just the register returns")
        };
        bank
    }

    #[test]
    fn two_recaptures_share_exactly_the_unread_suffix() {
        // (λf. f () + 3) (λ_. request A () + request B ())
        let input = Input {
            graph: Term::new(vec![
                Var(0),
                Lit(Word::Unit),
                App(0, 1),
                num(3),
                Pair(2, 3),
                Lam(4),
                Lit(Word::Unit),
                Request(A, 6),
                Lit(Word::Unit),
                Request(B, 8),
                Pair(7, 9),
                Lam(10),
                App(5, 11),
            ])
            .unwrap(),
            binaries: vec![(4, Primitive::Add), (10, Primitive::Add)],
            outputs: 0,
        };
        let code = Code::from_input(&input, true);
        for mode in Mode::ALL {
            let mut stats = Stats::default();
            let Err(Stop::Request(A, _, _, first)) = code.run(mode, &mut stats, 500) else {
                panic!("missing A")
            };
            let original = Rc::downgrade(registers(&first));
            let invoke = |k: &Saved, n, stats: &mut Stats| {
                let mut ctx = Context::new(&code, mode);
                let job = ctx.invoke(k, V::Small(n), stats);
                code.drive(ctx, stats, 500, job)
            };
            for n in [1, 100] {
                let Err(Stop::Request(B, _, _, second)) = invoke(&first, n, &mut stats) else {
                    panic!("missing B")
                };
                let tail = registers(&second).tail.as_ref().unwrap();
                assert!(Rc::ptr_eq(&tail.bank, registers(&first)));
                assert_eq!(tail.offset, 1);
                for m in [7, 80] {
                    assert!(matches!(invoke(&second,m,&mut stats), Ok(V::Small(x)) if x==n+m+3));
                }
            }
            assert_eq!((stats.register_writes, stats.shared_tails), (4, 2));
            drop(first);
            assert!(original.upgrade().is_none());
        }
    }
}
