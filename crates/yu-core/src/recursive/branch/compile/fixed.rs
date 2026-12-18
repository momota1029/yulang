//! Project a private scalar initializer to just its result bound while
//! emitting its original instructions. See ClosedInitializers.masks.
//! Each read imports a previous fixed mask, so no obligation can flow
//! back into the producer. Neither endpoint of a module link qualifies.
use super::{Base, Expr, I, Union};

#[derive(Clone, Copy)]
enum Slot {
    Open,
    Linked,
    Fixed(Union),
}

#[derive(Default)]
pub(super) struct Fixed(Vec<Slot>);

impl Fixed {
    pub fn new(count: usize, links: &super::super::Links) -> Self {
        let mut slots = vec![Slot::Open; count];
        for &(a, b) in links.equal.iter().chain(&links.flow) {
            slots[a] = Slot::Linked;
            slots[b] = Slot::Linked;
        }
        Self(slots)
    }

    pub fn get(&self, slot: usize) -> Option<Union> {
        match self.0.get(slot)? {
            Slot::Fixed(ty) => Some(*ty),
            _ => None,
        }
    }

    fn operand(&self, expr: &Expr) -> Option<Union> {
        match expr {
            Expr::Literal(value) => Some(Union::atom(value.kind())),
            Expr::Read(i) => self.get(i.checked_sub(1)?),
            _ => None,
        }
    }

    // Restrict the check to immediate operands. A nested tree is still
    // visited only by the ordinary emitter, including its precision pass.
    pub fn lower(&mut self, i: usize, expr: Expr) -> Result<(Union, Vec<I>), Expr> {
        if !matches!(self.0.get(i), Some(Slot::Open)) {
            return Err(expr);
        }
        let result = match expr {
            Expr::Branch(c, y, n) => {
                let (Some(t), Some(a), Some(b)) =
                    (self.operand(&c), self.operand(&y), self.operand(&n))
                else {
                    return Err(Expr::Branch(c, y, n));
                };
                if t != Union::atom(Base::Bool) {
                    return Err(Expr::Branch(c, y, n));
                }
                (
                    a.join(b),
                    vec![
                        load(*c),
                        I::JumpUnless(4),
                        load(*y),
                        I::Jump(5),
                        load(*n),
                        I::Return,
                    ],
                )
            }
            Expr::Binary(op, x, y) => {
                let (input, output) = op.types();
                let domain = Union::atom(input).downward();
                // An Int opcode is final only for Int inputs. Wider tags
                // (including text) must go through resolve_precision.
                let fits = |e| self.operand(e).is_some_and(|u| u.subset(domain));
                if !fits(&x) || !fits(&y) {
                    return Err(Expr::Binary(op, x, y));
                }
                (
                    Union::atom(output),
                    vec![load(*x), load(*y), I::Op(op), I::Return],
                )
            }
            e => {
                let Some(ty) = self.operand(&e) else {
                    return Err(e);
                };
                (ty, vec![load(e), I::Return])
            }
        };
        self.0[i] = Slot::Fixed(result.0);
        Ok(result)
    }
}

fn load(expr: Expr) -> I {
    match expr {
        Expr::Literal(v) => I::Push(v),
        Expr::Read(i) => I::Capture(i - 1),
        _ => unreachable!("checked scalar operand"),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::recursive::branch::{Binding, Function, Links, Op, Value, specialize::Cache};

    // The incremental cache needs complete rows, so an empty cache gives
    // the full graph emitter without reusing any previous body.
    fn compare(bindings: Vec<Expr>, links: impl Fn() -> Links, valid: bool) {
        let slots: Vec<_> = (0..bindings.len()).map(Binding::Value).collect();
        let build = |cache| {
            let entry = Function {
                bindings: bindings.clone(),
                body: Expr::Literal(Value::Bit(false)),
            };
            super::super::compile(vec![entry], Some(&slots), None, links(), cache).map(|program| {
                (
                    program.signature(0),
                    serde_json::to_vec(program.image()).unwrap(),
                )
            })
        };
        let (old, mut next) = (Cache::default(), Cache::default());
        let full = build(Some((&old, &mut next)));
        assert_eq!(full.is_ok(), valid);
        assert_eq!(build(None), full);
    }

    fn num(n: i64) -> Expr {
        Expr::Literal(Value::Num(n.into()))
    }

    fn binary(op: Op, left: Expr, right: Expr) -> Expr {
        Expr::Binary(op, Box::new(left), Box::new(right))
    }

    #[test]
    fn initializer_images_preserve_branches_raw_tags_and_precision() {
        let text = || Expr::Literal(Value::Text("x".into()));
        let float = || Expr::Literal(Value::Float(0.5_f64.to_bits()));
        let flag = binary(Op::Less, num(1), num(2));
        use Expr::Read;
        compare(
            vec![
                flag,
                num(7),
                Read(2),
                Expr::Branch(Box::new(Read(1)), Box::new(Read(3)), Box::new(float())),
                binary(Op::Mul, Read(4), num(2)),
                binary(Op::Div, Read(3), num(2)),
                binary(Op::Add, Read(6), num(1)),
                binary(Op::Add, text(), text()),
                binary(Op::TextEq, Read(8), text()),
                Expr::Display(Box::new(Read(5))),
            ],
            Links::default,
            true,
        );
        compare(
            vec![num(1), binary(Op::Add, Read(1), text())],
            Links::default,
            false,
        );
        compare(
            vec![
                num(1),
                Expr::Branch(Box::new(Read(1)), Box::new(num(0)), Box::new(num(1))),
            ],
            Links::default,
            false,
        );
    }

    #[test]
    fn links_constrain_both_endpoints_and_their_readers() {
        for equal in [false, true] {
            let links = || {
                if equal {
                    Links {
                        equal: vec![(0, 1)],
                        ..Default::default()
                    }
                } else {
                    Links {
                        flow: vec![(0, 1)],
                        ..Default::default()
                    }
                }
            };
            let bindings = vec![num(1), Expr::Literal(Value::Bit(false)), Expr::Read(2)];
            compare(bindings.clone(), links, true);
            for slot in [1, 3] {
                let mut xs = bindings.clone();
                xs.push(binary(Op::Mul, Expr::Read(slot), num(2)));
                compare(xs, links, !equal && slot == 1);
            }
        }
    }
}
