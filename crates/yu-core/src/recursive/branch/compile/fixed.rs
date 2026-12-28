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

    // ClosedInitializers.select_masks. The fallback participates even if
    // a constant test would make it dynamically unreachable.
    fn selection(&self, arms: &[(Expr, Expr)], fallback: &Expr) -> Option<Union> {
        let mut result = self.operand(fallback)?;
        for (test, body) in arms {
            if self.operand(test)? != Union::atom(Base::Bool) {
                return None;
            }
            result = result.join(self.operand(body)?);
        }
        Some(result)
    }

    // Restrict the check to immediate operands. A nested tree is still
    // visited only by the ordinary emitter, including its precision pass.
    pub fn lower(&mut self, i: usize, expr: Expr) -> Result<(Union, Vec<I>), Expr> {
        if !matches!(self.0.get(i), Some(Slot::Open)) {
            return Err(expr);
        }
        let result = match expr {
            Expr::Display(x) if self.operand(&x).is_some() => (
                Union::atom(Base::Str),
                vec![load(*x), I::Display, I::Return],
            ),
            Expr::Format(spec, x)
                if self
                    .operand(&x)
                    .is_some_and(|ty| !spec.integer() || ty == Union::atom(Base::Int)) =>
            {
                (
                    Union::atom(Base::Str),
                    vec![load(*x), I::Format(spec), I::Return],
                )
            }
            Expr::Ascribe(ty, x)
                if self
                    .operand(&x)
                    .is_some_and(|lower| lower.subset(ty.downward())) =>
            {
                // Match Frame::annotate, including the raw result mask
                // declared by the author, even when it admits more tags.
                let code = match ty.widening() {
                    Some(to) => vec![load(*x), I::Cast(to), I::Return],
                    None => vec![load(*x), I::Return],
                };
                (ty, code)
            }
            Expr::Index(span, key)
                if span.count == 0 && self.operand(&key) == Some(Union::atom(Base::Int)) =>
            {
                // There is no element constraint. Retain the index operation
                // and its runtime error if this initializer is evaluated.
                (Union::NEVER, vec![load(*key), I::Index(span), I::Return])
            }
            Expr::Select(arms, fallback) => {
                let Some(lower) = self.selection(&arms, &fallback) else {
                    return Err(Expr::Select(arms, fallback));
                };
                // All operands are single loads. Every successful arm skips
                // the remaining tests and the final load.
                let end = arms.len() * 4 + 1;
                let mut code = Vec::with_capacity(end + 1);
                for (test, body) in arms {
                    let next = code.len() + 4;
                    code.extend([load(test), I::JumpUnless(next), load(body), I::Jump(end)]);
                }
                code.extend([load(*fallback), I::Return]);
                (lower, code)
            }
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
        #[cfg(feature = "syntax")]
        {
            use crate::recursive::branch::{Program, module_error};
            let entry = Function {
                bindings,
                body: Expr::Literal(Value::Bit(false)),
            };
            let image = Program::closed(vec![entry], &slots, links(), None).map(|program| {
                (
                    program.signature(0),
                    serde_json::to_vec(program.image()).unwrap(),
                )
            });
            assert_eq!(image, full.map_err(|d| module_error(d, 1)));
        }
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
    fn numeric_floors_agree_in_the_full_and_direct_emitters() {
        let shared = |op, a, b| Expr::Numeric(op, Base::Rat, Box::new(a), Box::new(b));
        let at = |ty, v| Expr::Ascribe(Union::atom(ty), Box::new(v));
        use Expr::Read;
        compare(
            vec![
                num(7),
                shared(Op::Add, Read(1), Read(1)),
                at(Base::Int, Read(1)),
                at(Base::Rat, Read(2)),
                shared(Op::Less, Read(1), Read(2)),
                at(Base::Bool, Read(5)),
                shared(Op::Mul, Read(2), Expr::Literal(Value::float(1.0))),
                at(Base::Float, Read(7)),
            ],
            Links::default,
            true,
        );
        for (x, upper) in [
            (num(2), Base::Int),
            (Expr::Literal(Value::float(2.0)), Base::Rat),
        ] {
            compare(
                vec![shared(Op::Add, x, num(1)), at(upper, Read(1))],
                Links::default,
                false,
            );
        }
        let text = || Expr::Literal(Value::Text("a".into()));
        compare(vec![shared(Op::Add, text(), text())], Links::default, false);
    }

    #[test]
    fn unary_initializers_preserve_domains_masks_and_conversions() {
        use crate::recursive::branch::format::{Format, Kind};
        let hex = |x| {
            Expr::Format(
                Box::new(Format {
                    kind: Kind::Upper,
                    alternate: true,
                    width: 9,
                    ..Default::default()
                }),
                Box::new(x),
            )
        };
        let cast = |ty, x| Expr::Ascribe(ty, Box::new(x));
        let display = |x| Expr::Display(Box::new(x));
        let rat = Union::atom(Base::Rat);
        let float = Union::atom(Base::Float);
        let int = Union::atom(Base::Int);
        let text = Union::atom(Base::Str);
        let cells = vec![
            num(42),
            hex(Expr::Read(1)),
            cast(rat, Expr::Read(1)),
            cast(float, Expr::Read(3)),
            display(Expr::Read(4)),
            cast(int.join(text), Expr::Read(1)),
            display(Expr::Read(6)),
        ];
        let mut fixed = Fixed::new(cells.len(), &Links::default());
        for (i, (expr, want)) in cells
            .iter()
            .zip([int, text, rat, float, text, int.join(text), text])
            .enumerate()
        {
            assert_eq!(fixed.lower(i, expr.clone()).unwrap().0, want);
        }
        compare(cells, Links::default, true);
        compare(vec![cast(text, num(1))], Links::default, false);
        compare(
            vec![hex(Expr::Literal(Value::Bit(true)))],
            Links::default,
            false,
        );
        compare(vec![display(Expr::Read(2))], Links::default, false);
        // A nested expression must still go through the graph emitter.
        compare(
            vec![display(binary(Op::Div, num(3), num(2)))],
            Links::default,
            true,
        );
    }

    #[test]
    fn closed_selections_and_empty_ranges_have_the_full_image_and_masks() {
        use crate::recursive::branch::ListSpan;
        use Expr::{Read, Select};
        let empty = |index| Expr::Index(ListSpan { start: 0, count: 0 }, Box::new(index));
        let bit = |b| Expr::Literal(Value::Bit(b));
        let value = Select(
            vec![(bit(false), Read(1)), (Read(2), Read(3))],
            Box::new(Expr::Literal(Value::float(0.5))),
        );
        let cells = vec![
            empty(num(0)),
            bit(true),
            num(7),
            value,
            Select(vec![], Box::new(Read(4))),
            Read(5),
        ];
        let mut closed = Fixed::new(cells.len(), &Links::default());
        for (i, expr) in cells.iter().cloned().enumerate() {
            assert!(closed.lower(i, expr).is_ok());
        }
        assert_eq!(closed.get(0), Some(Union::NEVER));
        assert_eq!(
            closed.get(5),
            Some(Union::atom(Base::Int).join(Union::atom(Base::Float)))
        );
        compare(cells, Links::default, true);
        compare(vec![empty(bit(false))], Links::default, false);
        compare(
            vec![Select(
                vec![(bit(true), num(1)), (num(0), num(2))],
                Box::new(num(3)),
            )],
            Links::default,
            false,
        );
        compare(
            vec![Select(vec![(bit(true), num(1))], Box::new(Read(2)))],
            Links::default,
            false,
        );
    }

    #[test]
    fn private_capture_edges_keep_reader_bounds_and_precision_local() {
        use Expr::{Ascribe, Literal, Read};
        let real = || Literal(Value::float(0.25));
        let text = || Literal(Value::Text("x".into()));
        let producer = || binary(Op::Div, num(9), num(4));
        // Giving a reader a second source must not widen its producer.
        for equal in [true, false] {
            compare(
                vec![
                    num(4),
                    Read(1),
                    real(),
                    binary(Op::Add, Read(2), num(1)),
                    Ascribe(Union::atom(Base::Int), Box::new(Read(1))),
                ],
                || Links {
                    equal: if equal { vec![(1, 2)] } else { vec![] },
                    flow: vec![(2, 1)],
                },
                true,
            );
        }
        for op in [
            Op::Add,
            Op::Sub,
            Op::Mul,
            Op::Div,
            Op::Less,
            Op::Eq,
            Op::Greater,
        ] {
            for seed in [num(1), producer(), real()] {
                compare(
                    vec![
                        num(8),
                        Read(1),
                        seed,
                        binary(op, Read(1), Read(2)),
                        binary(Op::Add, Read(3), num(0)),
                    ],
                    || Links {
                        equal: vec![(1, 2)],
                        flow: vec![(1, 0)],
                    },
                    true,
                );
            }
            compare(
                vec![text(), Read(1), binary(op, Read(2), text())],
                || Links {
                    equal: vec![(0, 1)],
                    flow: vec![],
                },
                matches!(op, Op::Add | Op::Eq | Op::Less | Op::Greater),
            );
        }
        let bottom = Expr::Abort(Box::new(text()));
        compare(
            vec![
                bottom,
                Read(1),
                Expr::Branch(
                    Box::new(Literal(Value::Bit(false))),
                    Box::new(Read(2)),
                    Box::new(producer()),
                ),
            ],
            Links::default,
            true,
        );
    }

    #[test]
    fn private_reads_retain_demands_and_isolate_the_first_linked_alias() {
        use Expr::{Ascribe, Literal, Read, Select};
        let integer = Union::atom(Base::Int);
        let mut bindings = vec![
            binary(Op::Div, num(3), num(2)),
            Read(1),
            Read(2),
            Read(3),
            Literal(Value::float(2.0)),
            binary(Op::Add, Read(3), Read(4)),
            Select(
                vec![(Literal(Value::Bit(false)), Read(4))],
                Box::new(Read(3)),
            ),
        ];
        let links = || Links {
            equal: vec![],
            flow: vec![(4, 3)],
        };
        compare(bindings.clone(), links, true);
        bindings.push(Ascribe(integer, Box::new(Read(3))));
        compare(bindings, links, false);
    }

    #[test]
    fn initializer_dependencies_decline_open_inputs_and_calls() {
        use super::super::independent;
        use crate::recursive::branch::ListSpan;
        use Expr::*;
        assert!(independent(&Read(3), 3));
        for x in [
            Read(0),
            Read(4),
            Capture(0),
            Call(0, Box::new(Read(3))),
            Index(ListSpan { start: 1, count: 2 }, Box::new(num(0))),
        ] {
            let branch = Select(
                vec![(Literal(Value::Bit(false)), Display(Box::new(x)))],
                Box::new(num(1)),
            );
            assert!(!independent(&branch, 3));
        }
    }

    #[test]
    fn a_linked_alias_can_supply_the_missing_branch_head() {
        use Expr::{Branch, Literal, Read};
        let text = || Literal(Value::Text("x".into()));
        for equal in [true, false] {
            let links = || {
                if equal {
                    Links {
                        equal: vec![(2, 0)],
                        ..Default::default()
                    }
                } else {
                    Links {
                        flow: vec![(0, 2)],
                        ..Default::default()
                    }
                }
            };
            let cells = vec![
                num(1),
                Expr::Abort(Box::new(text())),
                Read(2),
                Branch(
                    Box::new(Literal(Value::Bit(false))),
                    Box::new(Read(3)),
                    Box::new(text()),
                ),
            ];
            compare(cells.clone(), links, true);
            // The head and raw mask of the third slot include the incoming
            // integer even though its initializer alone would be bottom.
            let mut checked = cells;
            checked.push(Expr::Ascribe(Union::atom(Base::Str), Box::new(Read(4))));
            compare(checked, links, false);
        }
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
