//! Product fields often select between two branches with one shared bit.
//! Only the first PC is changed. A jump or resumption into the middle
//! still executes the original suffix. See ScriptBatches.select_exact.
use super::{I, Program, Slot, Step, Value, choices::Choices, lists};
use crate::recursive::branch::{Base, Image};

#[derive(Clone)]
pub(crate) struct Selection {
    test: usize,
    first: usize,
    lists: bool,
    fields: Box<[[Source; 2]]>,
}

impl Program {
    /// Called only after step validation, on the general VM path. A
    /// relocated script and a public scalar keep their ordinary dispatch.
    pub(crate) fn group_selections(&self, steps: &mut [Step], private: impl Fn(usize) -> bool) {
        if self.relocation.is_some() {
            return;
        }
        let image = &self.executable.0;
        let mut fields = Vec::new();
        let mut pc = 0;
        while pc < steps.len() {
            let Some(head) = lane(image, &steps[pc], &private) else {
                pc += 1;
                continue;
            };
            fields.clear();
            fields.push([head.no, head.yes]);
            let mut end = pc + 1;
            while let Some(next) = steps.get(end).and_then(|s| lane(image, s, &private))
                && next.test == head.test
                && next.lists == head.lists
                && next.to == head.to + (end - pc)
            {
                fields.push([next.no, next.yes]);
                end += 1;
            }
            // Avoid a heap object for individual branches and small pairs.
            if end - pc >= 4 {
                steps[pc] = Step::Select(Box::new(Selection {
                    test: head.test,
                    first: head.to,
                    lists: head.lists,
                    fields: fields.as_slice().into(),
                }));
            }
            pc = end;
        }
    }
}

#[derive(Clone, Copy)]
enum Source {
    Cell(usize),
    // Index within this destination's body. Never copy an image literal
    // into the plan, even when it appears constant across executions.
    Literal(usize),
}

struct Lane {
    test: usize,
    to: usize,
    lists: bool,
    yes: Source,
    no: Source,
}

fn lane(image: &Image, step: &Step, private: &impl Fn(usize) -> bool) -> Option<Lane> {
    match *step {
        Step::Eval(to) if private(to) => {
            let body = image.bodies.get(image.public() + to)?;
            body.entries[Base::Bool as usize].as_ref()?;
            let [
                I::Capture(test),
                I::JumpUnless(4),
                yes,
                I::Jump(5),
                no,
                I::Return,
            ] = body.code.as_slice()
            else {
                return None;
            };
            let source = |op: &I, offset| match op {
                I::Capture(i) if *i < to => Some(Source::Cell(*i)),
                I::Push(_) => Some(Source::Literal(offset)),
                _ => None,
            };
            (*test < to).then_some(Lane {
                test: *test,
                to,
                lists: false,
                yes: source(yes, 2)?,
                no: source(no, 4)?,
            })
        }
        Step::List(ref inst) if inst.cast.is_none() => {
            let lists::Op::Select { test, yes, no } = inst.op else {
                return None;
            };
            (test < inst.to && yes < inst.to && no < inst.to).then_some(Lane {
                test,
                to: inst.to,
                lists: true,
                yes: Source::Cell(yes),
                no: Source::Cell(no),
            })
        }
        _ => None,
    }
}

impl Selection {
    #[cfg(test)]
    pub(crate) fn replay_scalar_width(&self) -> Option<usize> {
        (!self.lists).then_some(self.fields.len())
    }

    #[cfg(test)]
    pub(crate) fn replay_list_fields(&self) -> Option<(usize, usize, Vec<(usize, usize)>)> {
        if !self.lists {
            return None;
        }
        let fields = self
            .fields
            .iter()
            .map(|pair| match *pair {
                [Source::Cell(no), Source::Cell(yes)] => Some((no, yes)),
                _ => None,
            })
            .collect::<Option<_>>()?;
        Some((self.test, self.first, fields))
    }

    pub(super) fn execute(
        &self,
        image: &Image,
        cells: &mut [Slot],
        choices: &mut Choices,
    ) -> Option<usize> {
        let Value::Bit(b) = cells.get(self.test)?.atom()?.value else {
            return None;
        };
        let end = self.first + self.fields.len();
        let cells = cells.get_mut(..end)?;
        // No observations inside a group. Save each old destination once,
        // then read from the updated prefix in original instruction order.
        choices.before_writes(cells, self.first..end);
        for (to, pair) in (self.first..end).zip(&self.fields) {
            let (inputs, outputs) = cells.split_at_mut(to);
            let dst = &mut outputs[0];
            let value = match pair[b as usize] {
                Source::Cell(i) => match inputs.get(i)? {
                    Slot::List(xs) if self.lists => {
                        *dst = Slot::List(xs.clone());
                        continue;
                    }
                    Slot::Atom(x) if !self.lists && x.tag.is_none() => &x.value,
                    _ => return None,
                },
                Source::Literal(i) => {
                    let I::Push(v) = &image.bodies[image.public() + to].code[i] else {
                        return None;
                    };
                    v
                }
            };
            dst.copy_scalar(value);
        }
        Some(self.fields.len())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::recursive::branch::{Binding, Expr, Function};

    fn program(bit: bool) -> Program {
        let num = |i: i64| Expr::Literal(Value::Num(i.into()));
        let mut bindings = vec![Expr::Literal(Value::Bit(bit)), num(12)];
        for i in 2..8 {
            bindings.push(Expr::Branch(
                Box::new(Expr::Read(1)),
                Box::new(Expr::Read(i)),
                Box::new(num(-(i as i64))),
            ));
        }
        let slots = (0..bindings.len()).map(Binding::Value).collect::<Vec<_>>();
        Program::module(
            vec![Function {
                bindings,
                body: num(0),
            }],
            &slots,
        )
        .unwrap()
    }

    #[test]
    fn private_copies_keep_live_reads_publications_and_interior_entries() {
        for b in [false, true] {
            let code = program(b);
            for enter_middle in [false, true] {
                let mut steps = (0..8).map(Step::Eval).collect::<Vec<_>>();
                if enter_middle {
                    steps.insert(2, Step::Jump(4));
                }
                let mut grouped = steps.clone();
                code.group_selections(&mut grouped, |i| i != 6);
                let first = 2 + usize::from(enter_middle);
                assert!(matches!(grouped[first], Step::Select(_)));
                assert!(matches!(grouped[first + 1], Step::Eval(3)));
                let run = |ops: &[Step], depth| {
                    let mut events = vec![];
                    let end = code.run_script(
                        ops,
                        depth,
                        None,
                        None,
                        |_, _| None,
                        |i, v| {
                            if i? >= 6 {
                                events.push((i, v.clone()));
                            }
                            Some(())
                        },
                    );
                    (end, events)
                };
                for depth in [0, 1, 17] {
                    assert_eq!(run(&steps, depth), run(&grouped, depth));
                }
                assert_eq!(run(&grouped, 1).1.len(), 2);
            }
        }
    }

    #[test]
    fn list_fields_skip_the_dead_arm_and_keep_casts_separate() {
        let code = program(true);
        let mut steps = (3..8)
            .map(|to| {
                Step::List(Box::new(lists::Instruction {
                    to,
                    cast: (to == 7).then_some(Base::Rat),
                    op: lists::Op::Select {
                        test: 0,
                        yes: 1,
                        no: 2,
                    },
                }))
            })
            .collect::<Vec<_>>();
        code.group_selections(&mut steps, |_| false);
        let Step::Select(ref run) = steps[0] else {
            panic!()
        };
        assert!(matches!(steps[4], Step::List(_)));
        for b in [false, true] {
            let mut cells = vec![Slot::scalar(Value::Bit(b)); 8];
            cells[if b { 1 } else { 2 }] = Slot::List(lists::List::leaf(vec![Value::Bit(b)]));
            let mut choices = Choices::default();
            choices.offer(0..8, 3, 7, true, 8, Default::default());
            assert_eq!(run.execute(code.image(), &mut cells, &mut choices), Some(4));
            for field in &cells[3..7] {
                let Slot::List(xs) = field else { panic!() };
                assert_eq!(xs.slice(), &[Value::Bit(b)]);
            }
            choices.resolve(8, true, &mut cells);
            assert!(cells[3..7].iter().all(|x| x.atom().is_some()));
        }
    }
}
