//! Find last uses on straight-line paths ending in a return.
//! Only a direct forward jump to a known return suffix crosses a
//! control boundary. Delimiters and loop edges always stop the scan.
//! It affects ownership of list storage, never source evaluation.
use super::*;
use rustc_hash::FxHashSet;

#[derive(Default)]
struct Live(FxHashSet<u32>);

impl Live {
    fn read(&mut self, x: Src) {
        if let Src::Local(i) | Src::Take(i) | Src::Shot(i) = x {
            self.0.insert(i);
        }
    }

    fn take(&mut self, x: &mut Src) {
        if let Src::Local(i) = *x
            && i != 0
            && self.0.insert(i)
        {
            *x = Src::Take(i);
        }
    }
}

pub(super) fn mark(p: &mut Program) {
    use Instr::*;
    let mut live = Live::default();
    let mut known = false;
    for pc in (0..p.code.len()).rev() {
        // The first arm can jump over the other arm to a common
        // return. Read the actual operand of that suffix, even when
        // it is also the list being grown. The cast and jump stay in
        // the program and still run in order (TerminalRead.arm).
        let op = match p.code[pc] {
            jump @ Jump(to) if to > pc => {
                p.code.get(to..).and_then(return_input).map_or(jump, Return)
            }
            op => op,
        };
        if matches!(op, Return(_) | Call { tail: true, .. } | End) {
            known = true;
            live.0.clear();
        }
        if !known {
            continue;
        }
        match op {
            End => (),
            Return(x) | Write(x, _) => live.read(x),
            Call {
                dest,
                mut function,
                args,
                tail,
                edge,
            } => {
                // The result can reuse the slot holding a partial
                // application. Its next read refers to the new value.
                live.0.remove(&dest);
                let start = args.first as usize;
                let actuals = &mut p.operands[start..start + args.count as usize];
                for x in actuals.iter_mut().rev() {
                    // Consumption is left to right, so on repeated reads
                    // only the last occurrence can take the old value.
                    if !tail && matches!(*x, Src::Local(i) if i < dest) {
                        live.take(x);
                    } else {
                        live.read(*x);
                    }
                }
                // CallOperands.snapshot. A partial can itself hold the
                // only copy of an accumulator. Read the callee first at
                // execution time, hence last in this backward pass.
                // A raw shot is already strict. A tail resumption can
                // keep the arm alive behind a Join, so release that last
                // reader too. Never take a capture from a shared closure.
                let shot = matches!(function, Src::Shot(i) if i != 0 && !live.0.contains(&i));
                if shot || (!tail && matches!(function, Src::Local(_))) {
                    if let Src::Shot(i) = function {
                        function = Src::Local(i);
                    }
                    live.take(&mut function);
                    p.code[pc] = Call {
                        dest,
                        function,
                        args,
                        tail,
                        edge,
                    };
                } else {
                    live.read(function);
                }
            }
            Argument(dst, callee, mut x, true) => {
                // Only a ready argument is already a value. Keep
                // suspensions and their control flow as barriers.
                live.0.remove(&dst);
                live.read(callee);
                live.take(&mut x);
                p.code[pc] = Argument(dst, callee, x, true);
            }
            Primitive(_, _, args, _) | Closure(_, _, args) => {
                for &x in args.slice(p) {
                    live.read(x)
                }
            }
            Cast(dst, mut x @ Src::Local(_), ty)
                if matches!(p.conversions.get(ty as usize), Some(Shape::List(_))) =>
            {
                // A spread can cast its tail before the build. Moving
                // only the converted temporary still shares the deque
                // with the old input until this frame returns.
                live.take(&mut x);
                p.code[pc] = Cast(dst, x, ty);
            }
            Copy(_, x) | Not(_, x) | Format(_, x, _) | Cast(_, x, _) | Project(_, x, _) => {
                live.read(x)
            }
            Tag(_, _, x) => {
                if let Some(x) = x {
                    live.read(x)
                }
            }
            Binary(dst, Arithmetic::Add, mut x, mut y) => {
                // Either end may own the growing list. Both operands
                // must still see the input in an expression like xs + xs.
                if x == y {
                    live.read(x);
                } else {
                    live.take(&mut x);
                    live.take(&mut y);
                }
                p.code[pc] = Binary(dst, Arithmetic::Add, x, y);
            }
            Binary(_, _, x, y) | Index(_, x, y) => {
                live.read(x);
                live.read(y);
            }
            Build(_, id) => match &mut p.products[id as usize] {
                // Build can start with the last spread, even when
                // followed by single values. Every other source must
                // remain available, including aliases of this one.
                Product::List(items) => {
                    let spread = items.iter().rposition(|&(_, spread)| spread);
                    for (i, &(x, _)) in items.iter().enumerate() {
                        if Some(i) != spread {
                            live.read(x);
                        }
                    }
                    if let Some(i) = spread {
                        if items.len() > 1 {
                            live.take(&mut items[i].0);
                        } else {
                            live.read(items[i].0);
                        }
                    }
                }
                Product::Record(fields) => {
                    for (_, x) in fields {
                        live.read(*x)
                    }
                }
                Product::Text(args) | Product::Struct(_, args) | Product::Tuple(args) => {
                    let args = *args;
                    for &x in args.slice(p) {
                        live.read(x)
                    }
                }
            },
            _ => known = false,
        }
    }
}

// Explicit parameter and result annotations can introduce more than
// one conversion, with copies back into the branch result in between.
// Only follow a single data dependency (ReturnChain.one_input). Bound
// work per jump even when many arms converge on a long suffix.
fn return_input(code: &[Instr]) -> Option<Src> {
    use Instr::{Cast, Copy, Return};

    let (&first, rest) = code.split_first()?;
    let (mut slot, input) = match first {
        Return(x) => return Some(x),
        Cast(dst, x, _) | Copy(dst, x) => (dst, x),
        _ => return None,
    };
    for &op in rest.iter().take(8) {
        match op {
            Return(Src::Local(i)) if i == slot => return Some(input),
            Cast(dst, Src::Local(i) | Src::Take(i), _) | Copy(dst, Src::Local(i)) if i == slot => {
                slot = dst
            }
            _ => return None,
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;
    use Instr::{Binary, Build, Cast, Copy, Jump, Return, Unless};
    use Src::{Bit, Local, Shot, Take};

    #[test]
    fn a_partial_shares_its_result_slot_but_not_its_last_use() {
        let reads = |f, after| {
            let mut p = Program::default();
            p.operands.extend([Local(1), Local(2), Local(1), Local(5)]);
            p.code.extend([
                Instr::Call {
                    dest: 4,
                    function: f,
                    args: Args { first: 0, count: 4 },
                    tail: false,
                    edge: Edge::Ordinary,
                },
                after,
            ]);
            mark(&mut p);
            let Instr::Call { function, .. } = p.code[0] else {
                unreachable!()
            };
            (function, p.operands)
        };
        assert_eq!(
            reads(Local(4), Return(Local(4))),
            (Take(4), vec![Local(1), Take(2), Take(1), Local(5)])
        );
        assert_eq!(
            reads(Local(2), Return(Local(1))),
            (Local(2), vec![Local(1), Take(2), Local(1), Local(5)])
        );
        assert_eq!(
            reads(Local(2), Jump(0)),
            (Local(2), vec![Local(1), Local(2), Local(1), Local(5)])
        );
    }

    #[test]
    fn taking_a_callee_requires_the_actual_and_the_suffix_to_release_it() {
        let callee = |tail, actual, after| {
            let mut p = Program::default();
            p.operands.push(actual);
            p.code.extend([
                Instr::Call {
                    dest: 4,
                    function: Shot(2),
                    args: Args { first: 0, count: 1 },
                    tail,
                    edge: Edge::Ordinary,
                },
                after,
            ]);
            mark(&mut p);
            let Instr::Call { function, .. } = p.code[0] else {
                unreachable!()
            };
            function
        };
        for tail in [true, false] {
            assert_eq!(callee(tail, Shot(2), Return(Local(4))), Shot(2));
            assert_eq!(callee(tail, Local(1), Return(Local(4))), Take(2));
        }
        assert_eq!(callee(false, Local(1), Return(Shot(2))), Shot(2));
        assert_eq!(callee(false, Local(1), Jump(0)), Shot(2));
    }

    fn operands(end: &[Instr]) -> (Src, Src) {
        let mut p = Program::default();
        p.code.extend([
            Unless(Bit(true), 3),
            Binary(3, Arithmetic::Add, Local(1), Local(2)),
            Jump(4),
            Return(Local(1)),
        ]);
        p.code.extend_from_slice(end);
        mark(&mut p);
        let Binary(_, _, x, y) = p.code[1] else {
            unreachable!()
        };
        assert!(matches!(p.code[2], Jump(4)));
        (x, y)
    }

    #[test]
    fn only_the_taken_arm_and_its_return_operand_are_live() {
        assert_eq!(operands(&[Return(Local(3))]), (Take(1), Take(2)));
        assert_eq!(operands(&[Return(Local(1))]), (Local(1), Take(2)));
        for input in [Local(2), Take(2), Shot(2)] {
            assert_eq!(
                operands(&[Cast(4, input, 0), Return(Local(4))]),
                (Take(1), Local(2))
            );
        }
    }

    #[test]
    fn a_chain_must_forward_only_the_previous_result() {
        let end = |start, later| {
            [
                Cast(4, start, 0),
                Copy(3, Local(4)),
                Cast(4, later, 1),
                Return(Local(4)),
            ]
        };
        assert_eq!(operands(&end(Local(3), Local(3))), (Take(1), Take(2)));
        assert_eq!(operands(&end(Local(1), Local(3))), (Local(1), Take(2)));
        assert_eq!(operands(&end(Local(3), Local(2))), (Local(1), Local(2)));
        let mut long = vec![Copy(3, Local(3)); 9];
        long.push(Return(Local(3)));
        assert_eq!(operands(&long), (Local(1), Local(2)));
    }

    #[test]
    fn only_move_a_list_cast_input_when_no_later_operand_reads_it() {
        let cast = |out| {
            let mut p = Program::default();
            p.conversions
                .push(Shape::List(Arc::new(Shape::Number(Base::Float))));
            p.code.extend([Cast(2, Local(1), 0), Return(out)]);
            mark(&mut p);
            let Cast(_, input, _) = p.code[0] else {
                unreachable!()
            };
            input
        };
        assert_eq!(cast(Local(2)), Take(1));
        assert_eq!(cast(Local(1)), Local(1));
        assert_eq!(cast(Take(1)), Local(1));
    }

    #[test]
    fn taking_the_last_spread_preserves_all_other_sources() {
        let take = |a, b, ret| {
            let mut p = Program::default();
            p.products
                .push(Product::List(vec![(a, true), (Local(2), true), (b, false)]));
            p.code.extend([Build(4, 0), Return(ret)]);
            mark(&mut p);
            let Product::List(xs) = &p.products[0] else {
                unreachable!()
            };
            xs[1].0
        };
        assert_eq!(take(Local(1), Local(3), Local(4)), Take(2));
        assert_eq!(take(Local(2), Local(3), Local(4)), Local(2));
        assert_eq!(take(Local(1), Local(2), Local(4)), Local(2));
        assert_eq!(take(Local(1), Local(3), Local(2)), Local(2));
    }

    #[test]
    fn indirect_or_mismatched_exits_are_barriers() {
        let both = (Local(1), Local(2));
        assert_eq!(operands(&[Cast(4, Local(1), 0), Return(Local(2))]), both);
        assert_eq!(operands(&[Jump(0)]), both);
        assert_eq!(operands(&[Unless(Bit(true), 0), Return(Local(3))]), both);
    }
}
