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
            jump @ Jump(to) if to > pc => match p.code.get(to..) {
                Some([Return(x), ..]) => Return(*x),
                Some([Cast(dst, x, _), Return(Src::Local(out)), ..]) if dst == out => Return(*x),
                _ => jump,
            },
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
            Call { function, args, .. } => {
                live.read(function);
                for &x in args.slice(p) {
                    live.read(x)
                }
            }
            Primitive(_, _, args, _) | Closure(_, _, args) => {
                for &x in args.slice(p) {
                    live.read(x)
                }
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
                // Build takes the tail first, so the other operands
                // must remain readable even when used more than once.
                Product::List(items) => {
                    if let Some(((tail, spread), prefix)) = items.split_last_mut() {
                        for &(x, _) in prefix.iter() {
                            live.read(x);
                        }
                        if *spread && !prefix.is_empty() {
                            live.take(tail)
                        } else {
                            live.read(*tail)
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

#[cfg(test)]
mod tests {
    use super::*;
    use Instr::{Binary, Cast, Jump, Return, Unless};
    use Src::{Bit, Local, Shot, Take};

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
    fn indirect_or_mismatched_exits_are_barriers() {
        let both = (Local(1), Local(2));
        assert_eq!(operands(&[Cast(4, Local(1), 0), Return(Local(2))]), both);
        assert_eq!(operands(&[Jump(0)]), both);
        assert_eq!(operands(&[Unless(Bit(true), 0), Return(Local(3))]), both);
    }
}
