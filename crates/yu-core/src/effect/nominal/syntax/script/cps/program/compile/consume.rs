//! Find last uses on straight-line paths ending in a return. The
//! transfer is conservative at every control and delimiter boundary.
//! It affects ownership of list storage, never source evaluation.
use super::*;
use rustc_hash::FxHashSet;

#[derive(Default)]
struct Live(FxHashSet<u32>);

impl Live {
    fn read(&mut self, x: Src) {
        if let Src::Local(i) = x {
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
        let op = p.code[pc];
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
