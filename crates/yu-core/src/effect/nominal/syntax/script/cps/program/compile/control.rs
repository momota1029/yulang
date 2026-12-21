//! Delimiters from §3c. Even a return across functions or a loop exit
//! inside a callback passes through ordinary evidence selection.
use super::*;

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(super) enum Control {
    Return,
    Last,
    Next,
    Redo,
}

// These standard imports expose the same control operations. Definitions
// and effects of arbitrary imported modules cannot be skipped.
pub(super) fn standard(n: &Node) -> bool {
    let Ok(tree) = one(n, K::UseTree) else {
        return false;
    };
    let Ok([path, _]) = children(&tree, [K::UsePath, K::UseGlob]) else {
        return false;
    };
    let names = tokens(&path)
        .filter(|t| t.kind() == K::Identifier)
        .map(|t| t.text().to_owned())
        .collect::<Vec<_>>();
    names == ["std"]
        || names == ["std", "text", "parse"]
        || names == ["std", "control", "flow"]
        || names == ["std", "control", "nondet"]
        || names == ["std", "control", "junction"]
}

impl Compiler<'_> {
    pub(super) fn control_key(&mut self, key: Control) -> usize {
        if let Some(&id) = self.control.get(&key) {
            return id;
        }
        let parent = self.parent(if key == Control::Return {
            "sub"
        } else {
            "loop"
        });
        let i = self.p.parents.len();
        self.p.parents.push(parent);
        self.p.ports.push(Port::default());
        self.control.insert(key, i);
        i
    }

    pub(super) fn control_call(
        &mut self,
        name: &str,
        tails: &[Node],
        site: &Node,
        d: usize,
    ) -> Check<Src> {
        let dst = self.top;
        let arg = match tails {
            [] if name != "sub" => None,
            [t] if t.kind() == K::CallTail && acts::empty_call(t).is_ok() => None,
            [t] if matches!(name, "sub" | "return") => {
                let args = expr::arguments(t)?;
                let [x] = args.as_slice() else {
                    return Err(unsupported(t));
                };
                Some(x.clone())
            }
            _ => return Err(unsupported(site)),
        };
        if name == "sub" {
            let arg = arg.ok_or_else(|| unsupported(site))?;
            let table = self.p.handlers.len();
            self.p.handlers.push(Handler::default());
            self.emit(Instr::Enter(table, dst));
            let result = self.expr(&arg, d)?;
            self.emit(Instr::Leave(result));
            let pc = self.p.code.len();
            let operation = self.control_key(Control::Return);
            self.p.handlers[table] = Handler {
                owner: None,
                normal: pc,
                arms: vec![Arm {
                    operation,
                    pc,
                    keep: false,
                    transfer: None,
                }],
            };
            self.top = dst + 1;
            return Ok(Src::Local(dst));
        }
        let operation = self.control_key(match name {
            "return" => Control::Return,
            "last" => Control::Last,
            "next" => Control::Next,
            "redo" => Control::Redo,
            _ => return Err(unsupported(site)),
        });
        let x = if let Some(n) = arg {
            self.expr(&n, d)?
        } else {
            Src::Unit
        };
        Ok(self.produce(dst, Instr::Send(dst, operation, x)))
    }

    // Every site also has a complete resumable scalar loop.
    fn loop_entry(&mut self, kind: columns::Loop) {
        let pc = self.emit(Instr::Jump(self.p.code.len() + 1));
        self.loops.push((pc, kind));
    }

    pub(super) fn for_loop(&mut self, n: &Node, d: usize) -> Check<Src> {
        let parts = n.children().collect::<Vec<_>>();
        let [pat, iter, body] = parts.as_slice() else {
            return Err(unsupported(n));
        };
        if pat.kind() != K::Pattern
            || iter.kind() != K::ForIterable
            || tokens(n).any(|t| t.kind() == K::SigilIdentifier)
        {
            return Err(unsupported(n));
        }
        let dst = self.top;
        let seq = self.expr(&one(iter, K::OperatorChain)?, d + 1)?;
        let seq = self.place(dst, seq);
        let i = self.place(dst + 1, Src::Small(0));
        self.loop_entry(columns::Loop::For);
        let step = self.emit(Instr::Step(dst + 2, seq, i, 0));
        self.top = dst + 3;
        let old = self.bound.len();
        self.destructure(pat, Src::Local(dst + 2), d + 1)?;
        let table = self.p.handlers.len();
        self.p.handlers.push(Handler::default());
        let redo = self.emit(Instr::Enter(table, self.top));
        self.expr(body, d + 1)?;
        self.emit(Instr::Leave(Src::Unit));
        self.close(old);
        let next = self.emit(Instr::Binary(dst + 1, Arithmetic::Add, i, Src::Small(1)));
        self.emit(Instr::Jump(step));
        let last = self.p.code.len();
        self.patch(step);
        let arms = [
            (Control::Last, last),
            (Control::Next, next),
            (Control::Redo, redo),
        ]
        .into_iter()
        .map(|(key, pc)| Arm {
            operation: self.control_key(key),
            pc,
            keep: false,
            transfer: None,
        })
        .collect();
        self.p.handlers[table] = Handler {
            owner: None,
            normal: next,
            arms,
        };
        self.top = dst;
        Ok(Src::Unit)
    }
}

impl Compiler<'_> {
    pub(super) fn update(
        &mut self,
        name: &str,
        site: &Node,
        tails: &[Node],
        d: usize,
    ) -> Check<Src> {
        let dst = self.top;
        let r = self.read(name, site)?;
        let (assign, path) = tails.split_last().ok_or_else(|| unsupported(site))?;
        let mut steps = Vec::new();
        for part in path {
            steps.push(match part.kind() {
                K::FieldTail => PathItem::Key(identifier(part)?.into()),
                K::IndexTail => {
                    let i = self.expr(&one(&one(part, K::IndexItem)?, K::OperatorChain)?, d)?;
                    PathItem::Index(i)
                }
                _ => return Err(unsupported(part)),
            });
        }
        let val = self.expr(&one(assign, K::OperatorChain)?, d)?;
        let val = match self.facts.assignments.get(assign) {
            Some(Ok(Some(base))) => self.cast(val, Some(Shape::Number(*base))),
            Some(Err(())) => return Err(unsupported(assign)),
            _ => val,
        };
        let id = self.p.updates.len() as u32;
        self.p.updates.push(steps);
        self.emit(Instr::Store(r, val, id));
        self.top = dst;
        Ok(Src::Unit)
    }
}

// The accumulator and position are registers, so a callback can suspend
// after either application of a curried step. Each resumption restores
// its own prefix, including a partially constructed list.
impl Compiler<'_> {
    pub(super) fn traverse(
        &mut self,
        dst: u32,
        sequence: Src,
        method: &str,
        tails: &[Node],
        d: usize,
    ) -> Check<(Src, usize)> {
        let mapping = method == "map";
        let required = if mapping { 1 } else { 2 };
        let mut count = 0;
        let mut args = Vec::new();
        for tail in tails {
            args.extend(expr::arguments(tail)?);
            count += 1;
            if args.len() >= required {
                break;
            }
        }
        if args.len() != required {
            return Err(unsupported(&tails[0]));
        }
        let seq = self.place(dst, sequence);
        let acc = if mapping {
            self.build(dst + 1, Product::List(Vec::new()))
        } else {
            let x = self.expr(&args[0], d)?;
            self.place(dst + 1, x)
        };
        let fun = self.expr(&args[required - 1], d)?;
        let pos = self.top;
        let i = self.place(pos, Src::Small(0));
        self.loop_entry(columns::Loop::Apply {
            fun,
            acc: dst + 1,
            mapping,
        });
        let step = self.emit(Instr::Step(pos + 1, seq, i, 0));
        let x = Src::Local(pos + 1);
        self.top = pos + 2;
        if mapping {
            let v = self.call(self.top, fun, &[x]);
            self.emit(Instr::Push(dst + 1, v));
        } else {
            let v = if let Src::Function(id) = fun
                && self.p.functions[id as usize].arity == 2
            {
                self.call(self.top, fun, &[acc, x])
            } else {
                let f = self.call(self.top, fun, &[acc]);
                self.call(pos + 2, f, &[x])
            };
            self.emit(Instr::Replace(dst + 1, v));
        }
        self.emit(Instr::Binary(pos, Arithmetic::Add, i, Src::Small(1)));
        self.emit(Instr::Jump(step));
        self.patch(step);
        Ok((self.place(dst, acc), count))
    }
}
