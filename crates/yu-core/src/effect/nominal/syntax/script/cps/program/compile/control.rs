//! Delimiters from §3c. Even a return across functions or a loop exit
//! inside a callback passes through ordinary evidence selection.
use super::*;
use crate::effect::nominal::syntax::script::{control::compound, labels, single};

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

    fn bind_label(&mut self, name: &str) {
        let slot = self.produce(self.top, Instr::Label(self.top));
        self.bind(name, slot);
    }

    pub(super) fn label_call(
        &mut self,
        dst: u32,
        label: Src,
        name: &str,
        args: &[Node],
        site: &Node,
        d: usize,
    ) -> Check<Src> {
        let (op, x) = match (name, args) {
            ("last", []) => (Control::Last, Src::Unit),
            ("next", []) => (Control::Next, Src::Unit),
            ("redo", []) => (Control::Redo, Src::Unit),
            ("return", [tail]) => {
                let value = if acts::empty_call(tail).is_ok() {
                    Src::Unit
                } else {
                    let parts = expr::arguments(tail)?;
                    let [n] = parts.as_slice() else {
                        return Err(unsupported(site));
                    };
                    self.expr(n, d)?
                };
                (Control::Return, value)
            }
            _ => return Err(unsupported(site)),
        };
        let key = self.control_key(op);
        Ok(self.produce(dst, Instr::Addressed(dst, key, label, x)))
    }

    pub(super) fn control_call(
        &mut self,
        name: &str,
        tails: &[Node],
        site: &Node,
        d: usize,
    ) -> Check<Src> {
        let dst = self.top;
        if name == "sub" {
            if tails.is_empty() {
                return Err(unsupported(site));
            }
            let (binder, arg, used) = labels::receiver(tails)?;
            let table = self.p.handlers.len();
            self.p.handlers.push(Handler::default());
            self.emit(Instr::Enter(table, dst));
            let old = self.bound.len();
            if let Some(name) = binder {
                self.bind_label(&name);
            }
            let result = match arg {
                labels::Receiver::Body(node) => self.expr(&node, d)?,
                labels::Receiver::Curried(node) => self.lambda_from(&node, 1, d)?,
            };
            self.close(old);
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
                    shallow: None,
                }],
            };
            self.top = dst + 1;
            return self.tails(dst, Src::Local(dst), &tails[used..], d);
        }
        let arg = match tails {
            [] => None,
            [t] if t.kind() == K::CallTail && acts::empty_call(t).is_ok() => None,
            [t] => {
                let args = expr::arguments(t)?;
                let [x] = args.as_slice() else {
                    return Err(unsupported(t));
                };
                Some(x.clone())
            }
            _ => return Err(unsupported(site)),
        };
        let operation = self.control_key(match name {
            "return" => Control::Return,
            "last" => Control::Last,
            "next" => Control::Next,
            "redo" => Control::Redo,
            _ => return Err(unsupported(site)),
        });
        let x = if let Some(n) = &arg {
            self.expr(n, d)?
        } else {
            Src::Unit
        };
        if name != "return" && arg.is_some() {
            return Ok(self.produce(dst, Instr::Addressed(dst, operation, x, Src::Unit)));
        }
        Ok(self.produce(dst, Instr::Send(dst, operation, x)))
    }

    // Every site also has a complete resumable scalar loop.
    fn loop_entry(&mut self, kind: columns::Loop) {
        let pc = self.emit(Instr::Jump(self.p.code.len() + 1));
        self.loops.push((pc, kind));
    }

    pub(super) fn for_loop(&mut self, n: &Node, d: usize) -> Check<Src> {
        let parts = n.children().collect::<Vec<_>>();
        let (label, parts) = match parts.as_slice() {
            [label, rest @ ..] if label.kind() == K::ForLabel => (
                Some(labels::name(label).ok_or_else(|| unsupported(label))?),
                rest,
            ),
            parts => (None, parts),
        };
        let [pat, iter, body] = parts else {
            return Err(unsupported(n));
        };
        if pat.kind() != K::Pattern
            || iter.kind() != K::ForIterable
            || tokens(n).any(|t| t.kind() == K::SigilIdentifier)
        {
            return Err(unsupported(n));
        }
        let dst = self.top;
        let start = self.p.code.len();
        let bound = self.bound.len();
        let seq = self.expr(&one(iter, K::OperatorChain)?, d + 1)?;
        let old = self.bound.len();
        let (position, step) = if self.debug.is_none()
            && bound == old
            && seq == Src::Local(dst)
            && let Some((tuple, fields, width)) = self.literal_rows(start, dst, pat)
        {
            self.place(dst, Src::Small(0));
            let step = self.emit(Instr::StepFields(dst, fields, width, 0));
            self.top = dst + 1 + width;
            for (j, part) in tuple.children().enumerate() {
                self.destructure(&part, Src::Local(dst + 1 + j as u32), d + 3)?;
            }
            (dst, step)
        } else {
            let seq = self.place(dst, seq);
            let i = self.place(dst + 1, Src::Small(0));
            self.loop_entry(columns::Loop::For);
            let step = self.emit(Instr::Step(dst + 2, seq, i, 0));
            self.top = dst + 3;
            self.destructure(pat, Src::Local(dst + 2), d + 1)?;
            (dst + 1, step)
        };
        let table = self.p.handlers.len();
        self.p.handlers.push(Handler::default());
        let redo = self.emit(Instr::Enter(table, self.top));
        if let Some(name) = label {
            self.bind_label(&name);
        }
        self.expr(body, d + 1)?;
        self.emit(Instr::Leave(Src::Unit));
        self.close(old);
        let next = self.emit(Instr::Binary(
            position,
            Arithmetic::Add,
            Src::Local(position),
            Src::Small(1),
        ));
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
            shallow: None,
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

    // RegisterCalls.tuple_window. Only the tuple fields are bound. Reuse
    // their consecutive operands if the entire iterable is a straight-line
    // construction from literals, so no evaluation moves into the loop.
    fn literal_rows(&mut self, start: usize, dst: u32, pat: &Node) -> Option<(Node, Args, u32)> {
        let [rows @ .., Instr::Build(out, list)] = &self.p.code[start..] else {
            return None;
        };
        if *out != dst || rows.is_empty() || *list as usize + 1 != self.p.products.len() {
            return None;
        }
        let Product::List(items) = &self.p.products[*list as usize] else {
            return None;
        };
        let tuple = patterns::tuple_pattern(pat)?;
        let width = u32::try_from(tuple.children().count()).ok()?;
        if width == 0 || items.len() != rows.len() {
            return None;
        }
        let first_product = (*list as usize).checked_sub(rows.len())?;
        let count = u32::try_from(rows.len()).ok()?.checked_mul(width)?;
        let first = u32::try_from(self.p.operands.len())
            .ok()?
            .checked_sub(count)?;
        for (j, (op, item)) in rows.iter().zip(items).enumerate() {
            let Instr::Build(slot, id) = *op else {
                return None;
            };
            if slot != dst + j as u32
                || *item != (Src::Local(slot), false)
                || id as usize != first_product + j
            {
                return None;
            }
            let Product::Tuple(args) = self.p.products[id as usize] else {
                return None;
            };
            if args.count != width || args.first != first + j as u32 * width {
                return None;
            }
        }
        let fields = Args { first, count };
        if !fields
            .slice(&self.p)
            .iter()
            .all(|x| matches!(x, Src::Small(_) | Src::Const(_) | Src::Bit(_) | Src::Unit))
        {
            return None;
        }
        self.p.code.truncate(start);
        self.p.products.truncate(first_product);
        Some((tuple, fields, width))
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
        let left = if let Some((op, pos)) = compound(assign) {
            // Keep the reference and the evaluated path live through the RHS.
            let slot = self.top;
            let mut x = self.reference_read(slot, r, site)?;
            for step in &steps {
                x = match step {
                    PathItem::Key(key) => self.project(slot, x, Projection::Named(key.clone())),
                    PathItem::Index(i) => self.produce(slot, Instr::Index(slot, x, *i)),
                };
            }
            Some((
                slot,
                expr::arithmetic(op).ok_or_else(|| unsupported(assign))?,
                x,
                pos,
            ))
        } else {
            None
        };
        let first = self.top;
        let before_rhs = self.p.code.len();
        let rhs = self.expr(&single(assign)?, d)?;
        let val = match left {
            Some((slot, op, x, pos)) => self.emit_binary(slot, op, (x, rhs), assign, pos)?,
            None => rhs,
        };
        let val = match self.facts.assignments.get(assign) {
            Some(Ok(Some(base))) => self.cast(val, Some(Shape::Number(*base))),
            Some(Err(())) => return Err(unsupported(assign)),
            _ => val,
        };
        if self.facts.custom_writes.contains(assign) {
            self.reference_store(dst, r, val, steps)?;
            self.top = dst;
            return Ok(Src::Unit);
        }
        // Only the converted result of a whole-cell assignment escapes
        // the RHS. A temporary above the reference and its path is dead
        // at this conversion, even inside a loop or a handler.
        if steps.is_empty()
            && self.debug.is_none()
            && let Some(Instr::Cast(to, src, ty)) = self.p.code[before_rhs..].last_mut()
            && val == Src::Local(*to)
            && let Src::Local(i) = *src
            && i >= first
            && matches!(&self.p.conversions[*ty as usize], Shape::List(item) if matches!(item.as_ref(), Shape::Number(_)))
        {
            *src = Src::Take(i);
        }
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
            // RegisterCalls.move_accumulator. Step has produced an item;
            // this private slot will be replaced before the next read.
            let acc = Src::Take(dst + 1);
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
