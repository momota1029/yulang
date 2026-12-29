//! A loop can store its previous list as an element. The packet
//! schema then has a back edge, but each value is a finite tree of
//! immutable snapshots. Emit one dispatch for its nodes. Keep pending
//! siblings on the VM's ordinary captured-slot stack, never on the
//! compiler's call stack.
use super::*;
use crate::recursive::branch::handlers::Source;
use product::{Rendering, append, text};
use recipes::ProductSource;

// All pending sibling loops use the same contiguous register range.
// A frame's tag selects the code that will consume its child's result.
struct Walk {
    current: usize,
    stack: usize,
    prefix: Option<usize>,
    children: usize,
    end: usize,
    index: usize,
    output: Option<usize>,
    head: usize,
    returns: Vec<(usize, usize)>,
}

#[derive(Clone, Copy)]
enum Visit {
    Render {
        mode: Rendering,
        out: usize,
        space: usize,
    },
    Copy {
        target: usize,
        result: usize,
    },
}

impl Driver<'_> {
    pub(in super::super::super) fn render_choice(
        &mut self,
        from: usize,
        site: &Node,
        mode: Rendering,
    ) -> Check<Expr> {
        if !self.has_item_children(from, site)? {
            let shown = self.dispatch(from, site, |d, v| {
                let e = d.render(&v, site, mode)?;
                Ok(d.store(Base::Str, e))
            })?;
            return shown.require(Base::Str, site);
        }
        self.render_item_tree(from, site, mode).map(|(out, _)| out)
    }

    pub(in super::super) fn render_item_tree(
        &mut self,
        from: usize,
        site: &Node,
        mode: Rendering,
    ) -> Check<(Expr, Expr)> {
        let out = self.slot(text(""));
        let space = self.slot(Expr::Literal(Value::Bit(false)));
        self.walk_item(from, site, Visit::Render { mode, out, space })?;
        Ok((Expr::Read(out + 1), Expr::Read(space + 1)))
    }

    pub(super) fn repack_item(&mut self, target: usize, from: usize, site: &Node) -> Check<usize> {
        let result = self.opaque(Kind::Closure);
        let visit = Visit::Copy { target, result };
        if !self.has_item_children(from, site)? {
            self.dispatch_tagged(from, site, |d, tag, item| {
                // A slice can select an old packet from this very
                // table. Preserve it directly. Re-encoding the empty
                // seed's scalar stand-in would report a fresh writer
                // in the isolated pass even for a self-copy.
                if d.effects
                    .item_owners
                    .get(&tag)
                    .is_some_and(|&(owner, _)| owner == target)
                    && !matches!(item, Data::Symbol(_, None))
                {
                    d.steps.push(Step::Set { to: result, from });
                } else {
                    d.visit_leaf(visit, item, site)?;
                }
                Ok(Data::unit())
            })?;
        } else {
            self.walk_item(from, site, visit)?;
        }
        Ok(result)
    }

    pub(in super::super) fn has_item_children(&self, from: usize, site: &Node) -> Check<bool> {
        let arms = self
            .effects
            .closures
            .get(&self.effects.origin(from))
            .ok_or_else(|| unsupported(site))?;
        Ok(arms.iter().any(|arm| self.item_children(arm.tag).is_some()))
    }

    fn visit_leaf(&mut self, visit: Visit, item: Data, site: &Node) -> Check<()> {
        match visit {
            Visit::Render { mode, out, space } => {
                let (value, edge) =
                    self.render_constructor(&item, site, mode, &mut Vec::new(), true)?;
                self.append_item(out, value);
                let from = self.slot(edge.ok_or_else(|| mismatch(site))?);
                self.steps.push(Step::Set { to: space, from });
            }
            Visit::Copy { target, result } => {
                let from = self
                    .make_loop_item(target, &item, site)?
                    .ok_or_else(|| unsupported(site))?;
                self.steps.push(Step::Set { to: result, from });
            }
        }
        Ok(())
    }

    fn append_item(&mut self, out: usize, value: Expr) {
        let from = self.slot(append(Expr::Read(out + 1), value));
        self.steps.push(Step::Set { to: out, from });
    }

    fn walk_item(&mut self, from: usize, site: &Node, visit: Visit) -> Check<()> {
        let current = self.copy_closure(from, site)?;
        self.steps.push(Step::Set { to: current, from });
        let zero = Expr::Literal(Value::Num(0.into()));
        let stack = self.opaque(Kind::Closure);
        self.emit_control(Control::Closing(Closing::Pack {
            layout: Vec::new(),
            to: stack,
        }));
        let mut walk = Walk {
            current,
            stack,
            // Opening a unary frame restores the stack and the text
            // already emitted by its parent into two adjacent slots.
            prefix: matches!(visit, Visit::Render { .. }).then(|| self.slot(text(""))),
            children: self.opaque(Kind::Closure),
            end: self.transfer_cell(zero.clone()),
            index: self.transfer_cell(zero),
            output: matches!(visit, Visit::Copy { .. }).then(|| self.opaque(Kind::Closure)),
            head: self.steps.len(),
            returns: Vec::new(),
        };

        let display = matches!(
            visit,
            Visit::Render {
                mode: Rendering::Display,
                ..
            }
        );
        self.dispatch_tagged(current, site, |d, tag, item| {
            match d.item_children(tag).cloned() {
                // The ordinary renderer switches record fields and
                // constructor arguments to Argument mode exactly once.
                Some(ChildLayout::Record(_) | ChildLayout::Just) if display => {
                    d.visit_leaf(visit, item, site)?
                }
                Some(ChildLayout::Just) => d.walk_just(&mut walk, item, visit, site)?,
                Some(shape) => d.walk_children(&mut walk, shape, item, visit, site)?,
                None => d.visit_leaf(visit, item, site)?,
            }
            Ok(Data::unit())
        })?;

        // Only a matching Open pops the parent. The initial empty
        // packet matches no return site and terminates the walk.
        for (tag, resume) in walk.returns {
            let hit = self.transfer_cell(Expr::Literal(Value::Bit(false)));
            self.emit_control(Control::Closing(Closing::Open {
                from: stack,
                tag,
                other: Vec::new(),
                first: stack,
                hit: Some(hit),
            }));
            let miss = self.unless(Data::Scalar(Base::Bool, Expr::Read(hit + 1)), site)?;
            self.steps.push(Step::Jump(resume));
            self.patch(miss);
        }
        Ok(())
    }

    // NestedColumns.unary_frames, unary_spaces. Save the parent's
    // prefix, then resume once with the child's own outer-space bit.
    fn walk_just(&mut self, walk: &mut Walk, item: Data, visit: Visit, site: &Node) -> Check<()> {
        let Data::Symbol(tag, Some(arg)) = item else {
            return Err(mismatch(site));
        };
        let Data::Choice(from) = *arg else {
            return Err(mismatch(site));
        };
        let mut layout = vec![Source::Cell(walk.stack)];
        if let Visit::Render { out, .. } = visit {
            layout.push(Source::Cell(out));
        }
        let frame = self.steps.len();
        self.emit_control(Control::Closing(Closing::Pack {
            layout,
            to: walk.stack,
        }));
        if let Visit::Render { out, .. } = visit {
            let empty = self.slot(text(""));
            self.steps.push(Step::Set {
                to: out,
                from: empty,
            });
        }
        self.steps.push(Step::Set {
            to: walk.current,
            from,
        });
        self.steps.push(Step::Jump(walk.head));
        walk.returns.push((frame, self.steps.len()));
        match visit {
            Visit::Render { mode, out, space } => {
                let (value, edge) =
                    self.wrap_item(&tag, Expr::Read(out + 1), Expr::Read(space + 1), mode, site)?;
                let shown = self.slot(append(Expr::Read(walk.prefix.unwrap() + 1), value));
                self.steps.push(Step::Set {
                    to: out,
                    from: shown,
                });
                let from = self.slot(edge);
                self.steps.push(Step::Set { to: space, from });
            }
            Visit::Copy { target, result } => {
                self.pack_product_items(
                    target,
                    ChildLayout::Just,
                    ProductSource::Fields(&[result]),
                    result,
                    site,
                )?;
            }
        }
        Ok(())
    }

    fn walk_children(
        &mut self,
        walk: &mut Walk,
        shape: ChildLayout,
        item: Data,
        visit: Visit,
        site: &Node,
    ) -> Check<()> {
        let number = |n: usize| Expr::Literal(Value::Num(n.into()));
        // A product packet consists entirely of children in capture
        // order. A list packet holds a separate array and its length.
        let (array, size, left, right) = match &shape {
            ChildLayout::Just => unreachable!("unary frame"),
            ChildLayout::List => {
                let Data::Segments(parts) = item else {
                    return Err(mismatch(site));
                };
                let (array, size, _) = location(&parts, site)?;
                (array, size, "[", "]")
            }
            ChildLayout::Tuple(n) => (
                walk.current,
                self.slot(number(*n)),
                "(",
                if *n == 1 { ",)" } else { ")" },
            ),
            ChildLayout::Record(names) => (walk.current, self.slot(number(names.len())), "{", "}"),
        };
        self.steps.push(Step::Set {
            to: walk.children,
            from: array,
        });
        self.steps.push(Step::Set {
            to: walk.end,
            from: size,
        });
        let zero = self.slot(number(0));
        self.steps.push(Step::Set {
            to: walk.index,
            from: zero,
        });
        if let Some(to) = walk.output {
            self.emit_control(Control::Closing(Closing::EmptyItems { to }));
        }
        let mut labels = None;
        if let Visit::Render { out, .. } = visit {
            self.append_item(out, text(left));
            if let ChildLayout::Record(keys) = &shape {
                let names = keys
                    .iter()
                    .map(|key| Data::Scalar(Base::Str, text(&format!("{key}: "))))
                    .collect();
                labels = Some(self.pack(names, site)?);
            }
        }

        let next = self.steps.len();
        let position = Expr::Read(walk.index + 1);
        let more = Expr::Binary(
            Op::Less,
            Box::new(position.clone()),
            Box::new(Expr::Read(walk.end + 1)),
        );
        let close = self.unless(Data::Scalar(Base::Bool, more), site)?;
        if let Visit::Render { out, .. } = visit {
            let previous = Expr::Binary(Op::Less, Box::new(number(0)), Box::new(position.clone()));
            let first = self.unless(Data::Scalar(Base::Bool, previous), site)?;
            self.append_item(out, text(", "));
            self.patch(first);
            if let Some(names) = labels {
                let label = self
                    .list_step(names, position.clone())
                    .require(Base::Str, site)?;
                self.append_item(out, label);
            }
        }
        self.emit_control(Control::Closing(Closing::Index {
            array: walk.children,
            index: walk.index,
            to: walk.current,
        }));
        let tag = self.steps.len();
        let layout = (walk.stack..=walk.output.unwrap_or(walk.index))
            .map(Source::Cell)
            .collect();
        self.emit_control(Control::Closing(Closing::Pack {
            layout,
            to: walk.stack,
        }));
        self.steps.push(Step::Jump(walk.head));
        walk.returns.push((tag, self.steps.len()));

        if let Visit::Copy { result, .. } = visit {
            self.emit_control(Control::Closing(Closing::StoreItem {
                array: walk.output.unwrap(),
                index: None,
                from: result,
            }));
        }
        let from = self.slot(flow::increment(position));
        self.steps.push(Step::Set {
            to: walk.index,
            from,
        });
        self.steps.push(Step::Jump(next));
        self.patch(close);

        match visit {
            Visit::Render { out, space, .. } => {
                self.append_item(out, text(right));
                let from = self.slot(Expr::Literal(Value::Bit(false)));
                self.steps.push(Step::Set { to: space, from });
            }
            Visit::Copy { target, result } => {
                let array = walk.output.unwrap();
                if shape == ChildLayout::List {
                    self.pack_items(target, array, walk.end, result, site)?;
                } else {
                    self.pack_product_items(
                        target,
                        shape,
                        ProductSource::Array(array),
                        result,
                        site,
                    )?;
                }
            }
        }
        Ok(())
    }
}
