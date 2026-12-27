//! A loop can store its previous list as an element. The packet
//! schema then has a back edge, but each value is a finite tree of
//! immutable snapshots. Emit one dispatch for its nodes. Keep pending
//! siblings on the VM's ordinary captured-slot stack, never on the
//! compiler's call stack.
use super::*;
use crate::recursive::branch::handlers::Source;
use product::{Rendering, append, text};

enum Visit {
    Render { mode: Rendering, out: usize },
    Copy { target: usize, result: usize },
}

impl Driver<'_> {
    pub(in super::super::super) fn render_choice(
        &mut self,
        from: usize,
        site: &Node,
        mode: Rendering,
    ) -> Check<Expr> {
        let tables = self.item_tables(from, site)?;
        if tables.is_empty() {
            let shown = self.dispatch(from, site, |d, v| {
                let e = d.render(&v, site, mode)?;
                Ok(d.store(Base::Str, e))
            })?;
            return shown.require(Base::Str, site);
        }
        let out = self.slot(text(""));
        self.walk_item(from, &tables, site, Visit::Render { mode, out })?;
        Ok(Expr::Read(out + 1))
    }

    pub(super) fn repack_item(&mut self, target: usize, from: usize, site: &Node) -> Check<usize> {
        let tables = self.item_tables(from, site)?;
        let result = self.opaque(Kind::Closure);
        let visit = Visit::Copy { target, result };
        if tables.is_empty() {
            self.dispatch(from, site, |d, item| {
                d.visit_leaf(&visit, item, site)?;
                Ok(Data::unit())
            })?;
        } else {
            self.walk_item(from, &tables, site, visit)?;
        }
        Ok(result)
    }

    // A branch join may include several cells' tags. Only descend
    // iteratively through handles whose entire table is present here.
    fn item_tables(&self, from: usize, site: &Node) -> Check<Vec<usize>> {
        let mut tables = Vec::new();
        let root = self.effects.origin(from);
        let arms = self
            .effects
            .closures
            .get(&root)
            .ok_or_else(|| unsupported(site))?;
        for arm in arms.iter() {
            if matches!(arm.body, Data::Segments(_))
                && let Some(&owner) = self.effects.item_owners.get(&arm.tag)
            {
                tables.push(owner);
            }
        }
        Ok(tables)
    }

    fn visit_leaf(&mut self, visit: &Visit, item: Data, site: &Node) -> Check<()> {
        match *visit {
            Visit::Render { mode, out } => {
                let value = self.render(&item, site, mode)?;
                self.append_item(out, value);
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

    fn walk_item(&mut self, from: usize, tables: &[usize], site: &Node, visit: Visit) -> Check<()> {
        let current = self.copy_closure(from, site)?;
        self.steps.push(Step::Set { to: current, from });

        // Open restores a contiguous frame. At index n the first n
        // children have returned, with the last result still in result.
        let zero = Expr::Literal(Value::Num(0.into()));
        let stack = self.opaque(Kind::Closure);
        let children = self.opaque(Kind::Closure);
        let end = self.transfer_cell(zero.clone());
        let index = self.transfer_cell(zero.clone());
        let output = matches!(visit, Visit::Copy { .. }).then(|| self.opaque(Kind::Closure));
        let layout = (stack..self.cells.len()).map(Source::Cell).collect();
        let frame = self.steps.len();
        self.emit_control(Control::Closing(Closing::Recipe { layout }));
        // A distinct tag ends the walk when the root has returned.
        self.emit_control(Control::Closing(Closing::Pack {
            layout: Vec::new(),
            to: stack,
        }));

        let head = self.steps.len();
        self.dispatch(current, site, |d, item| {
            if let Data::Segments(parts) = &item
                && let Ok((array, size)) = location(parts, site)
                && tables.contains(&d.effects.origin(array))
            {
                d.steps.push(Step::Set {
                    to: children,
                    from: array,
                });
                d.steps.push(Step::Set {
                    to: end,
                    from: size,
                });
                let first = d.slot(zero.clone());
                d.steps.push(Step::Set {
                    to: index,
                    from: first,
                });
                if let Visit::Render { out, .. } = visit {
                    d.append_item(out, text("["));
                }
                if let Some(to) = output {
                    d.emit_control(Control::Closing(Closing::EmptyItems { to }));
                }
                d.emit_control(Control::Closing(Closing::Make {
                    tag: frame,
                    to: stack,
                }));
            } else {
                d.visit_leaf(&visit, item, site)?;
            }
            Ok(Data::unit())
        })?;

        let resume = self.steps.len();
        let hit = self.transfer_cell(Expr::Literal(Value::Bit(false)));
        self.emit_control(Control::Closing(Closing::Open {
            from: stack,
            tag: frame,
            other: Vec::new(),
            first: stack,
            hit: Some(hit),
        }));
        let done = self.unless(Data::Scalar(Base::Bool, Expr::Read(hit + 1)), site)?;
        let position = Expr::Read(index + 1);
        let has_previous = Data::Scalar(
            Base::Bool,
            Expr::Binary(Op::Less, Box::new(zero), Box::new(position.clone())),
        );
        if let (Visit::Copy { result, .. }, Some(array)) = (&visit, output) {
            let first = self.unless(has_previous.clone(), site)?;
            self.emit_control(Control::Closing(Closing::StoreItem {
                array,
                index: None,
                from: *result,
            }));
            self.patch(first);
        }
        let more = Expr::Binary(
            Op::Less,
            Box::new(position.clone()),
            Box::new(Expr::Read(end + 1)),
        );
        let close = self.unless(Data::Scalar(Base::Bool, more), site)?;
        if let Visit::Render { out, .. } = visit {
            let first = self.unless(has_previous, site)?;
            self.append_item(out, text(", "));
            self.patch(first);
        }
        self.emit_control(Control::Closing(Closing::Index {
            array: children,
            index,
            to: current,
        }));
        let next = self.slot(flow::increment(position));
        self.steps.push(Step::Set {
            to: index,
            from: next,
        });
        self.emit_control(Control::Closing(Closing::Make {
            tag: frame,
            to: stack,
        }));
        self.steps.push(Step::Jump(head));

        self.patch(close);
        match visit {
            Visit::Render { out, .. } => self.append_item(out, text("]")),
            Visit::Copy { target, result } => {
                self.pack_items(target, output.unwrap(), end, result, site)?
            }
        }
        self.steps.push(Step::Jump(resume));
        self.patch(done);
        Ok(())
    }
}
