//! Direct constructors can skip storing their tag. For a computed
//! scrutinee, evaluate it once and select an operand by tag at runtime.
use super::super::{
    Value,
    action::Closed,
    cases::{Input, Plan},
};
use super::{Base, Call, Error, Expr, Frame, I, Layout, Place, Shape, Union};
use std::{collections::btree_map::Entry, sync::Arc};

impl Frame<'_> {
    fn register(&mut self, layout: &Arc<Layout>) -> Result<Shape, Error> {
        match self.layouts.entry(layout.owner) {
            Entry::Vacant(entry) if layout.valid() => {
                entry.insert(layout.clone());
            }
            Entry::Occupied(entry) if Arc::ptr_eq(layout, entry.get()) || layout == entry.get() => {
            }
            _ => return Err(Error::Inconsistent),
        }
        Ok(Shape::Named {
            owner: layout.owner,
            width: layout.width(),
        })
    }

    pub(super) fn make(
        &mut self,
        layout: Arc<Layout>,
        tag: usize,
        arg: Option<Box<Expr>>,
    ) -> Result<Place, Error> {
        let shape = self.register(&layout)?;
        let out = self.alloc(shape);
        match (layout.variants.get(tag), arg) {
            (Some((_, 0)), None) => {
                self.graph.seed(out.first, Union::atom(Base::Bool));
                self.code.push(I::Push(Value::Bit(false)));
            }
            (Some((_, j)), Some(value)) if *j > 0 => {
                let src = self.scalar(*value)?;
                self.graph.edge(src, out.first + j);
            }
            _ => return Err(Error::Inconsistent),
        }
        self.code.push(I::Make {
            owner: layout.owner,
            tag,
        });
        Ok(out)
    }

    pub(super) fn dispatch(
        &mut self,
        plan: &Plan,
        input: Input<Box<Closed>>,
    ) -> Result<Place, Error> {
        let first = self.graph.len();
        for _ in 0..plan.width {
            self.graph.fresh(Union::NEVER);
        }
        let out = self.alloc(Shape::arms(self.heads, plan)?);
        for arm in &plan.rows {
            let arg = first + arm.slot;
            if arm.nullary {
                self.graph.seed(arg, Union::atom(Base::Bool));
            }
            self.constraints.push(Call {
                target: arm.target,
                arg,
                out: out.first,
            });
        }
        self.input(plan, first, out.first, input)?;
        Ok(out)
    }

    fn input(
        &mut self,
        plan: &Plan,
        first: usize,
        out: usize,
        input: Input<Box<Closed>>,
    ) -> Result<(), Error> {
        match input {
            Input::Make(k, arg) => {
                let arm = plan.select(k, arg.is_some()).map_err(Error::Case)?;
                let center = first + arm.slot;
                if let Some(value) = arg {
                    let src = self.scalar(value)?;
                    self.graph.edge(src, center);
                } else {
                    self.code.push(I::Push(Value::Bit(false)));
                }
                self.code.push(I::Invoke(self.calls.len()));
                self.calls.push(Call {
                    target: arm.target,
                    arg: center,
                    out,
                });
            }
            Input::Value(layout, expr) => {
                let src = self.emit(expr)?;
                let owner = layout.owner;
                if plan.owner() != owner || layout.variants.len() != plan.first.len() {
                    return Err(Error::Inconsistent);
                }
                src.shape.join(self.register(&layout)?)?;
                let start = self.calls.len();
                for (arm, (_, port)) in plan.first.iter().zip(&layout.variants) {
                    if arm.port != *port {
                        return Err(Error::Inconsistent);
                    }
                    let arg = first + arm.slot;
                    if src.shape != Shape::Bottom {
                        self.graph.edge(src.first + arm.port, arg);
                    }
                    self.calls.push(Call {
                        target: arm.target,
                        arg,
                        out,
                    });
                }
                self.code.push(I::Dispatch {
                    owner,
                    start,
                    count: plan.first.len(),
                });
            }
            Input::Branch(test, yes, no) => {
                self.branch(test, *yes, *no, |f, x| f.input(plan, first, out, x))?;
            }
        }
        Ok(())
    }
}
