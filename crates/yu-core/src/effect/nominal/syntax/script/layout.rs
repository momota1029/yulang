//! Fresh.ScriptLayout. A recursive result has one physical layout
//! across all uses, independently of the union of scalar or element
//! types. Only undecided registers enter the graph. Resolve their
//! instructions in place, keeping PCs and continuation addresses stable.
use super::*;
use crate::recursive::branch::lists::{Instruction, Op as ListOp};

#[derive(Default)]
pub(super) struct Layouts {
    slots: Vec<Slot>,
    lists: Vec<usize>,
    scalars: Vec<(usize, Node)>,
    jobs: Vec<Job>,
}

struct Slot {
    register: usize,
    edges: Vec<usize>,
    list: bool,
    builder: Option<usize>,
}

// Retain the list writer so aliases share one cast target (§4.7).
// Its initializer still describes the scalar alternative until selection.
struct Job {
    test: usize,
    pc: usize,
}

impl Driver<'_> {
    pub(super) fn list_writer(&self, i: usize) -> Option<lists::Writer> {
        match self.publish.get(i)? {
            Event::List { writer, .. } => *writer,
            Event::Pending(id) => self.layouts.slots[*id].builder.map(lists::Writer::Build),
            _ => None,
        }
    }

    pub(super) fn resolve_layouts(&mut self) -> Check<()> {
        let Layouts {
            mut slots,
            mut lists,
            scalars,
            jobs,
        } = std::mem::take(&mut self.layouts);
        while let Some(i) = lists.pop() {
            if !std::mem::replace(&mut slots[i].list, true) {
                lists.extend_from_slice(&slots[i].edges);
            }
        }
        for (i, site) in scalars {
            if slots[i].list {
                return Err(mismatch(&site));
            }
        }
        for s in &slots {
            self.publish[s.register] = if s.list {
                Event::List {
                    writer: s.builder.map(lists::Writer::Build),
                    tag: None,
                }
            } else {
                Event::Private
            };
        }
        for Job { test, pc } in jobs {
            let Step::List(writer) = &self.steps[pc] else {
                unreachable!("pending list instruction")
            };
            let to = writer.to;
            if !slots[test].list {
                self.steps[pc] = Step::Eval(to);
                continue;
            }
            let init = match writer.op {
                ListOp::Alias(i) => Expr::Read(i + 1),
                ListOp::Append(a, b) => {
                    self.list_links.extend([(to, a), (to, b)]);
                    lists::center(&[a, b])
                }
                ListOp::Select { yes, no, .. } => lists::center(&[yes, no]),
                ListOp::Show(..) => product::text(""),
                _ => unreachable!("layout-dependent instruction"),
            };
            self.cells[to] = lists::ascribe(init, writer.cast);
        }
        Ok(())
    }

    pub(super) fn pending(&mut self, ty: Expr) -> usize {
        let register = self.transfer_cell(ty);
        self.publish[register] = Event::Pending(self.layouts.slots.len());
        self.layouts.slots.push(Slot {
            register,
            edges: Vec::new(),
            list: false,
            builder: None,
        });
        register
    }

    pub(super) fn same_layout(&mut self, a: usize, b: usize, site: &Node) -> Check<()> {
        match (&self.publish[a], &self.publish[b]) {
            (Event::Pending(x), Event::Pending(y)) => {
                self.layouts.slots[*x].edges.push(*y);
                self.layouts.slots[*y].edges.push(*x);
            }
            (Event::Pending(x), Event::List { .. }) | (Event::List { .. }, Event::Pending(x)) => {
                self.layouts.lists.push(*x)
            }
            (Event::Pending(x), Event::Private) | (Event::Private, Event::Pending(x)) => {
                self.layouts.scalars.push((*x, site.clone()))
            }
            (Event::Private, Event::Private) | (Event::List { .. }, Event::List { .. }) => (),
            _ => return Err(mismatch(site)),
        }
        Ok(())
    }

    pub(super) fn scalar_input(&mut self, arg: Data, site: &Node) -> Data {
        if let Data::Pending(i) = arg {
            self.layouts.scalars.push((self.layout(i), site.clone()));
            Data::Inferred(Expr::Read(i + 1), None)
        } else {
            arg
        }
    }

    pub(super) fn list_input(&mut self, arg: Data) -> Data {
        if let Data::Pending(i) = arg {
            self.layouts.lists.push(self.layout(i));
            Data::Sequence(i)
        } else {
            arg
        }
    }

    fn layout(&self, i: usize) -> usize {
        let Event::Pending(id) = self.publish[i] else {
            unreachable!("deferred register")
        };
        id
    }

    pub(super) fn pending_transfer(&mut self, src: usize, ty: Expr) -> usize {
        let to = self.pending(ty);
        let (a, b) = (self.layout(src), self.layout(to));
        self.layouts.slots[a].edges.push(b);
        self.layouts.slots[b].edges.push(a);
        to
    }

    fn delayed(&mut self, source: usize, scalar: Expr, op: ListOp) -> Data {
        let to = self.pending_transfer(source, scalar);
        match op {
            ListOp::Alias(i) => self.list_links.push((i, to)),
            ListOp::Select { yes, no, .. } => self.list_links.extend([(to, yes), (to, no)]),
            _ => (),
        }
        let id = self.layout(to);
        self.layouts.slots[id].builder = Some(self.steps.len());
        self.delay_instruction(source, to, op);
        Data::Pending(to)
    }

    pub(super) fn delayed_copy(&mut self, src: usize) -> Data {
        self.delayed(src, Expr::Read(src + 1), ListOp::Alias(src))
    }

    pub(super) fn delayed_show(&mut self, src: usize, debug: bool, scalar: Expr) -> Expr {
        let to = self.transfer_cell(scalar);
        self.delay_instruction(src, to, ListOp::Show(src, debug));
        Expr::Read(to + 1)
    }

    fn delay_instruction(&mut self, source: usize, to: usize, op: ListOp) {
        self.layouts.jobs.push(Job {
            test: self.layout(source),
            pc: self.steps.len(),
        });
        self.steps
            .push(Step::List(Box::new(Instruction { to, op, cast: None })));
    }

    // With no operand fixing the layout yet, equality and selection
    // are separate. The numeric solver must never see a list append
    // as addition on its elements.
    pub(super) fn delayed_binary(
        &mut self,
        a: usize,
        b: usize,
        test: Option<usize>,
        site: &Node,
    ) -> Check<Data> {
        self.same_layout(a, b, site)?;
        let (l, r) = (Box::new(Expr::Read(a + 1)), Box::new(Expr::Read(b + 1)));
        let (scalar, list) = match test {
            None => (Expr::Binary(Op::Add, l, r), ListOp::Append(a, b)),
            Some(t) => (
                Expr::Branch(Box::new(Expr::Read(t + 1)), l, r),
                ListOp::Select {
                    test: t,
                    yes: a,
                    no: b,
                },
            ),
        };
        Ok(self.delayed(a, scalar, list))
    }
}
