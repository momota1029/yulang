//! Lexical exits and loops. This is the flat form of ControlCode.emit.
//! Forward jumps are patched once, when the enclosing region closes.
use super::*;

pub(super) struct Family {
    pub(super) runner: Data,
    operations: [(usize, rows::Operation); 3],
}

impl Family {
    pub(super) fn operation(&self, name: &str) -> Option<&(usize, rows::Operation)> {
        let index = match name {
            "last" => 0,
            "next" => 1,
            "redo" => 2,
            _ => return None,
        };
        Some(&self.operations[index])
    }

    pub(super) fn keys(&self) -> Vec<(u64, u64)> {
        self.operations
            .iter()
            .map(|(_, op)| (op.parent, op.op))
            .collect()
    }
}

#[derive(Clone, Default)]
pub(super) struct Env {
    pub(super) result_choices: Option<Rc<result_members::Choices>>,
    pub(super) names: HashMap<String, Data>,
    pub(super) representations: Option<Rc<rows::Representations>>,
    pub(super) role_slots: Option<Rc<HashMap<usize, Base>>>,
    pub(super) slot_stamp: Option<Rc<rows::Stamp>>,
    pub(super) numeric: Option<Rc<rows::arithmetic::Selection>>,
    pub(super) peers: Option<Rc<Fields>>,
    pub visible: effects::Visibility,
    pub position: Option<usize>,
    pub condition: Option<usize>,
    pub marker: Option<(Node, Data)>,
    pub loop_label: Option<labels::Loop>,
}

impl Env {
    pub fn at(position: Option<usize>) -> Self {
        Self {
            position,
            ..Default::default()
        }
    }
    /// Direct callees inherit the invoker's effect handlers, never
    /// its value names. A callback instead retains the handlers visible
    /// at the argument boundary, including the absence of a handler.
    pub fn inherit(&mut self, caller: &Env) {
        self.loop_label = caller.loop_label;
        self.condition = caller.condition;
        self.visible.enter(&caller.visible);
    }
    pub fn publish(&mut self, local: Self) {
        self.names.extend(local.names);
    }
    pub fn get(&self, name: &str) -> Option<&Data> {
        // A small lexical frame fits in one table group. Bound the scan
        // by capacity, including when a formerly large scope lost entries.
        let local = if self.names.capacity() <= 7 {
            self.names
                .iter()
                .find_map(|(key, value)| (key == name).then_some(value))
        } else {
            self.names.get(name)
        };
        local.or_else(|| self.peers.as_ref()?.get(name))
    }
    pub fn insert(&mut self, name: String, x: Data) {
        self.names.insert(name, x);
    }
}

#[derive(Default)]
pub(super) struct Region {
    exits: Vec<usize>,
    pub result: Option<Data>,
    pub closed: bool,
    pub repeats: bool,
}

// The loop cursor uses inclusive integers. Matching the public enum
// must still distinguish 1..<3 from 1..2. A handler packet with only
// normalized endpoints cannot reconstruct the original constructors.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Edge {
    Included,
    Excluded,
    Unbounded,
}

#[derive(Clone)]
pub(super) struct Range {
    pub edges: Option<[Edge; 2]>,
    // When branches have different edge kinds, preserve the selected
    // index check separately from the unrestricted integer loop cursor.
    pub checked_start: Option<usize>,
    pub start: Expr,
    pub end: Option<Expr>,
    // A range received from a handler can be bounded on one shot and
    // unbounded on another. Ordinary literals keep their static end.
    pub bounded: Option<Expr>,
}

impl Range {
    pub(super) fn at_offset(&self, offset: usize) -> Expr {
        if offset == 0 {
            return self.start.clone();
        }
        Expr::Binary(
            Op::Add,
            Box::new(self.start.clone()),
            Box::new(Expr::Literal(Value::Num(offset.into()))),
        )
    }

    pub(super) fn past(&self, index: Expr) -> Option<Expr> {
        let past = Expr::Binary(Op::Greater, Box::new(index), Box::new(self.end.clone()?));
        Some(if let Some(test) = &self.bounded {
            Expr::Branch(
                Box::new(test.clone()),
                Box::new(past),
                Box::new(Expr::Literal(Value::Bit(false))),
            )
        } else {
            past
        })
    }

    // Y2 range_start_bound and range_end_bound check the payload
    // before applying +1. A normalized zero can hide a negative input
    // in either (-1)<.. or 0..(-1), but is correct for 0..<0.
    pub(super) fn index_start(&self) -> Expr {
        if let Some(slot) = self.checked_start {
            return Expr::Read(slot + 1);
        }
        let mut start = self.start.clone();
        let Some([left, right]) = self.edges else {
            return start;
        };
        let checked = |value: &Expr, minimum: i32, result: Expr| {
            let test = Expr::Binary(
                Op::Less,
                Box::new(value.clone()),
                Box::new(Expr::Literal(Value::Num(minimum.into()))),
            );
            Expr::Branch(
                Box::new(test),
                Box::new(Expr::Literal(Value::Num((-1).into()))),
                Box::new(result),
            )
        };
        if left == Edge::Excluded {
            start = checked(&self.start, 1, start);
        }
        if right == Edge::Included
            && let Some(end) = &self.end
        {
            start = checked(end, 0, start);
        }
        start
    }

    pub(super) fn fields(self) -> [Expr; 3] {
        let flag = self
            .bounded
            .unwrap_or_else(|| Expr::Literal(Value::Bit(self.end.is_some())));
        [
            self.start,
            flag,
            self.end
                .unwrap_or_else(|| Expr::Literal(Value::Num(0.into()))),
        ]
    }
}

impl Data {
    pub(super) fn int(self, site: &Node) -> Check<Expr> {
        self.require(Base::Int, site)
    }
}

pub(super) fn increment(x: Expr) -> Expr {
    Expr::Binary(
        Op::Add,
        Box::new(x),
        Box::new(Expr::Literal(Value::Num(1.into()))),
    )
}

#[cfg(test)]
mod strict_exit_replay;

impl Driver<'_> {
    pub(super) fn range_from_bounds(&self, arg: Data, site: &Node) -> Check<Data> {
        let Data::Tuple(parts) = arg else {
            return Err(mismatch(site));
        };
        let [first, last] = parts.as_ref() else {
            return Err(mismatch(site));
        };
        let bound = |part: &Data, first: bool| -> Check<(Edge, Option<Expr>)> {
            let Data::Symbol(Tag::Enum(key), payload) = part else {
                return Err(unsupported(site));
            };
            if self.lib.exports.owner("bound") != Some(key.owner) {
                return Err(mismatch(site));
            }
            let (_, label) = self.types.variant(*key).ok_or_else(|| unsupported(site))?;
            let Some(payload) = payload else {
                return Ok((Edge::Unbounded, None));
            };
            let value = payload.as_ref().clone().require(Base::Int, site)?;
            Ok(match label {
                "included" => (Edge::Included, Some(value)),
                "excluded" => (
                    Edge::Excluded,
                    Some(if first {
                        increment(value)
                    } else {
                        Expr::Binary(
                            Op::Sub,
                            Box::new(value),
                            Box::new(Expr::Literal(Value::Num(1.into()))),
                        )
                    }),
                ),
                _ => return Err(mismatch(site)),
            })
        };
        let (left, start) = bound(first, true)?;
        let (right, end) = bound(last, false)?;
        Ok(Data::Range(Rc::new(Range {
            checked_start: None,
            edges: Some([left, right]),
            start: start.unwrap_or_else(|| Expr::Literal(Value::Num(0.into()))),
            end,
            bounded: None,
        })))
    }

    pub(super) fn range_value(&self, r: &Range, site: &Node) -> Check<Data> {
        let tag = |name: &str, label: &str| {
            let exports = &self.lib.exports;
            exports
                .owner(name)
                .and_then(|owner| exports.constructor(owner, label))
                .map(Tag::Enum)
                .ok_or_else(|| unsupported(site))
        };
        let [start, end] = r.edges.ok_or_else(|| unsupported(site))?;
        let bound = |kind: Edge, value: Option<Expr>, first: bool| -> Check<Data> {
            if kind == Edge::Unbounded {
                return Ok(Data::Symbol(tag("bound", "unbounded")?, None));
            }
            let value = value.ok_or_else(|| unsupported(site))?;
            let label = if kind == Edge::Included {
                "included"
            } else {
                "excluded"
            };
            let raw = match (kind, first) {
                (Edge::Excluded, true) => Expr::Binary(
                    Op::Sub,
                    Box::new(value),
                    Box::new(Expr::Literal(Value::Num(1.into()))),
                ),
                (Edge::Excluded, false) => increment(value),
                _ => value,
            };
            Ok(tag("bound", label)?.build(Data::Scalar(Base::Int, raw)))
        };
        let pair = Data::Tuple(Rc::from([
            bound(start, Some(r.start.clone()), true)?,
            bound(end, r.end.clone(), false)?,
        ]));
        Ok(tag("range", "within")?.build(pair))
    }

    pub(super) fn load_flow(&mut self) -> Check<()> {
        let module = self.lib.bundled(super::super::prelude::Module::Flow)?;
        let act = one(&module, K::ActDeclaration)?;
        let catalog = &mut self.effects.catalog;
        catalog.declare(&act, &self.types, self.lib.exports.acts.len(), None)?;
        catalog.publish_imports(&module, "std::control::flow");
        self.link_companions()?;
        let catalog = &self.effects.catalog;
        let lookup = |name| {
            let id = catalog
                .operation("loop", name, &act)?
                .ok_or_else(|| unsupported(&act))?;
            let (op, rows::Payload::Scalar(input), output) = catalog
                .strict_operation(id, "loop", &act)
                .ok_or_else(|| unsupported(&act))?
            else {
                return Err(unsupported(&act));
            };
            if input != rows::Bound::UNIT || output != rows::Payload::Scalar(rows::Bound::default())
            {
                return Err(unsupported(&act));
            }
            Ok((id, op))
        };
        let runner = catalog
            .method("loop", "for_in", &act)
            .ok_or_else(|| unsupported(&act))?;
        self.loops = Some(Family {
            runner,
            operations: [lookup("last")?, lookup("next")?, lookup("redo")?],
        });
        Ok(())
    }

    pub(super) fn open(&mut self) -> usize {
        let id = self.labels.len();
        self.labels.push(Region::default());
        id
    }

    pub(super) fn unless(&mut self, test: Data, site: &Node) -> Check<usize> {
        let e = self.scalar_input(test, site).require(Base::Bool, site)?;
        let test = self.slot(e);
        let at = self.steps.len();
        self.steps.push(Step::Unless {
            test,
            target: usize::MAX,
        });
        Ok(at)
    }

    pub(super) fn patch(&mut self, at: usize) {
        let end = self.steps.len();
        match &mut self.steps[at] {
            Step::Unless { target, .. } | Step::Jump(target) => *target = end,
            _ => unreachable!("only branch sites can be patched"),
        }
    }

    // A new result location is assigned on every incoming edge.
    // The producing expression is private to its branch, never replayed.
    fn join(&mut self, id: usize, value: Data, site: &Node) -> Check<()> {
        if self.labels[id].closed {
            return Err(error(site, Cause::InvalidHandler));
        }
        if matches!(value, Data::Never(_)) {
            return Ok(());
        }
        if let Some(dst) = self.labels[id].result.clone() {
            // Each.exact. A block has both fallthrough and explicit
            // exits. The first scalar to arrive is just a lower bound.
            match (&dst, value) {
                (
                    Data::Scalar(_, Expr::Read(i)) | Data::Inferred(Expr::Read(i), _),
                    Data::Scalar(_, x) | Data::Inferred(x, _),
                ) => {
                    let from = self.slot(x);
                    let to = i - 1;
                    self.exit_flow(from, to);
                    self.steps.push(Step::Set { to, from });
                    self.labels[id].result = Some(Data::Inferred(Expr::Read(*i), None));
                }
                (_, v) => self.write(&dst, v, site)?,
            }
        } else {
            self.labels[id].result = Some(self.snapshot_for_update(&value, site)?);
        }
        Ok(())
    }

    pub(super) fn leave(&mut self, label: Option<usize>, value: Data, site: &Node) -> Check<Data> {
        let id = label.ok_or_else(|| error(site, Cause::InvalidHandler))?;
        self.join(id, value, site)?;
        self.labels[id].exits.push(self.steps.len());
        self.steps.push(Step::Jump(usize::MAX));
        Ok(Data::Never(None))
    }

    pub(super) fn close(&mut self, id: usize, fall: Data, site: &Node) -> Check<Data> {
        self.join(id, fall, site)?;
        Ok(self.finish_label(id))
    }

    fn finish_label(&mut self, id: usize) -> Data {
        for at in std::mem::take(&mut self.labels[id].exits) {
            self.patch(at);
        }
        self.labels[id].closed = true;
        self.labels[id].result.take().unwrap_or(Data::Never(None))
    }

    pub(super) fn sub(
        &mut self,
        env: &Env,
        mark: crate::effect::Mark,
        binder: Option<String>,
        body: &labels::Receiver,
    ) -> Check<Data> {
        self.handle(env, mark, binder, body.site(), true, |d, e| match body {
            labels::Receiver::Body(node) => d.expr(e, node),
            labels::Receiver::Curried(node) => {
                Ok(Data::Lambda(Rc::new(e.clone()), node.clone(), 1))
            }
        })
    }

    pub(super) fn handle(
        &mut self,
        env: &Env,
        mark: crate::effect::Mark,
        binder: Option<String>,
        site: &Node,
        check_completion: bool,
        argument: impl FnOnce(&mut Self, &mut Env) -> Check<Data>,
    ) -> Check<Data> {
        let mut local = env.clone();
        let label = self.open();
        if let Some(name) = binder {
            local.insert(
                name,
                Data::Label(labels::Label::Return {
                    mark: mark.clone(),
                    id: label,
                }),
            );
        }
        local.visible.enter_exit(label, &mark);
        let entry = self.steps.len();
        let value = argument(self, &mut local)?;
        // Products keep their checked shape even when construction cannot
        // finish. Every continuing path in this prefix must advance toward
        // this label's leave; neither branch may enter the dormant suffix.
        if check_completion
            && let Some(&leave) = self.labels[label].exits.first()
            && leave >= entry
            && matches!(self.steps.get(leave), Some(Step::Jump(usize::MAX)))
            && self.steps[entry..leave]
                .iter()
                .enumerate()
                .all(|(offset, step)| match step {
                    Step::Eval(_)
                    | Step::EvalRange { .. }
                    | Step::Set { .. }
                    | Step::Primitive(_) => true,
                    Step::Unless { target, .. } | Step::Jump(target) => {
                        entry + offset < *target && *target <= leave
                    }
                    step => {
                        lists::plain_alias(step).is_some()
                            || lists::is_plain_pack(step)
                            || lists::plain_selection(step, &self.publish).is_some()
                            || lists::is_row_column(&self.steps, entry + offset)
                    }
                })
        {
            #[cfg(test)]
            strict_exit_replay::observe(self, entry, leave, label);
            return Ok(self.finish_label(label));
        }
        if check_completion && let Some(_safe) = self.owned_exit_cut(entry, label) {
            #[cfg(test)]
            strict_exit_replay::observe_cut(self, entry, label, &_safe);
            return Ok(self.finish_label(label));
        }
        if check_completion
            && self.labels[label].exits.is_empty()
            && matches!(value, Data::Lambda(..))
        {
            // With a single fallthrough there are no incoming values to join.
            // Keep the closure and invalidate its captured delimiter identity.
            self.labels[label].closed = true;
            return Ok(value);
        }
        self.close(label, value, site)
    }

    /// Compute a backwards-safe cut containing entry without requiring dead
    /// branch skips to lead back to an exit. All continuing edges checked
    /// here move forward; an unowned pending jump never proves completion.
    fn owned_exit_cut(&self, entry: usize, label: usize) -> Option<Vec<bool>> {
        let exits = &self.labels[label].exits;
        let (&first, &last) = (exits.first()?, exits.last()?);
        if exits.len() < 2 || first < entry {
            return None;
        }
        let mut safe = vec![false; last - entry + 1];
        let mut owned = exits.iter().rev().peekable();
        for pc in (entry..=last).rev() {
            let advances_to = |next: usize| pc < next && next <= last && safe[next - entry];
            safe[pc - entry] = if owned.peek() == Some(&&pc) {
                owned.next();
                matches!(self.steps[pc], Step::Jump(usize::MAX))
            } else {
                match self.steps[pc] {
                    Step::Eval(_)
                    | Step::EvalRange { .. }
                    | Step::Set { .. }
                    | Step::Primitive(_) => advances_to(pc + 1),
                    Step::Unless { target, .. } => advances_to(pc + 1) && advances_to(target),
                    Step::Jump(target) => advances_to(target),
                    ref step
                        if lists::is_length_read(step)
                            || lists::plain_alias(step).is_some()
                            || lists::is_plain_pack(step)
                            || lists::plain_selection(step, &self.publish).is_some()
                            || lists::is_row_column(&self.steps, pc) =>
                    {
                        advances_to(pc + 1)
                    }
                    _ => false,
                }
            };
        }
        safe[0].then_some(safe)
    }

    pub(super) fn for_in(&mut self, env: &mut Env, site: &Node) -> Check<Data> {
        let mut parts = site.children().peekable();
        let binder = parts.next_if(|n| n.kind() == K::ForLabel);
        let (Some(pattern), Some(iterable), Some(body), None) =
            (parts.next(), parts.next(), parts.next(), parts.next())
        else {
            return Err(unsupported(site));
        };
        let source = self.expr(env, &one(&iterable, K::OperatorChain)?)?;
        let dynamic = matches!(&source, Data::Record(Some(owner), _)
            if self.methods.get(owner, "fold").is_some());
        if dynamic && let Some(facts) = &mut self.cps {
            facts.dynamic_traversal(site);
        }
        // §3c.2. Control in the iterable belongs to the caller. A plain
        // for body is the single-pattern lambda passed to the library.
        if (binder.is_none() || dynamic)
            && let Some(family) = &self.loops
        {
            let runner = self.supply(env, family.runner.clone(), source, site)?;
            let mut captures = env.clone();
            captures.loop_label = None;
            // The stop target encloses the whole call to fold. Other
            // labelled exits belong to individual callback activations.
            let stop = if let Some(name) = binder {
                let key = labels::name(&name).ok_or_else(|| unsupported(&name))?;
                let stop = self.open();
                captures.insert(key, Data::Label(labels::Label::Iteration(stop)));
                Some(stop)
            } else {
                None
            };
            let step = Data::Lambda(Rc::new(captures), site.clone(), 0);
            let result = self.supply(env, runner, step, site)?;
            return match stop {
                Some(id) => self.close(id, result, site),
                None => Ok(result),
            };
        }
        self.traverse(source, site, |driver, item, label| {
            let mut local = env.clone();
            let advance = driver.open();
            let targets = labels::Loop {
                stop: label,
                advance,
                restart: driver.steps.len(),
            };
            local.loop_label = Some(targets);
            if let Some(name) = &binder {
                let key = labels::name(name).ok_or_else(|| unsupported(name))?;
                local.insert(key, Data::Label(labels::Label::Loop(targets)));
            }
            driver.bind(&mut local, &pattern, item, site)?;
            driver.expr(&mut local, &body)?;
            driver.close(advance, Data::unit(), site)?;
            Ok(())
        })
    }

    pub(super) fn labelled_step(
        &mut self,
        mut local: Env,
        binder: &Node,
        body: &Node,
    ) -> Check<Data> {
        let key = labels::name(binder).ok_or_else(|| unsupported(binder))?;
        let Some(Data::Label(labels::Label::Iteration(stop))) = local.get(&key) else {
            return Err(unsupported(binder));
        };
        let targets = labels::Loop {
            stop: *stop,
            advance: self.open(),
            restart: self.steps.len(),
        };
        local.insert(key, Data::Label(labels::Label::Loop(targets)));
        self.scoped_expr(local, body)?;
        self.close(targets.advance, Data::unit(), body)
    }

    // Both syntactic for and Fold.fold use this traversal. A projected
    // dictionary has one call site per application in its source body.
    // List and range instances have a back edge independent of length.
    pub(super) fn traverse(
        &mut self,
        source: Data,
        site: &Node,
        step: impl FnMut(&mut Self, Data, usize) -> Check<()>,
    ) -> Check<Data> {
        self.traverse_from(source, site, 0, step)
    }

    // A fold that consumed a prefix resumes on the same columns,
    // without slicing each child column or evaluating its source again.
    pub(super) fn traverse_from(
        &mut self,
        source: Data,
        site: &Node,
        start: usize,
        mut step: impl FnMut(&mut Self, Data, usize) -> Check<()>,
    ) -> Check<Data> {
        let label = self.open();
        if let Data::Record(Some(name), fields) = &source {
            let order = self.attached.projections(name, site)?;
            for key in order.iter().skip(start) {
                let item = fields.get(key).ok_or_else(|| mismatch(site))?;
                step(self, item.clone(), label)?;
            }
            return self.close(label, Data::unit(), site);
        }
        let (range, sequence) = match self.list_input(source) {
            Data::Range(range) => (Rc::unwrap_or_clone(range), None),
            Data::List(xs) => {
                for item in xs.iter().skip(start) {
                    step(self, item.clone(), label)?;
                }
                return self.close(label, Data::unit(), site);
            }
            Data::Segments(xs) => (
                Range {
                    checked_start: None,
                    edges: None,
                    start: Expr::Literal(Value::Num(start.into())),
                    end: Some(Expr::Binary(
                        Op::Sub,
                        Box::new(lists::segments_length(&xs)),
                        Box::new(Expr::Literal(Value::Num(1.into()))),
                    )),
                    bounded: None,
                },
                Some(Data::Segments(xs)),
            ),
            Data::Packed(xs) => (
                Range {
                    checked_start: None,
                    edges: None,
                    start: xs.front(start),
                    end: Some(self.push(xs.back(1), Event::Private)),
                    bounded: None,
                },
                Some(Data::Packed(xs)),
            ),
            src @ (Data::Sequence(_) | Data::Columns(_)) => {
                let first = match &src {
                    Data::Sequence(xs) => *xs,
                    Data::Columns(cols) => cols[0],
                    _ => unreachable!(),
                };
                (
                    Range {
                        checked_start: None,
                        edges: None,
                        start: Expr::Literal(Value::Num(start.into())),
                        end: Some(self.list_end(first)),
                        bounded: None,
                    },
                    Some(src),
                )
            }
            _ => return Err(unsupported(site)),
        };
        self.labels[label].repeats = true;
        // The range expressions run once. An unbounded range emits no test.
        let first = if sequence.is_none() {
            range.at_offset(start)
        } else {
            range.start.clone()
        };
        let index = self.push(first, Event::Private);
        let head = self.steps.len();
        if let Some(past) = range.past(index.clone()) {
            let past = self.store(Base::Bool, past);
            let skip = self.unless(past, site)?;
            self.leave(Some(label), Data::unit(), site)?;
            self.patch(skip);
        }
        let counter = Data::Scalar(Base::Int, index.clone());
        let item = match sequence {
            Some(Data::Sequence(xs)) => self.list_step(xs, index.clone()),
            Some(Data::Packed(xs)) => self.packed_item(&xs, index.clone(), site)?,
            Some(Data::Segments(xs)) => self.segment_item(&xs, index.clone(), true, site)?,
            Some(Data::Columns(cols)) => {
                let key = self.slot(index.clone());
                cols.read(self, key, true, site)?
            }
            Some(_) => unreachable!(),
            None => counter.clone(),
        };
        step(self, item, label)?;
        let next = self.store(Base::Int, increment(index));
        self.write(&counter, next, site)?;
        self.steps.push(Step::Jump(head));
        self.close(label, Data::unit(), site)
    }
}

#[test]
fn lexical_tables_isolate_writes_on_either_side_of_a_fork() {
    let mut outer = Env::default();
    outer.insert("x".into(), Data::Abstract(1));
    let mut branch = outer.clone();
    let saved = outer.clone();
    outer.insert("x".into(), Data::Abstract(2));
    *branch.names.get_mut("x").unwrap() = Data::Abstract(3);
    assert!(matches!(saved.get("x"), Some(Data::Abstract(1))));
    assert!(matches!(outer.get("x"), Some(Data::Abstract(2))));
    assert!(matches!(branch.get("x"), Some(Data::Abstract(3))));

    let mut empty = Env::default();
    empty.publish(saved.clone());
    assert!(matches!(empty.get("x"), Some(Data::Abstract(1))));
    empty.publish(branch);
    assert!(matches!(empty.get("x"), Some(Data::Abstract(3))));
    assert!(matches!(saved.get("x"), Some(Data::Abstract(1))));
}
