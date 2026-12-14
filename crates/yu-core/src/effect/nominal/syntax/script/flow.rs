//! Lexical exits and loops. This is the flat form of ControlCode.emit.
//! Forward jumps are patched once, when the enclosing region closes.
use super::*;

#[derive(Clone, Default)]
pub(super) struct Env {
    pub(super) names: HashMap<String, Data>,
    pub visible: effects::Visibility,
    pub position: Option<usize>,
    pub exits: HashMap<crate::effect::Mark, usize>,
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
        self.exits.clone_from(&caller.exits);
        self.loop_label = caller.loop_label;
        self.condition = caller.condition;
        self.visible.clone_from(&caller.visible);
    }
    pub fn publish(&mut self, local: Self) {
        self.names.extend(local.names);
    }
    pub fn get(&self, name: &str) -> Option<&Data> {
        self.names.get(name)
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
}

#[derive(Clone)]
pub(super) struct Range {
    pub start: Expr,
    pub end: Option<Expr>,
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

impl Driver<'_> {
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
                    Data::Scalar(_, Expr::Read(i)) | Data::Inferred(Expr::Read(i)),
                    Data::Scalar(_, x) | Data::Inferred(x),
                ) => {
                    let from = self.slot(x);
                    let to = i - 1;
                    self.exit_flow(from, to);
                    self.steps.push(Step::Set { to, from });
                    self.labels[id].result = Some(Data::Inferred(Expr::Read(*i)));
                }
                (_, v) => self.write(&dst, v, site)?,
            }
        } else {
            self.labels[id].result = Some(self.snapshot(&value, site)?);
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
        for at in std::mem::take(&mut self.labels[id].exits) {
            self.patch(at);
        }
        self.labels[id].closed = true;
        Ok(self.labels[id].result.take().unwrap_or(Data::Never(None)))
    }

    pub(super) fn sub(
        &mut self,
        env: &Env,
        mark: crate::effect::Mark,
        binder: Option<String>,
        body: &Node,
    ) -> Check<Data> {
        self.handle(env, mark, binder, body, |d, e| d.expr(e, body))
    }

    pub(super) fn handle(
        &mut self,
        env: &Env,
        mark: crate::effect::Mark,
        binder: Option<String>,
        site: &Node,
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
        local.exits.insert(mark, label);
        let value = argument(self, &mut local)?;
        self.close(label, value, site)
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

    // Both syntactic for and Fold.fold use this traversal. A projected
    // dictionary has one call site per application in its source body.
    // List and range instances have a back edge independent of length.
    pub(super) fn traverse(
        &mut self,
        source: Data,
        site: &Node,
        mut step: impl FnMut(&mut Self, Data, usize) -> Check<()>,
    ) -> Check<Data> {
        let label = self.open();
        if let Data::Record(Some(name), fields) = &source {
            let order = self.attached.projections(name, site)?;
            for key in order.iter() {
                let item = fields.get(key).ok_or_else(|| mismatch(site))?;
                step(self, item.clone(), label)?;
            }
            return self.close(label, Data::unit(), site);
        }
        let (range, sequence) = match self.list_input(source) {
            Data::Range(range) => (range, None),
            src @ (Data::Sequence(_) | Data::Columns(_)) => {
                let first = match &src {
                    Data::Sequence(xs) => *xs,
                    Data::Columns(cols) => cols[0],
                    _ => unreachable!(),
                };
                (
                    Range {
                        start: Expr::Literal(Value::Num(0.into())),
                        end: Some(self.list_end(first)),
                    },
                    Some(src),
                )
            }
            _ => return Err(unsupported(site)),
        };
        // The range expressions run once. An unbounded range emits no test.
        let index = self.push(range.start, Event::Private);
        let head = self.steps.len();
        if let Some(end) = range.end {
            let past = self.store(
                Base::Bool,
                Expr::Binary(Op::Greater, Box::new(index.clone()), Box::new(end)),
            );
            let skip = self.unless(past, site)?;
            self.leave(Some(label), Data::unit(), site)?;
            self.patch(skip);
        }
        let counter = Data::Scalar(Base::Int, index.clone());
        let item = match sequence {
            Some(Data::Sequence(xs)) => self.list_step(xs, index.clone()),
            Some(Data::Columns(cols)) => Data::Tuple(
                cols.iter()
                    .map(|&xs| self.list_step(xs, index.clone()))
                    .collect(),
            ),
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
