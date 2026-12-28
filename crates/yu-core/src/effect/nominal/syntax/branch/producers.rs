//! Forward a pending computation through calls. Number the functions
//! in each handler and continuation context once, retaining real back edges.
use super::{
    Cause, Diagnostic, Draft, Function, Node, Program, Value, error,
    methods::{Choice, Methods, Pending, Pick, Step, close},
    unsupported,
};
use crate::{
    effect::{Instr, Value as Data, infer::Summary},
    recursive::branch::{Expr, action::Action},
};
use std::collections::HashMap;

mod frames;
mod graph;
mod plan;
use graph::Graph;
use plan::Body;

type Source = Function<Box<Pending>>;

pub(super) fn compile(
    entry: super::Entry,
    export: Option<&super::Export>,
    source: Vec<Source>,
    sites: Vec<Node>,
    methods: &Methods,
    fuel: usize,
    captures: &[super::Binding],
) -> Result<Program, Diagnostic> {
    let n = source.len();
    let graph = Graph::new(&source, entry.first_function());
    // Exported arms have no enclosing Case expression in the closed entry.
    if let Some(e) = export
        && let Some(i) = e.plan.targets().find(|&i| graph.open(i))
    {
        return Err(graph.unhandled(i, &sites[i]));
    }
    let mut build = Build {
        source: &source,
        graph,
        methods,
        fuel,
        sites,
        next: n,
        used: vec![false; n],
        routes: HashMap::new(),
        jobs: Vec::new(),
    };
    let mut functions: Vec<Option<Function>> = (0..n).map(|_| None).collect();
    for (i, f) in source.iter().enumerate() {
        if !build.graph.open(i) {
            let site = build.sites[i].clone();
            let bindings = f
                .bindings
                .iter()
                .map(|x| build.scalar(x, &site))
                .collect::<Result<_, _>>()?;
            functions[i] = Some(Function {
                bindings,
                body: build.scalar(&f.body, &site)?,
            });
        }
    }
    while let Some(job) = build.jobs.pop() {
        for (local, (i, tree)) in job.bodies.into_iter().enumerate() {
            let dest = job.ids[local];
            let site = build.sites[i].clone();
            let body = build.tail(tree, &job.ids, &job.handlers, &site)?;
            if dest >= functions.len() {
                functions.resize_with(dest + 1, || None);
            }
            functions[dest] = Some(Function {
                bindings: vec![],
                body,
            });
        }
    }
    let functions = functions
        .into_iter()
        .enumerate()
        .map(|(i, f)| f.ok_or_else(|| unsupported(&build.sites[i])))
        .collect::<Result<_, _>>()?;
    super::Prelude::build(functions, captures, &build.sites)
}

struct Job<'a> {
    bodies: Vec<(usize, Body<'a>)>,
    ids: Vec<usize>,
    handlers: Vec<Pick>,
}

struct Build<'a> {
    source: &'a [Source],
    graph: Graph,
    methods: &'a Methods,
    fuel: usize,
    sites: Vec<Node>,
    next: usize,
    used: Vec<bool>,
    routes: HashMap<(usize, Vec<Choice>), usize>,
    jobs: Vec<Job<'a>>,
}

impl Build<'_> {
    fn schedule(&mut self, root: usize, steps: &[Step], site: &Node) -> Result<usize, Diagnostic> {
        let key = (root, steps.iter().map(|s| s.choice).collect());
        if let Some(&id) = self.routes.get(&key) {
            return Ok(id);
        }
        if !self.graph.open(root) {
            return Err(unsupported(site));
        }
        let plan = plan::scan(root, self.source, &self.graph, &self.sites)?;
        let handlers = self.methods.resolve(plan.summary, steps, site)?;
        let mut ids = Vec::with_capacity(plan.bodies.len());
        for &(i, _) in &plan.bodies {
            let dest = if std::mem::replace(&mut self.used[i], true) {
                let id = self.next;
                self.next += 1;
                self.sites.push(self.sites[i].clone());
                id
            } else {
                i
            };
            ids.push(dest);
        }
        let target = ids[0];
        self.routes.insert(key, target);
        self.jobs.push(Job {
            bodies: plan.bodies,
            ids,
            handlers,
        });
        Ok(target)
    }

    fn tail(
        &mut self,
        tree: Body<'_>,
        ids: &[usize],
        handlers: &[Pick],
        site: &Node,
    ) -> Result<Expr, Diagnostic> {
        let mut action = match tree {
            Body::Branch(c, a, b) => {
                return Ok(Expr::Branch(
                    Box::new(self.scalar(c, site)?),
                    Box::new(self.tail(*a, ids, handlers, site)?),
                    Box::new(self.tail(*b, ids, handlers, site)?),
                ));
            }
            Body::Jump(i, arg) => return Ok(Expr::Call(ids[i], Box::new(self.scalar(arg, site)?))),
            Body::Leaf(a) => a,
        };
        for &id in handlers {
            action = self.methods.install(action, id, site)?;
        }
        Ok(Expr::Action(Box::new(close(action, self.fuel, site)?)))
    }

    fn scalar(&mut self, e: &Draft, site: &Node) -> Result<Expr, Diagnostic> {
        let mut recur = |x: &Draft| self.scalar(x, site).map(Box::new);
        Ok(match e {
            Draft::Literal(x) => Expr::Literal(x.clone()),
            Draft::Read(i) => Expr::Read(*i),
            Draft::Capture(pos) => Expr::Capture(*pos),
            Draft::CapturedIndex(pos, key) => Expr::CapturedIndex(*pos, recur(key)?),
            Draft::Call(i, a) => {
                let arg = recur(a)?;
                if self.graph.open(*i) {
                    return Err(self.graph.unhandled(*i, site));
                }
                Expr::Call(*i, arg)
            }
            Draft::Branch(c, a, b) => Expr::Branch(recur(c)?, recur(a)?, recur(b)?),
            Draft::Select(rows, fallback) => {
                let rows = rows
                    .iter()
                    .map(|(c, b)| Ok((self.scalar(c, site)?, self.scalar(b, site)?)))
                    .collect::<Result<_, Diagnostic>>()?;
                Expr::Select(rows, Box::new(self.scalar(fallback, site)?))
            }
            Draft::Binary(op, a, b) => Expr::Binary(*op, recur(a)?, recur(b)?),
            Draft::Numeric(op, min, a, b) => Expr::Numeric(*op, *min, recur(a)?, recur(b)?),
            Draft::Make(layout, tag, arg) => Expr::Make(
                layout.clone(),
                *tag,
                arg.as_deref().map(&mut recur).transpose()?,
            ),
            Draft::Case(plan, input) => {
                if let Some(i) = plan.targets().find(|&i| self.graph.open(i)) {
                    return Err(self.graph.unhandled(i, site));
                }
                Expr::Case(
                    plan.clone(),
                    Box::new(input.try_map(&mut |x| self.scalar(x, site))?),
                )
            }
            Draft::Index(span, arg) => Expr::Index(*span, recur(arg)?),
            Draft::Ascribe(ty, a) => Expr::Ascribe(*ty, recur(a)?),
            Draft::Format(spec, a) => Expr::Format(spec.clone(), recur(a)?),
            Draft::Display(a) => Expr::Display(recur(a)?),
            Draft::Abort(a) => Expr::Abort(recur(a)?),
            Draft::Action(x) => match x.as_ref() {
                Pending::Local(a, n) => Expr::Action(Box::new(close(a.clone(), self.fuel, n)?)),
                Pending::Sequence { .. } => return Err(unsupported(site)),
                Pending::Consumer {
                    target,
                    arg,
                    steps,
                    site,
                } => {
                    let arg = recur(arg)?;
                    Expr::Call(self.schedule(*target, steps, site)?, arg)
                }
            },
        })
    }
}
