//! Forward a pending computation through tail calls. Number the functions
//! in each handler context once, retaining real calls for back edges.
use super::{
    Cause, Diagnostic, Draft, Function, Node, Program, Value, error,
    methods::{Choice, Methods, Pending, Step, close},
    unsupported,
};
use crate::{
    effect::{Instr, Value as Data, infer::Summary},
    recursive::branch::{Expr, action::Action},
};
use std::collections::HashMap;

mod graph;
use graph::Graph;

type Source = Function<Box<Pending>>;

pub(super) fn compile(
    source: Vec<Source>,
    sites: Vec<Node>,
    methods: &Methods,
    fuel: usize,
) -> Result<Program, Diagnostic> {
    let n = source.len();
    let graph = Graph::new(&source);
    let mut build = Build {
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
        for &i in &job.sources {
            let dest = job.ids[&i];
            let site = build.sites[i].clone();
            let body = build.tail(&source[i].body, &job, &site)?;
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
    Program::compile(functions).map_err(|d| error(&build.sites[d.function], Cause::Branch(d.error)))
}

struct Job {
    sources: Vec<usize>,
    ids: HashMap<usize, usize>,
    handlers: Vec<u64>,
}

struct Build<'a> {
    graph: Graph,
    methods: &'a Methods,
    fuel: usize,
    sites: Vec<Node>,
    next: usize,
    used: Vec<bool>,
    routes: HashMap<(usize, Vec<Choice>), usize>,
    jobs: Vec<Job>,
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
        let (sources, summary) = self.graph.scan(root);
        let handlers = self.methods.resolve(summary, steps, site)?;
        let mut ids = HashMap::with_capacity(sources.len());
        for &i in &sources {
            let dest = if std::mem::replace(&mut self.used[i], true) {
                let id = self.next;
                self.next += 1;
                self.sites.push(self.sites[i].clone());
                id
            } else {
                i
            };
            ids.insert(i, dest);
        }
        let target = ids[&root];
        self.routes.insert(key, target);
        self.jobs.push(Job {
            sources,
            ids,
            handlers,
        });
        Ok(target)
    }

    fn tail(&mut self, e: &Draft, job: &Job, site: &Node) -> Result<Expr, Diagnostic> {
        let mut action = match e {
            Draft::Branch(c, a, b) => {
                return Ok(Expr::Branch(
                    Box::new(self.scalar(c, site)?),
                    Box::new(self.tail(a, job, site)?),
                    Box::new(self.tail(b, job, site)?),
                ));
            }
            Draft::Call(i, a) if self.graph.open(*i) => {
                return Ok(Expr::Call(job.ids[i], Box::new(self.scalar(a, site)?)));
            }
            Draft::Action(x) if let Pending::Local(a, _) = x.as_ref() => a.clone(),
            Draft::Literal(v) => literal(v).ok_or_else(|| unsupported(site))?,
            _ => return Err(unsupported(site)),
        };
        for &id in &job.handlers {
            action = self.methods.install(action, id, site)?;
        }
        Ok(Expr::Action(Box::new(close(action, self.fuel, site)?)))
    }

    fn scalar(&mut self, e: &Draft, site: &Node) -> Result<Expr, Diagnostic> {
        let mut recur = |x: &Draft| self.scalar(x, site).map(Box::new);
        Ok(match e {
            Draft::Literal(x) => Expr::Literal(x.clone()),
            Draft::Read(i) => Expr::Read(*i),
            Draft::Call(i, a) => {
                let arg = recur(a)?;
                if self.graph.open(*i) {
                    return Err(self.graph.unhandled(*i, site));
                }
                Expr::Call(*i, arg)
            }
            Draft::Branch(c, a, b) => Expr::Branch(recur(c)?, recur(a)?, recur(b)?),
            Draft::Binary(op, a, b) => Expr::Binary(*op, recur(a)?, recur(b)?),
            Draft::Display(a) => Expr::Display(recur(a)?),
            Draft::Abort(a) => Expr::Abort(recur(a)?),
            Draft::Action(x) => match x.as_ref() {
                Pending::Local(a, n) => Expr::Action(Box::new(close(a.clone(), self.fuel, n)?)),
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

fn literal(v: &Value) -> Option<Action> {
    let x = match v {
        Value::Num(n) => Data::Int(n.try_into().ok()?),
        Value::Bit(b) => Data::Bit(*b),
        Value::Text(_) => return None,
    };
    Action::new(Instr::Lit(x), &|_, _| false).ok()
}
