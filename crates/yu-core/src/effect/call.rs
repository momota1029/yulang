//! Strict applications. Compile inside out, create closures outside
//! in, then call them in reverse order. Suspensions retain both stacks.
use super::{
    Instr, Mark, Outcome, Request, Value,
    chain::Chain,
    infer::{self, Domain, Error, Point, Row, Summary},
};
use serde::Deserialize;
use std::{collections::HashMap, rc::Rc};

#[derive(Debug, Deserialize)]
pub struct Call {
    /// f(g(x)) has functions [f,g] and argument x.
    pub functions: Vec<Factory>,
    pub argument: Instr,
}

pub struct Program {
    functions: Vec<Compiled>,
    argument: Instr,
    summary: Summary,
}

impl Call {
    /// The permission of each inner Install comes from its lexical scope.
    pub fn compile(self, allows: &dyn Fn(&Instr, u64) -> bool) -> Result<Program, Error> {
        let mut s = self.argument.infer(allows)?;
        let mut functions = Vec::with_capacity(self.functions.len());
        for source in self.functions.into_iter().rev() {
            let f = source.compile(s.values, allows)?;
            s.values = f.later.values.clone();
            s.row.extend(f.now.iter().cloned());
            s.row.extend(f.later.row.iter().cloned());
            functions.push(f);
        }
        functions.reverse();
        Ok(Program {
            functions,
            argument: self.argument,
            summary: s,
        })
    }
}

#[derive(Debug, Deserialize)]
pub struct Factory {
    pub action: Instr,
    pub permit: Permission,
    pub rules: Vec<Rule>,
    pub normal: Instr,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Deserialize, serde::Serialize)]
pub enum Permission {
    Hidden,
    Glob,
    Only(Vec<u64>),
}

impl Permission {
    #[cfg(feature = "syntax")]
    pub(crate) fn intersect(&self, other: &Self) -> Self {
        match (self, other) {
            (Self::Hidden, _) | (_, Self::Hidden) => Self::Hidden,
            (Self::Glob, p) | (p, Self::Glob) => p.clone(),
            (Self::Only(a), Self::Only(b)) => {
                Self::Only(a.iter().copied().filter(|k| b.contains(k)).collect())
            }
        }
    }

    pub(crate) fn allows(&self, parent: u64) -> bool {
        match self {
            Self::Hidden => false,
            Self::Glob => true,
            Self::Only(ids) => ids.contains(&parent),
        }
    }
}

#[derive(Debug, Deserialize)]
pub struct Rule {
    pub target: Mark,
    pub literal: Option<bool>,
    pub body: Instr,
}

pub struct Compiled {
    source: Factory,
    first: HashMap<Mark, [Option<usize>; 2]>,
    input: Rc<Domain>,
    now: Row,
    later: Summary,
}

impl Factory {
    pub fn compile(
        self,
        input: Domain,
        allows: &dyn Fn(&Instr, u64) -> bool,
    ) -> Result<Compiled, Error> {
        self.compile_shared(Rc::new(input), allows)
    }

    pub(super) fn compile_shared(
        self,
        input: Rc<Domain>,
        allows: &dyn Fn(&Instr, u64) -> bool,
    ) -> Result<Compiled, Error> {
        let action = self.action.infer(allows)?;
        let mut later = infer::body(&self.normal, &input, &action.values, None, allows)?;
        let mut first = HashMap::<Mark, [Option<usize>; 2]>::new();
        let mut now = action.row.clone();
        for (i, rule) in self.rules.iter().enumerate() {
            let parent = rule.target.parent;
            if !self.permit.allows(parent) {
                return Err(Error::Denied(parent));
            }
            let slots = first.entry(rule.target.clone()).or_default();
            let captured = match rule.literal {
                None => {
                    now.remove(&rule.target);
                    for slot in slots {
                        slot.get_or_insert(i);
                    }
                    infer::booleans()
                }
                Some(b) => {
                    slots[usize::from(b)].get_or_insert(i);
                    [Point::Bit(b)].into()
                }
            };
            // Even a shadowed body must type-check. Shallow k sees the
            // full action, independently of the residual row above.
            later.merge(infer::body(
                &rule.body,
                &input,
                &captured,
                Some(&action),
                allows,
            )?);
        }
        Ok(Compiled {
            source: self,
            first,
            input,
            now,
            later,
        })
    }
}

#[derive(Clone)]
pub struct Closure<'p> {
    body: &'p Instr,
    captured: Value,
    request: Option<Request<'p>>,
    input: &'p Domain,
}

impl<'p> Closure<'p> {
    /// External invocations check the argument. Compiled callers have
    /// discharged the same obligation during inference.
    pub fn call(&self, x: Value, fuel: usize) -> Outcome<'p> {
        if !self.input.contains(&x.point()) {
            return Outcome::Stuck;
        }
        self.invoke(x, fuel)
    }
    pub(super) fn invoke(&self, x: Value, fuel: usize) -> Outcome<'p> {
        self.body
            .enter(&self.captured, self.request.as_ref(), x, fuel)
    }
}

pub enum Creation<'p> {
    Ready(Closure<'p>),
    Forward(Forward<'p>),
    Stuck,
    Timeout,
}

#[derive(Clone)]
pub struct Forward<'p> {
    factory: &'p Compiled,
    request: Request<'p>,
}

impl<'p> Forward<'p> {
    pub fn mark(&self) -> &'p Mark {
        self.request.mark
    }
    pub fn payload(&self) -> bool {
        self.request.payload
    }
    pub fn resume(&self, i: u64, fuel: usize) -> Creation<'p> {
        self.factory.dispatch(self.request.resume(i, fuel))
    }
}

impl Compiled {
    pub fn immediate(&self) -> &Row {
        &self.now
    }
    pub fn latent(&self) -> &Summary {
        &self.later
    }
    pub fn create(&self, fuel: usize) -> Creation<'_> {
        self.dispatch(self.source.action.run(fuel))
    }
    fn dispatch<'p>(&'p self, event: Outcome<'p>) -> Creation<'p> {
        let (body, captured, request) = match event {
            Outcome::Returned(x) => (&self.source.normal, x, None),
            Outcome::Suspended(q) => {
                let Some(i) = self
                    .first
                    .get(q.mark)
                    .and_then(|slots| slots[usize::from(q.payload)])
                else {
                    return Creation::Forward(Forward {
                        factory: self,
                        request: q,
                    });
                };
                (&self.source.rules[i].body, Value::Bit(q.payload), Some(q))
            }
            Outcome::Timeout => return Creation::Timeout,
            Outcome::Stuck => return Creation::Stuck,
        };
        Creation::Ready(Closure {
            body,
            captured,
            request,
            input: &self.input,
        })
    }
}

pub type ResultStep<'p> = super::Interaction<Pause<'p>>;

#[derive(Clone)]
struct Context<'p> {
    code: &'p Program,
    index: usize,
    stack: Chain<Closure<'p>>,
}

#[derive(Clone)]
pub struct Pause<'p> {
    request: Request<'p>,
    ctx: Context<'p>,
}

impl<'p> Pause<'p> {
    pub fn mark(&self) -> &'p Mark {
        self.request.mark
    }
    pub fn payload(&self) -> bool {
        self.request.payload
    }
    pub fn resume(&self, i: u64, fuel: usize) -> ResultStep<'p> {
        self.ctx.clone().drive(self.request.resume(i, fuel), fuel)
    }
}

impl Program {
    pub fn summary(&self) -> &Summary {
        &self.summary
    }
    /// Fuel is per VM entry, including the first and resumed stages.
    pub fn run(&self, fuel: usize) -> ResultStep<'_> {
        let ctx = Context {
            code: self,
            index: 0,
            stack: Chain::default(),
        };
        let start = ctx.start(fuel);
        ctx.drive(start, fuel)
    }
}

impl<'p> Context<'p> {
    fn start(&self, fuel: usize) -> Outcome<'p> {
        self.code
            .functions
            .get(self.index)
            .map_or(&self.code.argument, |f| &f.source.action)
            .run(fuel)
    }
    fn drive(mut self, mut event: Outcome<'p>, fuel: usize) -> ResultStep<'p> {
        while let Some(f) = self.code.functions.get(self.index) {
            match f.dispatch(event) {
                Creation::Ready(c) => {
                    self.stack = self.stack.cons(c);
                    self.index += 1;
                    event = self.start(fuel);
                }
                Creation::Forward(Forward { request, .. }) => {
                    return ResultStep::Suspended(Pause { request, ctx: self });
                }
                Creation::Stuck => return ResultStep::Stuck,
                Creation::Timeout => return ResultStep::Timeout,
            }
        }
        loop {
            match event {
                Outcome::Returned(x) => {
                    let Some((c, rest)) = self.stack.uncons() else {
                        return ResultStep::Returned(x);
                    };
                    event = c.invoke(x, fuel);
                    self.stack = rest;
                }
                Outcome::Suspended(request) => {
                    return ResultStep::Suspended(Pause { request, ctx: self });
                }
                Outcome::Stuck => return ResultStep::Stuck,
                Outcome::Timeout => return ResultStep::Timeout,
            }
        }
    }
}
