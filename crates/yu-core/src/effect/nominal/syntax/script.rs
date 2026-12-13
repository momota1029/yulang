//! Specialize closed scripts with known product shapes into ordered
//! UnionFlow cells. The host only sees committed output and root slots.
use super::{Cause, Diagnostic, K, Node, Prelude, error, identifier, one, tokens, unsupported};
use crate::{
    fatal::Exit,
    interval::Base,
    recursive::branch::{Binding, Expr, Function, Op, Outcome, Program, Step, Union, Value},
};
use std::{collections::HashMap, io, rc::Rc, sync::Arc};

mod attached;
mod bindings;
mod control;
mod expression;
mod flow;
mod junction;
mod labels;
mod product;
mod registers;

pub struct Script {
    code: Program,
    steps: Vec<Step>,
    publish: Vec<Event>,
}

#[derive(Debug)]
pub enum RunError {
    Io(io::Error),
    Abort(Arc<str>),
    Timeout,
    InvalidImage,
}

impl Script {
    pub fn control_words(&self) -> usize {
        self.steps.len()
    }

    /// Run the complete checked image. No I/O occurs while specializing.
    pub fn run(&self, out: &mut impl io::Write, depth: usize) -> Result<Vec<String>, RunError> {
        let mut roots = Vec::new();
        let mut failure = None;
        let result = self.code.run_script(&self.steps, depth, |index, value| {
            match self.publish.get(index)? {
                Event::Private => (),
                Event::Root => roots.push(value.to_string()),
                Event::ScalarRoot => roots.push(match value {
                    Value::Text(t) => format!("{t:?}"),
                    _ => value.to_string(),
                }),
                Event::Write => {
                    let Value::Text(s) = value else { return None };
                    if let Err(e) = out.write_all(s.as_bytes()) {
                        failure = Some(RunError::Io(e));
                        return None;
                    }
                }
            }
            Some(())
        });
        match result {
            Some(Exit::Return(Outcome::Value(_))) => Ok(roots),
            Some(Exit::Return(Outcome::Timeout)) => Err(RunError::Timeout),
            Some(Exit::Abort(msg)) => Err(RunError::Abort(msg)),
            _ => Err(failure.unwrap_or(RunError::InvalidImage)),
        }
    }
}

impl Prelude {
    pub fn compile_script(&self, text: Arc<str>) -> Result<Script, Diagnostic> {
        let root = self.parse(text)?;
        let mut d = Driver {
            lib: self,
            library: self.recursive_library(&root)?,
            cells: Vec::new(),
            publish: Vec::new(),
            globals: Env::default(),
            shapes: HashMap::new(),
            attached: attached::Catalog::default(),
            methods: HashMap::new(),
            casts: HashMap::new(),
            depth: 0,
            junction: None,
            conditions: Vec::new(),
            labels: Vec::new(),
            steps: Vec::new(),
        };
        if self.standard_junction {
            d.load_junction()?;
        }
        let console = self.parse(include_str!("../../../../../../lib/std/io/console.yu").into())?;
        for item in console.children() {
            if item.kind() == K::ActDeclaration
                && item
                    .children()
                    .next()
                    .and_then(|n| identifier(&n).ok())
                    .as_deref()
                    == Some("out")
            {
                continue;
            }
            d.declare(&item)?;
        }
        let fmt = self.parse(include_str!("../../../../../../lib/std/core/fmt.yu").into())?;
        let display = one(&fmt, K::RoleDeclaration)?;
        let body = display.last_child().ok_or_else(|| unsupported(&display))?;
        for stmt in body.children().filter(|n| n.kind() == K::Statement) {
            let item = one(&stmt, K::BindingStatement)?;
            if item.children().any(|n| n.kind() == K::BindingBody) {
                d.method(&item, "")?;
            }
        }
        // The visible role and companion declarations belong to the entire
        // file. Runtime bindings still execute in their original order.
        let mut structures = Vec::new();
        let mut statements = Vec::new();
        for item in root.children() {
            match item.kind() {
                K::RoleDeclaration => d.attached.declare(&item)?,
                K::StructDeclaration => structures.push(item),
                _ => statements.push(item),
            }
        }
        for structure in structures {
            d.declare(&structure)?;
        }
        for item in statements {
            if matches!(item.kind(), K::OperatorChain | K::ForStatement) {
                let value = d.expr(&mut Env::default(), &item)?;
                if let Data::Inferred(expr) = value {
                    d.push(expr, Event::ScalarRoot);
                } else {
                    d.push(value.render(&item, true)?, Event::Root);
                }
            } else {
                d.declare(&item)?;
            }
        }
        let slots: Vec<_> = (0..d.cells.len()).map(Binding::Value).collect();
        let f = Function {
            bindings: d.cells,
            body: Expr::Literal(Value::Bit(false)),
        };
        d.library.functions.insert(0, f);
        d.library.sites.insert(0, root.clone());
        let code = Program::closed(d.library.functions, &slots)
            .map_err(|e| error(&d.library.sites[e.function], Cause::Branch(e.error)))?;
        if !code.check_steps(&d.steps) {
            return Err(mismatch(&root));
        }
        Ok(Script {
            code,
            publish: d.publish,
            steps: d.steps,
        })
    }
}

type Check<T> = Result<T, Diagnostic>;
use flow::Env;
type Fields = HashMap<String, Data>;

#[derive(Clone)]
enum Data {
    Scalar(Base, Expr),
    // A scalar supplied by a call whose SCC is solved with the whole image.
    Inferred(Expr),
    Tuple(Rc<[Data]>),
    List(Rc<[Data]>),
    Record(Option<String>, Rc<Fields>),
    // Non-fallthrough. A direct abort also has a scalar expression of
    // type never for constraints in an enclosing operand.
    Never(Option<Expr>),
    Label(labels::Label),
    Cell(Rc<Data>),
    Lambda(Rc<Env>, String, Node),
    Range(flow::Range),
    Function(Rc<bindings::Definition>),
    Callback(Rc<bindings::Definition>, Rc<Env>),
    Symbol(String, Option<Rc<Data>>),
}

enum Event {
    Private,
    Root,
    ScalarRoot,
    Write,
}

struct Driver<'a> {
    lib: &'a Prelude,
    library: super::branch::recursion::Library,
    cells: Vec<Expr>,
    publish: Vec<Event>,
    globals: Env,
    shapes: HashMap<String, Rc<attached::Shape>>,
    attached: attached::Catalog,
    methods: HashMap<(String, String), Rc<bindings::Definition>>,
    casts: HashMap<(String, String), (String, Node)>,
    depth: usize,
    junction: Option<junction::Family>,
    conditions: Vec<junction::Boundary>,
    labels: Vec<flow::Region>,
    steps: Vec<Step>,
}

impl Driver<'_> {
    fn push(&mut self, expr: Expr, event: Event) -> Expr {
        self.steps.push(Step::Eval(self.cells.len()));
        self.cells.push(expr);
        self.publish.push(event);
        Expr::Read(self.cells.len())
    }

    fn inferred(&mut self, expr: Expr) -> Data {
        Data::Inferred(self.push(expr, Event::Private))
    }

    fn store(&mut self, ty: Base, expr: Expr) -> Data {
        Data::Scalar(ty, self.push(expr, Event::Private))
    }

    fn lookup(&self, env: &Env, name: &str, site: &Node) -> Check<Data> {
        env.get(name)
            .or_else(|| self.globals.get(name))
            .cloned()
            .ok_or_else(|| error(site, Cause::Unknown(name.into())))
    }
}

fn mismatch(site: &Node) -> Diagnostic {
    error(site, Cause::InconsistentTypes)
}

fn single(n: &Node) -> Check<Node> {
    let mut ns = n.children();
    let x = ns.next().ok_or_else(|| unsupported(n))?;
    if ns.next().is_some() {
        return Err(unsupported(n));
    }
    Ok(x)
}
