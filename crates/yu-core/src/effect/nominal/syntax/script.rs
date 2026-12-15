//! Specialize closed scripts with known product shapes into ordered
//! UnionFlow cells. The host only sees committed output and root slots.
use super::{Cause, Diagnostic, K, Node, Prelude, error, identifier, one, tokens, unsupported};
use crate::{
    fatal::Exit,
    interval::Base,
    recursive::branch::{
        Binding, Expr, Function, Op, Outcome, Program, Step, Union, Value, WordPlan, handlers::Kind,
    },
};
use std::{collections::HashMap, io, rc::Rc, sync::Arc};

mod apply;
mod attached;
use attached::Arithmetic;
pub(super) use attached::fold_contract;
pub(super) use attached::num_contract;
mod bindings;
mod centers;
pub(super) mod console;
mod control;
mod effects;
mod host;
use effects::Tag;
pub use host::Host;
pub(super) mod exports;
mod expression;
pub use exports::Types;
mod flow;
mod fold;
mod junction;
mod labels;
mod lambda;
mod layout;
mod linked;
mod lists;
mod patterns;
mod poly;
mod product;
pub(super) use product::record_literal;
mod references;
mod registers;
mod rows;
pub use rows::{Activation, Scheme};
mod rule;
pub(super) mod text;
mod weak;
#[cfg(test)]
mod word_tests;

pub struct Script {
    #[cfg(test)]
    prerequisites: Option<attached::table::Report>,
    #[cfg(test)]
    recursive_report: Option<Box<str>>,
    #[cfg(test)]
    method_reports: Vec<Box<str>>,
    schemes: Vec<(String, Arc<Scheme>)>,
    code: Program,
    flow: Flow,
    words: Option<WordPlan>,
    host_sites: HashMap<usize, host::Location>,
}

enum Flow {
    Ordered(Vec<console::Observation>),
    Control {
        steps: Vec<Step>,
        publish: Vec<Event>,
    },
}

#[derive(Debug)]
pub enum RunError {
    Io(io::Error),
    Abort(Arc<str>),
    Timeout,
    InvalidImage,
}

fn display(value: &Value) -> String {
    match value {
        Value::Text(t) => format!("{t:?}"),
        _ => value.to_string(),
    }
}

impl Script {
    fn new(code: Program, flow: Flow) -> Self {
        let steps = match &flow {
            Flow::Ordered(_) => &[][..],
            Flow::Control { steps, .. } => steps.as_slice(),
        };
        let words = WordPlan::prepare(&code, steps);
        Self {
            code,
            flow,
            words,
            schemes: Vec::new(),
            host_sites: HashMap::new(),
            #[cfg(test)]
            method_reports: Vec::new(),
            #[cfg(test)]
            prerequisites: None,
            #[cfg(test)]
            recursive_report: None,
        }
    }

    /// Public function types in declaration order, including shared weak bindings.
    pub fn schemes(&self) -> &[(String, Arc<Scheme>)] {
        &self.schemes
    }

    pub fn control_words(&self) -> usize {
        match &self.flow {
            Flow::Ordered(_) => self.code.initializer_count(),
            Flow::Control { steps, .. } => steps.len(),
        }
    }

    /// Run the complete checked image. No I/O occurs while specializing.
    pub fn run(&self, out: &mut impl io::Write, depth: usize) -> Result<Vec<String>, RunError> {
        self.run_with_host(out, depth, Host::Native)
    }

    /// Select terminal capability providers for this execution only.
    /// A user handler can intercept requests even without a provider.
    pub fn run_with_host(
        &self,
        out: &mut impl io::Write,
        depth: usize,
        host: Host,
    ) -> Result<Vec<String>, RunError> {
        let mut roots = Vec::new();
        let mut failure = None;
        let mut terminal_failure = None;
        let result = match &self.flow {
            Flow::Ordered(observed) => {
                let mut next = observed.iter().peekable();
                let mut emit = |index, tag: Option<crate::effect::nominal::Key>, value: &Value| {
                    if let Some(event) = next.next_if(|e| e.index() == index) {
                        if matches!(event, console::Observation::Write(_)) {
                            let Value::Text(s) = value else { return None };
                            if let Err(e) = host.write(out, s) {
                                failure = Some(e);
                                return None;
                            }
                            roots.push("()".to_owned());
                            return Some(());
                        }
                        roots.push(if let Some(key) = tag {
                            let layout = self.code.image().layout(key.owner)?;
                            let (variant, port) = layout.variants.get(key.tag)?;
                            if *port == 0 {
                                format!("{}::{variant}", layout.name)
                            } else {
                                format!("{}::{variant} {}", layout.name, display(value))
                            }
                        } else {
                            display(value)
                        });
                    }
                    Some(())
                };
                if let Some(words) = &self.words {
                    words.run(&self.code, None, depth, |_| true, |i, v| emit(i, None, v))
                } else {
                    self.code.observe(depth, emit)
                }
            }
            Flow::Control { steps, publish } => {
                let mut emit = |index: Option<usize>, value: &Value| {
                    let event = match index {
                        Some(i) => publish.get(i)?,
                        None => &Event::Write,
                    };
                    match event {
                        Event::Pending(_) => return None,
                        Event::Private | Event::List | Event::Opaque(_) => (),
                        Event::Root => roots.push(value.to_string()),
                        Event::ScalarRoot => roots.push(display(value)),
                        Event::Write => {
                            let Value::Text(s) = value else { return None };
                            if let Err(e) = host.write(out, s) {
                                failure = Some(e);
                                return None;
                            }
                        }
                    }
                    Some(())
                };
                if let Some(words) = &self.words {
                    words.run(
                        &self.code,
                        Some(steps),
                        depth,
                        |i| !matches!(publish[i], Event::Private | Event::List | Event::Opaque(_)),
                        |i, v| emit(Some(i), v),
                    )
                } else {
                    self.code.run_script(
                        steps,
                        depth,
                        |pc, request| match host.serve(request, self.host_sites.get(&pc)) {
                            Ok(value) => Some(value),
                            Err(e) => {
                                terminal_failure = Some(e);
                                None
                            }
                        },
                        emit,
                    )
                }
            }
        };
        if let Some(e) = terminal_failure {
            return Err(e);
        }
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
        self.compile_at(text, None, false)
    }

    pub fn compile_at(
        &self,
        text: Arc<str>,
        file: Option<&std::path::Path>,
        test: bool,
    ) -> Result<Script, Diagnostic> {
        self.compile_reporting(text, file, test, None)
    }

    /// Render available public types from the same compilation as the image.
    pub fn inspect_script(&self, text: Arc<str>) -> Result<(Script, Types), Diagnostic> {
        self.inspect_at(text, None)
    }

    pub fn inspect_at(
        &self,
        text: Arc<str>,
        file: Option<&std::path::Path>,
    ) -> Result<(Script, Types), Diagnostic> {
        let mut report = Vec::new();
        let script = self.compile_reporting(text, file, false, Some(&mut report))?;
        Ok((script, report))
    }

    fn compile_reporting(
        &self,
        text: Arc<str>,
        file: Option<&std::path::Path>,
        test: bool,
        mut report: Option<&mut Types>,
    ) -> Result<Script, Diagnostic> {
        let super::surface::Surface {
            root,
            handlers,
            flow,
            time,
            files,
        } = self.surface(text)?;
        let link = root
            .children()
            .any(super::modules::needs_link)
            .then(|| super::modules::Link::collect(self, &root, file, test))
            .transpose()?;
        let aliases = super::aliases::Aliases::collect(&root)?;
        let mut schemes = Vec::new();
        let unresolved = match self.ordered_program(
            &root,
            link.as_ref(),
            &aliases,
            report.as_deref_mut(),
            &mut schemes,
        ) {
            Ok((code, roots)) => {
                let mut script = Script::new(code, Flow::Ordered(roots));
                script.schemes = schemes;
                return Ok(script);
            }
            Err(Diagnostic {
                cause: Cause::Unsupported(_),
                ..
            }) => None,
            Err(e) if matches!(e.cause, Cause::Unknown(_)) => Some(e),
            Err(e) => return Err(e),
        };
        let mut d = self.driver()?;
        self.prepare_interfaces()?;
        d.effects.intercept_output = link.is_some();
        d.types.aliases = aliases.clone();
        d.attached.aliases = aliases;
        if link.is_none() {
            d.library = self.recursive_library(&root, &d.types)?;
        }
        if test {
            let testing =
                self.parse(include_str!("../../../../../../lib/std/testing.yu").into())?;
            for item in testing.children() {
                d.declare(&item)?;
            }
        }
        d.link = link.as_ref();
        let imports = |path: &str| {
            root.children().any(|item| {
                item.kind() == K::UseDeclaration
                    && super::declarations::glob(&item).as_deref() == Ok(path)
            })
        };
        if self.standard_num || imports("std::num") {
            self.num_contract()?;
            d.attached.open_num();
        }
        if self.standard_fold || imports("std::data::fold") {
            self.fold_contract()?;
            d.attached.open_fold();
        }
        // The declaration and list implementation are validated together
        // by build/index.rs, including the associated type and failure arm.
        d.attached.index = self.standard_index || imports("std::list");
        if self.standard_junction || imports("std::control::junction") {
            d.load_junction()?;
        }
        if self.standard_nondet || imports("std::control::nondet") {
            d.load_nondet()?;
        }
        if (self.standard_flow || imports("std::control::flow")) && (link.is_some() || flow) {
            d.load_flow()?;
        }
        // Row annotations and handler patterns need the same nominal
        // declarations as expressions, before the first group is solved.
        if files {
            d.load_library("std::io::file")?;
        }
        if time {
            d.load_library("std::time")?;
        }
        if let Some(link) = &link {
            for path in &link.libraries {
                d.load_library(path)?;
            }
        }
        if let Some(e) = unresolved
            && let Cause::Unknown(id) = &e.cause
            && d.globals.get(id).is_none()
            && !self.escapes.handlers.contains_key(id)
            && !self.exports.opens_constructor(id)
            && !(d.link.is_some() && (d.implicit_namespace(id) || id == "std"))
        {
            return Err(e);
        }
        // The visible role and companion declarations belong to the entire
        // file. Runtime bindings still execute in their original order.
        let mut roles = Vec::new();
        let mut structures = Vec::new();
        let mut implementations = Vec::new();
        let mut statements = Vec::new();
        let headers = link.iter().flat_map(|l| l.headers.iter().cloned());
        for item in headers.chain(super::modules::Link::stream(link.as_ref(), &root)) {
            match item.kind() {
                _ if super::aliases::declaration(&item) => continue,
                K::ErrorDeclaration => {
                    d.effects
                        .catalog
                        .error_decl(&item, &d.types, self.exports.acts.len())?
                }
                K::ActDeclaration => {
                    d.effects.catalog.declare(
                        &item,
                        &d.types,
                        self.exports.acts.len(),
                        d.link.map(|_| statements.len()),
                    )?;
                    if d.link.is_some() {
                        statements.push(item);
                    }
                }
                K::EnumDeclaration if link.is_none() => d.types.declare(&item)?,
                K::UseDeclaration
                    if link.is_none()
                        && let Some(path) = d.bundled.imports.library(self, &item)? =>
                {
                    d.load_library(path)?;
                }
                K::UseDeclaration
                    if link.is_none()
                        && super::declarations::glob(&item)
                            .is_ok_and(|name| d.types.owner(&name).is_some()) =>
                {
                    d.types.declare(&item)?
                }
                K::RoleDeclaration => roles.push(item),
                K::StructDeclaration => structures.push(item),
                K::ImplDeclaration => implementations.push(item),
                _ => statements.push(item),
            }
        }
        if link.is_none() && d.bundled.imports.has_named() {
            for item in statements
                .iter()
                .filter(|i| i.kind() == K::BindingStatement)
            {
                if let Some(pat) = item.first_child().and_then(|h| h.first_child()) {
                    for name in super::binders::names(&pat)? {
                        if d.bundled.imports.conflicts(&name) {
                            return Err(error(&pat, Cause::Duplicate(name)));
                        }
                    }
                }
            }
        }
        if handlers || link.is_some() {
            d.check_arms(super::modules::Link::stream(link.as_ref(), &root));
        }
        d.effects.catalog.link_errors()?;
        d.infer_host_wrappers()?;
        d.link_companions()?;
        for role in roles {
            d.attached.declare(&role, &d.effects.catalog)?;
        }
        for structure in structures {
            d.declare(&structure)?;
        }
        for item in implementations {
            d.attached.implement(&d.shapes, &item, &d.effects.catalog)?;
        }
        let mut group = Vec::new();
        let mut open = Vec::new();
        let mut public = Vec::new();
        let inspect = report.is_some();
        let mut headers = d.linked_headers(&statements)?;
        let mut deferred = Vec::new();
        let mut initialized = false;
        for (i, item) in statements.into_iter().enumerate() {
            if item.kind() == K::ActDeclaration {
                continue;
            }
            let position = d.link.map(|_| i);
            if let Some((label, value)) = headers.get_mut(i).and_then(Option::take) {
                if let Some(f) = value.row_definition()
                    && f.inferred.get().is_none()
                {
                    deferred.push(f.clone());
                }
                if let Data::Function(f) = &value
                    && f.scheme.is_some()
                {
                    group.push(f.clone());
                }
                if let Some(name) = label {
                    public.push((name, value));
                }
                continue;
            }
            // Install consecutive function headers before checking their
            // bodies. A value initializer still sees its original scope.
            if item.kind() == K::BindingStatement && super::modules::function(&item) {
                let (name, value) = d.binding(&mut Env::at(position), &item, None)?;
                let label = exports::public_name(&item, &name, None);
                let key = name;
                if d.globals.get(&key).is_some() {
                    d.infer_before_initializers(&mut open, &mut deferred)?;
                    d.define_group(&mut group)?;
                }
                // Private handlers participate in the same SCC as their
                // callers. Only the public interface depends on the label.
                if key != "_"
                    && let Some(f) = value.row_definition()
                {
                    open.push(f.clone());
                }
                if let Data::Function(f) = &value
                    && f.scheme.is_some()
                {
                    group.push(f.clone());
                }
                if key != "_" {
                    if let Some(label) = label {
                        public.push((label, value.clone()));
                    }
                    d.globals.insert(key, value);
                }
                continue;
            }
            d.infer_before_initializers(&mut open, &mut deferred)?;
            d.define_group(&mut group)?;
            d.check_root(&item, position)
                .map_err(|e| d.locate(&item, e))?;
            if matches!(
                item.kind(),
                K::OperatorChain | K::ForStatement | K::PostfixIfExpression
            ) {
                let value = d
                    .expr(&mut Env::at(position), &item)
                    .map_err(|e| d.locate(&item, e))?;
                if let Data::Inferred(expr, _) = value {
                    d.push(expr, Event::ScalarRoot);
                } else {
                    let text = d
                        .render(&value, &item, true)
                        .map_err(|e| d.locate(&item, e))?;
                    d.push(text, Event::Root);
                }
            } else if let Some(link) = d.link {
                let (name, value) = d
                    .binding(&mut Env::at(position), &item, None)
                    .map_err(|e| link.locate(&item, e))?;
                initialized = true;
                if let Some(label) = exports::public_name(&item, &name, Some(link.at(i))) {
                    public.push((label, value.clone()));
                }
                d.globals.insert(link.at(i).key(), value);
            } else {
                d.declare(&item)?;
                if exports::public(&item) {
                    exports::snapshot(&item, &d.globals, &mut public);
                }
            }
        }
        if link.is_none() && !deferred.is_empty() {
            // A deferred component can have callers after the last
            // initializer. Resolve the remaining dependency graph once.
            deferred.append(&mut open);
            d.infer_rows(&mut deferred)?;
        } else {
            d.infer_rows(&mut open)?;
        }
        d.define_group(&mut group)?;
        if initialized {
            // A computed capture can supply a type after its initializer.
            // Retry only components which could not yet be generalized.
            d.infer_rows(&mut deferred)?;
        }
        // Calls check the open body before specialization. Check every
        // remaining member, including unused or overlapping instances.
        #[cfg(test)]
        let recursive_report = d.recursive_report();
        #[cfg(test)]
        let report_bodies = d.attached.bodies.clone();
        for body in std::mem::take(&mut d.attached.bodies) {
            d.check_method_body(&body)?;
        }
        #[cfg(test)]
        let prerequisites = d.prerequisite_table(&report_bodies);
        d.effects.closed()?;
        let flow = d.resolve_ports(&root)?;
        d.resolve_layouts()?;
        d.resolve_centers(&root)?;
        d.library.complete()?;
        d.stored.finish(&root, &public)?;
        let inferred = public
            .iter()
            .filter_map(|(name, value)| Some((name.clone(), d.stored.public(value)?)))
            .collect();
        let exposed = if inspect {
            exports::project(public, &d.library, &d.stored)
        } else {
            Vec::new()
        };
        let slots: Vec<_> = (0..d.cells.len()).map(Binding::Value).collect();
        let f = Function {
            bindings: d.cells,
            body: Expr::Literal(Value::Bit(false)),
        };
        d.library.functions.insert(0, f);
        d.library.sites.insert(0, root.clone());
        let links = crate::recursive::branch::Links {
            equal: d.weak.ties,
            flow,
        };
        let code = Program::closed(d.library.functions, &slots, links)
            .map_err(|e| error(&d.library.sites[e.function], Cause::Branch(e.error)))?;
        if !code.check_steps(&mut d.steps, |i| Event::kind(&d.publish, i)) {
            return Err(mismatch(&root));
        }
        if let Some(report) = report {
            exports::finish(report, exposed, &code);
        }
        let mut script = Script::new(
            code,
            Flow::Control {
                steps: d.steps,
                publish: d.publish,
            },
        );
        script.schemes = inferred;
        script.host_sites = d.effects.host_sites;
        #[cfg(test)]
        {
            script.method_reports = d.method_reports;
            script.recursive_report = recursive_report;
            script.prerequisites = prerequisites.map(|table| attached::table::Report {
                table,
                queries: d.prerequisite_reports,
                calls: d.dictionary_calls,
                packets: d.effects.packets,
            });
        }
        Ok(script)
    }
}

type Check<T> = Result<T, Diagnostic>;
use flow::Env;
type Fields = HashMap<String, Data>;

#[derive(Clone)]
enum Data {
    // An abstract parameter has no inspectable representation in its body.
    Abstract(usize),
    Scalar(Base, Expr),
    // A scalar supplied by a call whose SCC is solved with the whole image.
    // A control join may already have a unique upper tag even when
    // the selected value still has the narrower representation.
    Inferred(Expr, Option<Base>),
    Tuple(Rc<[Data]>),
    List(Rc<[Data]>),
    Sequence(usize),
    // A nonempty, statically known product of equal-length list registers.
    Columns(lists::Columns),
    Pending(usize),
    Record(Option<String>, Rc<Fields>),
    // A field of a structural record. Its payload may be unwritten
    // until its presence flag succeeds (ScriptFieldJoin).
    Optional(Rc<(Data, Data)>),
    // Non-fallthrough. A direct abort also has a scalar expression of
    // type never for constraints in an enclosing operand.
    Never(Option<Expr>),
    Label(labels::Label),
    Cell(Rc<references::Reference>),
    Lambda(Rc<Env>, Node, usize),
    Fold(Rc<fold::Partial>),
    // The receiver can be supplied before the key that selects the impl.
    Keyed(Rc<Data>, Option<Node>),
    Arithmetic(Arithmetic, Rc<Data>),
    Restricted(usize, Rc<Data>),
    Continuation(Rc<Env>, Node, Node),
    Range(flow::Range),
    Operation(usize, Node),
    Handler(Rc<effects::Template>, Option<Rc<effects::Bound>>),
    Callback(Rc<effects::Callback>),
    Computation(Rc<effects::Computation>),
    Resume(Rc<effects::Resumption>),
    Queue(usize),
    Closure(usize),
    Variant(usize, Option<Rc<effects::Visibility>>),
    Parser(Arc<crate::recursive::branch::recognizer::Rule>),
    Function(Rc<bindings::Definition>),
    Partial(Rc<apply::Partial>),
    Symbol(Tag, Option<Rc<Data>>),
}

enum Event {
    Private,
    Pending(usize),
    Opaque(Kind),
    List,
    Root,
    ScalarRoot,
    Write,
}

struct Driver<'a> {
    #[cfg(test)]
    prerequisite_reports: Vec<String>,
    #[cfg(test)]
    dictionary_calls: Vec<attached::table::Call>,
    #[cfg(test)]
    method_reports: Vec<Box<str>>,
    lib: &'a Prelude,
    library: super::branch::recursion::Library,
    types: super::declarations::Scope,
    link: Option<&'a super::modules::Link>,
    cells: Vec<Expr>,
    publish: Vec<Event>,
    globals: Env,
    call_plans: HashMap<Node, bool>,
    buffered_plans: HashMap<Node, bool>,
    method_plans: HashMap<Node, usize>,
    display_plans: std::collections::HashSet<Node>,
    keyed_plans: std::collections::HashSet<Node>,
    shapes: HashMap<String, Rc<attached::Shape>>,
    attached: attached::Catalog,
    methods: HashMap<(String, String), Rc<bindings::Definition>>,
    bundled: text::Modules,
    casts: HashMap<(String, String), (String, Node)>,
    depth: usize,
    region: Rc<()>,
    next_cell: usize,
    weak: weak::Groups,
    stored: rows::Store,
    effects: effects::Effects,
    layouts: layout::Layouts,
    list_writers: HashMap<usize, lists::Writer>,
    list_links: Vec<(usize, usize)>,
    junction: Option<junction::Family>,
    loops: Option<flow::Family>,
    conditions: Vec<junction::Boundary>,
    labels: Vec<flow::Region>,
    steps: Vec<Step>,
}

impl Event {
    fn kind(events: &[Self], i: usize) -> Kind {
        match events.get(i) {
            Some(Event::Opaque(kind)) => *kind,
            Some(Event::List) => Kind::List,
            _ => Kind::Scalar,
        }
    }
}
impl Driver<'_> {
    fn push(&mut self, expr: Expr, event: Event) -> Expr {
        self.steps.push(Step::Eval(self.cells.len()));
        self.cells.push(expr);
        self.publish.push(event);
        Expr::Read(self.cells.len())
    }

    fn inferred(&mut self, expr: Expr) -> Data {
        Data::Inferred(self.push(expr, Event::Private), None)
    }

    fn store(&mut self, ty: Base, expr: Expr) -> Data {
        Data::Scalar(ty, self.push(expr, Event::Private))
    }

    fn locate(&self, site: &Node, d: Diagnostic) -> Diagnostic {
        match self.link {
            Some(l) => l.locate(site, d),
            None => d,
        }
    }

    fn lookup(&self, env: &Env, name: &str, site: &Node) -> Check<Data> {
        self.lookup_value(env, name, site)?
            .ok_or_else(|| error(site, Cause::Unknown(name.into())))
    }

    // Consult lexical bindings and resolved module keys before considering
    // implicit constructors or prefix projections from the prelude.
    fn lookup_value(&self, env: &Env, name: &str, site: &Node) -> Check<Option<Data>> {
        if let Some(x) = env.get(name) {
            return Ok(Some(x.clone()));
        }
        Ok(self.lookup_global(env, name, site)?.cloned())
    }

    fn lookup_global(&self, env: &Env, name: &str, site: &Node) -> Check<Option<&Data>> {
        self.global_at(env.position, name, site)
    }

    fn global_at(&self, position: Option<usize>, name: &str, site: &Node) -> Check<Option<&Data>> {
        if let Some(value) = self.bundled.local(name, site) {
            return Ok(Some(value));
        }
        if let Some(at) = position.and_then(|p| self.link.map(|l| l.at(p)))
            && let Some(key) = at.lookup(name, site)?
        {
            return self
                .globals
                .get(&key)
                .or_else(|| self.bundled.imported(&key))
                .map(Some)
                .ok_or_else(|| error(site, Cause::BeforeInitialization(name.into())));
        }
        if let Some(key) = self.bundled.imports.named(name) {
            return Ok(self.bundled.imported(key));
        }
        if let Some(value) = self.globals.get(name) {
            return Ok(Some(value));
        }
        Ok(self
            .bundled
            .imports
            .lookup(name, site)?
            .and_then(|key| self.bundled.imported(key)))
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
