//! Specialize closed scripts with known product shapes into ordered
//! UnionFlow cells. The host only sees committed output and root slots.
use super::access::{Access, Bands};
use super::{
    Cause, Diagnostic, K, Node, Prelude, error, has_tokens, identifier, identifier_text,
    identifier_token, one, plain_identifier, spellings, tokens, unsupported,
};
use super::{OriginKind, ShapeMismatch, TypeOrigin, TypeOrigins};
use crate::{
    fatal::Exit,
    interval::Base,
    recursive::branch::{
        CallPlan, Expr, Function, Memo, Op, Outcome, Program, Step, Tape, Union, Value, WordPlan,
        handlers::{ArgSource, Arguments, Kind},
    },
};
use std::{collections::HashMap, io, rc::Rc, sync::Arc};

mod ambiguity;
mod apply;
mod attached;
pub use ambiguity::Warning;
use attached::Arithmetic;
pub(super) use attached::fold_contract;
pub(super) use attached::operator_contract;
mod bindings;
#[cfg(not(target_family = "wasm"))]
mod cache;
#[cfg(not(target_family = "wasm"))]
pub(super) use cache::syntax as cached_syntax;
#[cfg(not(target_family = "wasm"))]
static STANDARD_HEADERS: &[u8] = include_bytes!(concat!(env!("OUT_DIR"), "/standard.headers"));
mod casts;
use casts::Casts;
mod centers;
mod console;
mod control;
pub mod cps;
mod deferred;
mod demand;
#[cfg(not(target_family = "wasm"))]
pub mod documentation;
pub use deferred::DeferredBoxes;
#[cfg(all(feature = "pdf", not(target_arch = "wasm32")))]
pub(crate) use deferred::FrozenBoxes;
pub use demand::{RunInput, RunTarget, ScriptError};
pub mod editor;
mod effects;
mod host;
use effects::Tag;
pub use host::Host;
#[cfg(not(target_family = "wasm"))]
pub use host::with_window_host;
pub(super) mod exports;
mod expression;
pub use exports::Types;
mod arrays;
mod dense;
mod flow;
mod fold;
mod formals;
mod junction;
mod kinds;
mod labels;
mod lambda;
mod layout;
mod linked;
mod lists;
mod patterns;
mod poly;
mod product;
pub(super) mod result_members;
pub(super) use bindings::parameter_pattern;
pub(super) use product::record_literal;
mod document;
mod manuscript;
mod origin;
pub use document::ManuscriptSession;
use origin::Entry;
mod references;
mod registers;
mod render;
mod shapes;
pub use render::{PrintInputs, PrintJob};
mod rows;
pub(super) use rows::LibrarySchemes;
pub use rows::{Activation, EditError, Incremental, InferenceStats, Scheme};
mod rule;
mod scalar_calls;
mod symbols;
mod test_runner;
pub use test_runner::{TestBinding, TestSuite};
pub(super) mod text;
#[cfg(test)]
mod tree_tests;
mod weak;
#[cfg(test)]
mod word_tests;

enum TypeReport<'a> {
    Public(&'a mut Types),
    #[cfg(not(target_family = "wasm"))]
    Standard(&'a mut documentation::Standard),
}

enum Inspection<'a> {
    CellLayouts(
        &'a std::cell::RefCell<references::Layouts>,
        &'a rows::LayoutHeaders,
        bool,
    ),
    Cps(cps::Target<'a>),
    Public(&'a mut Types),
    Check(Option<TypeReport<'a>>),
    Editor(
        Option<&'a mut editor::Analysis>,
        &'a editor::Members,
        Option<cps::Target<'a>>,
    ),
    Completion(&'a editor::Members),
}

enum Reuse<'a, 'b> {
    Components(&'a mut rows::Revision<'b>),
    Document(&'a mut document::Inputs),
    Items(&'a [Node]),
    #[cfg(all(feature = "pdf", not(target_family = "wasm")))]
    Print(&'a cache::print::Capture, Option<&'a mut document::Inputs>),
    Editor(&'a mut rows::CheckedHeaders),
}

pub struct Script {
    #[cfg(test)]
    constant_hits: usize,
    #[cfg(test)]
    prerequisites: Option<attached::table::Report>,
    #[cfg(test)]
    recursive_report: Option<Box<str>>,
    #[cfg(test)]
    method_reports: Vec<Box<str>>,
    schemes: exports::Signatures,
    external_values: std::collections::HashSet<String>,
    warnings: Vec<Warning>,
    code: Program,
    steps: Tape,
    emissions: Box<[Emission]>,
    // The compiler's replay and certificate tests also inspect the
    // exact register kinds after checking.
    #[cfg(test)]
    publish: Vec<Event>,
    words: Option<WordPlan>,
    word_calls: Option<Box<CallPlan>>,
    memo: Option<Box<std::cell::RefCell<SessionMemo>>>,
    #[cfg(all(feature = "pdf", not(target_arch = "wasm32")))]
    frozen_revision: std::cell::OnceCell<Arc<()>>,
    host_sites: HashMap<usize, host::Location>,
    render_sources: Vec<super::SourceFile>,
    #[cfg(all(feature = "pdf", not(target_arch = "wasm32")))]
    panel_calls: Vec<document::panels::Call>,
}

#[derive(Default)]
struct SessionMemo {
    vm: Memo,
    arguments: Arguments,
    shapes: shapes::Cache,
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
    /// Advice about the entry file. It never changes the program.
    pub fn warnings(&self) -> &[Warning] {
        &self.warnings
    }

    fn new(code: Program, mut steps: Vec<Step>, publish: Vec<Event>) -> Self {
        let words = WordPlan::prepare(&code, &steps);
        let (steps, word_calls) = if words.is_none() {
            let private = |i| matches!(publish.get(i), Some(Event::Private));
            // A tuple fold needs the individual selection operands.
            // Its original body can still batch them on fallback.
            code.prepare_sums(&mut steps, private);
            (
                Tape::prepare(&code, steps, private),
                CallPlan::prepare(&code).map(Box::new),
            )
        } else {
            (Tape::fixed(steps), None)
        };
        Self {
            code,
            steps,
            emissions: publish.iter().map(Emission::from).collect(),
            #[cfg(test)]
            publish,
            words,
            word_calls,
            memo: None,
            #[cfg(all(feature = "pdf", not(target_arch = "wasm32")))]
            frozen_revision: Default::default(),
            schemes: Default::default(),
            external_values: Default::default(),
            warnings: Vec::new(),
            host_sites: HashMap::new(),
            render_sources: Vec::new(),
            #[cfg(all(feature = "pdf", not(target_arch = "wasm32")))]
            panel_calls: Vec::new(),
            #[cfg(test)]
            method_reports: Vec::new(),
            #[cfg(test)]
            constant_hits: 0,
            #[cfg(test)]
            prerequisites: None,
            #[cfg(test)]
            recursive_report: None,
        }
    }

    /// Child revisions in the order used by the render-site markers (id minus one).
    pub fn render_sources(&self) -> &[super::SourceFile] {
        &self.render_sources
    }

    /// Public declaration types in declaration order, including shared weak bindings.
    pub fn schemes(&self) -> &[(String, Arc<Scheme>)] {
        self.schemes.entries()
    }

    /// Value bindings and reexports visible from outside this band.
    /// Companion methods have their own receiver-based visibility.
    pub fn external_value_schemes(&self) -> impl Iterator<Item = &(String, Arc<Scheme>)> {
        let schemes = if self.external_values.is_empty() {
            &[][..]
        } else {
            self.schemes()
        };
        schemes
            .iter()
            .filter(|(name, _)| self.external_values.contains(name))
    }

    pub fn control_words(&self) -> usize {
        self.steps.read().len()
    }

    // Validation already requires every Eval to target a scalar. The
    // other Local emissions belong to lists, which cannot be Eval targets.
    fn private_scalar(&self, i: usize) -> bool {
        matches!(self.emissions.get(i), Some(Emission::Local))
    }

    /// Packed list columns reused by the last execution of this session image.
    pub fn reused_columns(&self) -> usize {
        self.memo
            .as_ref()
            .and_then(|m| m.try_borrow().ok())
            .map_or(0, |m| m.vm.lists.columns.reused)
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
        self.run_with_args(out, depth, host, &[])
    }

    /// Execute this checked image with a per-run argument list. No path,
    /// host flags or process-global arguments are implicitly included.
    pub fn run_with_args(
        &self,
        out: &mut impl io::Write,
        depth: usize,
        host: Host,
        args: &[String],
    ) -> Result<Vec<String>, RunError> {
        self.run_with_boxes(out, depth, host, args)
            .map(|(roots, _)| roots)
    }

    /// Bind deferred computations to this exact checked image and run.
    pub fn run_with_boxes(
        &self,
        out: &mut impl io::Write,
        depth: usize,
        host: Host,
        args: &[String],
    ) -> Result<(Vec<String>, DeferredBoxes<'_>), RunError> {
        self.run_with_resources(out, depth, host, args, |path| {
            Err(format!("no document resource provider for {path:?}"))
        })
    }

    /// Supply a read-only resource provider for this rendering. The callback
    /// sees only requests forwarded by every manuscript handler.
    pub fn run_with_resources(
        &self,
        out: &mut impl io::Write,
        depth: usize,
        host: Host,
        args: &[String],
        resource: impl FnMut(&str) -> Result<Arc<str>, String>,
    ) -> Result<(Vec<String>, DeferredBoxes<'_>), RunError> {
        self.run_with_resource_diagnostics(out, depth, host, args, resource, |_, _, _| {})
    }

    // Internal bridge to the compositor. The name might have been answered
    // by a user handler. Check the identity of the source before navigating.
    #[doc(hidden)]
    pub fn run_with_resource_diagnostics(
        &self,
        out: &mut impl io::Write,
        depth: usize,
        host: Host,
        args: &[String],
        resource: impl FnMut(&str) -> Result<Arc<str>, String>,
        report: impl FnOnce(&str, &Arc<str>, std::ops::Range<usize>),
    ) -> Result<(Vec<String>, DeferredBoxes<'_>), RunError> {
        self.execute(
            out,
            depth,
            host,
            args,
            resource,
            report,
            PrintInputs::Stream(args, &[]),
        )
    }

    /// The compositor knows the signed words appended to both preview
    /// argument lists. Keep the same read-only host and source report.
    #[doc(hidden)]
    pub fn run_preview_with_metrics(
        &self,
        out: &mut impl io::Write,
        depth: usize,
        args: &[String],
        metrics: &[i32],
        resource: impl FnMut(&str) -> Result<Arc<str>, String>,
        report: impl FnOnce(&str, &Arc<str>, std::ops::Range<usize>),
    ) -> Result<(Vec<String>, DeferredBoxes<'_>), RunError> {
        self.execute(
            out,
            depth,
            Host::Preview,
            args,
            resource,
            report,
            PrintInputs::Stream(args, metrics),
        )
    }

    /// Deliver expression results to the same sink as console writes, in
    /// execution order. The preview host keeps replay free of native I/O.
    pub fn run_preview_with_roots<W: io::Write>(
        &self,
        out: &mut W,
        depth: usize,
        root: impl FnMut(&mut W, String),
    ) -> Result<(), RunError> {
        self.execute_with_roots(
            out,
            depth,
            Host::Preview,
            &[],
            |path| Err(format!("no document resource provider for {path:?}")),
            |_, _, _| {},
            PrintInputs::Stream(&[], &[]),
            root,
        )?;
        Ok(())
    }

    fn execute(
        &self,
        out: &mut impl io::Write,
        depth: usize,
        host: Host,
        args: &[String],
        resource: impl FnMut(&str) -> Result<Arc<str>, String>,
        report: impl FnOnce(&str, &Arc<str>, std::ops::Range<usize>),
        job: PrintInputs<'_>,
    ) -> Result<(Vec<String>, DeferredBoxes<'_>), RunError> {
        let mut roots = Vec::new();
        let boxes =
            self.execute_with_roots(out, depth, host, args, resource, report, job, |_, value| {
                roots.push(value);
            })?;
        Ok((roots, boxes))
    }

    fn execute_with_roots<W: io::Write>(
        &self,
        out: &mut W,
        depth: usize,
        host: Host,
        args: &[String],
        mut resource: impl FnMut(&str) -> Result<Arc<str>, String>,
        report: impl FnOnce(&str, &Arc<str>, std::ops::Range<usize>),
        job: PrintInputs<'_>,
        mut root: impl FnMut(&mut W, String),
    ) -> Result<DeferredBoxes<'_>, RunError> {
        let (destination, options, mut documents, metrics) = match job {
            PrintInputs::Documents(job, metrics) => (
                std::slice::from_ref(job.destination),
                job.options,
                Some(job.documents),
                metrics,
            ),
            PrintInputs::Stream(options, metrics) => (&[][..], Ok(options), None, metrics),
        };
        let program_metrics = if documents.is_some() {
            &[][..]
        } else {
            metrics
        };
        let mut boxes = DeferredBoxes::new(self, depth);
        let mut failure = None;
        let mut terminal_failure = None;
        let mut files = host::Files::default();
        let mut server = host::Server::default();
        // A live listener never returns a finite root vector. Keep writes
        // observable without appending a root for every connection.
        let streaming = std::cell::Cell::new(false);
        let publish = &self.emissions;
        // A writer can re-enter the same script. The inner call executes
        // normally, without sharing mutable caches or a recording in progress.
        let mut memo = self.memo.as_ref().and_then(|m| m.try_borrow_mut().ok());
        let (vm, mut arguments, shapes) = match memo.as_deref_mut() {
            Some(m) => (Some(&mut m.vm), Some(&mut m.arguments), Some(&mut m.shapes)),
            None => (None, None, None),
        };
        let trace = std::cell::RefCell::new(shapes::Run::new(
            host,
            out,
            // A caller with a different recursion budget must exercise
            // that budget, including on a previously drawn formula.
            shapes.filter(|_| documents.is_none() && depth == 65_536),
            args,
        ));
        let mut emit = |index: Option<usize>, value: &Value| {
            let event = match index {
                Some(i) => publish.get(i)?,
                None => &Emission::Write,
            };
            match event {
                Emission::Pending => return None,
                Emission::Local | Emission::Opaque => (),
                Emission::Root | Emission::ScalarRoot if streaming.get() => (),
                Emission::Root => root(trace.borrow_mut().out, value.to_string()),
                Emission::ScalarRoot => root(trace.borrow_mut().out, display(value)),
                Emission::Destination => {
                    let Value::Text(path) = value else {
                        return None;
                    };
                    // A pathless source job emits markup without PDF fonts.
                    if let Err(message) = options
                        && (!path.is_empty() || !cfg!(feature = "pdf"))
                    {
                        failure = Some(RunError::Abort(message.into()));
                        return None;
                    }
                    if let Some(stack) = documents.as_deref_mut() {
                        stack.push((path.to_string(), String::new()));
                    }
                }
                Emission::Command => {
                    let Value::Text(line) = value else {
                        return None;
                    };
                    if let Some(stack) = documents.as_deref_mut() {
                        let (_, commands) = stack.last_mut()?;
                        commands.push_str(line);
                        commands.push('\n');
                    } else if let Err(e) = trace.borrow_mut().command(line) {
                        failure = Some(e);
                        return None;
                    }
                }
                Emission::Write => {
                    let Value::Text(s) = value else { return None };
                    if let Err(e) = trace.borrow_mut().write(s) {
                        failure = Some(e);
                        return None;
                    }
                }
            }
            Some(())
        };
        let result = if let Some(words) = &self.words {
            words.run(
                &self.code,
                &self.steps.read(),
                depth,
                |i| !matches!(publish[i], Emission::Local | Emission::Opaque),
                |i, v| emit(Some(i), v),
            )
        } else {
            self.code.run_session::<false>(
                &self.steps,
                |i| self.private_scalar(i),
                depth,
                self.word_calls.as_deref(),
                vm,
                boxes.collect(),
                report,
                |pc, request| match host.serve(
                    request,
                    self.host_sites.get(&pc),
                    &mut files,
                    &mut server,
                    &mut resource,
                    |action, value| trace.borrow_mut().request(action, value),
                    |source| match source {
                        ArgSource::Program => {
                            Arguments::with_metrics(args, program_metrics, arguments.as_deref_mut())
                        }
                        ArgSource::Typeset => Arguments::with_metrics(
                            options.unwrap_or_default(),
                            if options.is_ok() { metrics } else { &[] },
                            arguments.as_deref_mut(),
                        ),
                        ArgSource::Destination => Arguments::materialize(destination, None),
                    },
                ) {
                    Ok(value) => {
                        if matches!(
                            value,
                            crate::recursive::branch::handlers::Response::Connection(..)
                        ) {
                            streaming.set(true);
                        }
                        Some(value)
                    }
                    Err(e) => {
                        terminal_failure = Some(e);
                        None
                    }
                },
                emit,
            )
        };
        if let Some(e) = terminal_failure {
            return Err(e);
        }
        match result {
            Some(Exit::Return(Outcome::Value(_))) => {
                files.flush()?;
                Ok(boxes)
            }
            Some(Exit::Return(Outcome::Timeout)) => Err(RunError::Timeout),
            Some(Exit::Abort(msg)) => Err(RunError::Abort(msg)),
            _ => Err(failure.unwrap_or(RunError::InvalidImage)),
        }
    }
}

// A simple alias can publish several spellings of a single value.
pub(super) fn scalar_alias_names(pat: &Node) -> Option<Vec<Node>> {
    let shape = bindings::scalar_initializer_alias(pat)?;
    let mut names = Vec::with_capacity(1 + shape.aliases.len());
    if !identifier(&shape.head).is_ok_and(|name| name == "_") {
        names.push(shape.head);
    }
    names.extend(shape.aliases.into_iter().map(|(_, site)| site));
    Some(names)
}

fn scalar_alias_shape(pat: &Node) -> Option<bindings::BindingShape> {
    // Alias tails can sit inside a sequence of transparent parentheses.
    // Keep the full reader (including discarded aliases) off the common
    // path where there is no alias anywhere on that spine.
    let green = pat.green();
    let mut path = &*green;
    loop {
        let mut parts = path.children().filter_map(|part| part.into_node());
        if parts
            .clone()
            .any(|part| part.kind() == K::PatternAliasTail.into())
        {
            let shape = bindings::BindingShape::read_parameter(pat).ok()?;
            return (shape.head.kind() == K::IdentifierPattern).then_some(shape);
        }
        let head = parts.next()?;
        if head.kind() != K::ParenthesizedPattern.into()
            || spellings(head).any(|(_, word)| word == ",")
        {
            return None;
        }
        let mut inner = head.children().filter_map(|part| part.into_node());
        path = inner.next()?;
        if path.kind() != K::Pattern.into() || inner.next().is_some() {
            return None;
        }
    }
}

pub(super) fn product_binding(pat: &Node) -> bool {
    bindings::BindingShape::read_parameter(pat).is_ok_and(|shape| match shape.head.kind() {
        K::ParenthesizedPattern => product::comma(&shape.head),
        K::RecordPattern | K::ListPattern => true,
        _ => false,
    })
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
        self.compile_reporting(
            self.surface_at(text.clone(), file, None)?,
            Entry::new(file, Some(&text)),
            test,
            None,
            None,
            None,
        )
    }

    /// Validate the same declarations and transfers as a runnable script.
    /// Render public types only on request. No executable image is retained.
    pub fn check_at(
        &self,
        text: Arc<str>,
        file: Option<&std::path::Path>,
        types: bool,
    ) -> Result<(Vec<Warning>, Types), Diagnostic> {
        let surface = self.surface_at(text.clone(), file, None)?;
        let link = self.link_script(&surface, file, false, None, None)?;
        let mut report = Vec::new();
        let warnings = self.check_linked(
            surface,
            &link,
            file,
            &text,
            types.then_some(TypeReport::Public(&mut report)),
        )?;
        Ok((warnings, report))
    }

    fn check_linked(
        &self,
        surface: super::surface::Surface,
        link: &Option<super::modules::Link>,
        file: Option<&std::path::Path>,
        text: &Arc<str>,
        report: Option<TypeReport<'_>>,
    ) -> Result<Vec<Warning>, Diagnostic> {
        let entry = Entry::new(file, Some(text));
        let image = self
            .compile_body(
                surface,
                link,
                &entry,
                false,
                Some(Inspection::Check(report)),
                None,
                None,
            )
            .map_err(|e| entry.publish(e))?;
        debug_assert!(image.is_none());
        Ok(entry.warnings.take())
    }

    #[cfg(not(target_family = "wasm"))]
    pub(super) fn check_release(&self, text: Arc<str>, path: &std::path::Path) -> Check<()> {
        let file = Some(path);
        let surface = self.surface_at(text.clone(), file, None)?;
        let mut link = self.link_script(&surface, file, false, None, None)?;
        // The staged entry has no persistent identity. Do not let its
        // temporary directory participate in a client's cache.
        if let Some(link) = &mut link {
            link.disk_entry = None;
        }
        let entry = Entry::new(file, Some(&text));
        self.compile_linked(surface, &link, entry, false, None, None, None)
            .map(drop)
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
        let script = self.compile_reporting(
            self.surface_at(text.clone(), file, None)?,
            Entry::new(file, Some(&text)),
            false,
            Some(&mut report),
            None,
            None,
        )?;
        Ok((script, report))
    }

    fn compile_reporting(
        &self,
        surface: super::surface::Surface,
        entry: Entry<'_>,
        test: bool,
        report: Option<&mut Types>,
        tests: Option<&mut test_runner::Plan>,
        reuse: Option<Reuse<'_, '_>>,
    ) -> Result<Script, Diagnostic> {
        let mut link = if matches!(&reuse, Some(Reuse::Components(rev)) if rev.plain_script()) {
            None
        } else {
            self.link_script(&surface, entry.path, test, None, None)?
        };
        if tests.is_some()
            && let Some(link) = &mut link
        {
            link.trace_tests();
        }
        self.compile_linked(
            surface,
            &link,
            entry,
            test,
            report.map(Inspection::Public),
            tests,
            reuse,
        )
    }

    fn link_script(
        &self,
        surface: &super::surface::Surface,
        file: Option<&std::path::Path>,
        test: bool,
        sources: Option<&super::modules::Sources>,
        parsed: Option<&mut (dyn super::modules::ChildParser + 'static)>,
    ) -> Check<Option<super::modules::Link>> {
        self.link_with_lock(
            surface,
            file,
            test,
            sources,
            parsed,
            #[cfg(not(target_family = "wasm"))]
            None,
        )
    }

    #[cfg(not(target_family = "wasm"))]
    #[doc(hidden)]
    pub fn check_for_lock(
        &self,
        text: Arc<str>,
        file: &std::path::Path,
        lock: &mut super::realm::Lock,
    ) -> Result<Script, Diagnostic> {
        let surface = self.surface_for_lock(text.clone(), Some(file), Some(lock))?;
        let link = self.link_with_lock(&surface, Some(file), false, None, None, Some(lock))?;
        self.compile_linked(
            surface,
            &link,
            Entry::new(Some(file), Some(&text)),
            false,
            None,
            None,
            None,
        )
    }

    fn link_with_lock(
        &self,
        surface: &super::surface::Surface,
        file: Option<&std::path::Path>,
        test: bool,
        sources: Option<&super::modules::Sources>,
        parsed: Option<&mut (dyn super::modules::ChildParser + 'static)>,
        #[cfg(not(target_family = "wasm"))] lock: Option<&mut super::realm::Lock>,
    ) -> Check<Option<super::modules::Link>> {
        let root = &surface.root;
        let sites = &surface.sites;
        (sites.infixes.active()
            || !sites.embeds.is_empty()
            || !sites.programs.is_empty()
            || root.children().any(super::modules::needs_link))
        .then(|| {
            super::modules::Link::collect(
                self,
                root,
                file,
                test,
                sites,
                sources,
                parsed,
                #[cfg(not(target_family = "wasm"))]
                lock,
            )
        })
        .transpose()
    }

    // A session must compile the very same files that supplied its key.
    fn compile_linked(
        &self,
        surface: super::surface::Surface,
        link: &Option<super::modules::Link>,
        entry: Entry<'_>,
        test: bool,
        report: Option<Inspection<'_>>,
        tests: Option<&mut test_runner::Plan>,
        reuse: Option<Reuse<'_, '_>>,
    ) -> Result<Script, Diagnostic> {
        let mut script = self
            .compile_body(surface, link, &entry, test, report, tests, reuse)
            .map_err(|e| entry.publish(e))?
            .expect("the script entry requests a reference image");
        script.warnings = entry.warnings.take();
        Ok(script)
    }

    fn compile_body(
        &self,
        surface: super::surface::Surface,
        link: &Option<super::modules::Link>,
        entry: &Entry<'_>,
        test: bool,
        mut report: Option<Inspection<'_>>,
        mut tests: Option<&mut test_runner::Plan>,
        reuse: Option<Reuse<'_, '_>>,
    ) -> Result<Option<Script>, Diagnostic> {
        #[cfg(all(feature = "pdf", not(target_family = "wasm")))]
        let save = match &reuse {
            Some(Reuse::Print(data, _)) => Some(*data),
            _ => None,
        };
        let record_layout_headers = reuse.is_none() && !test && tests.is_none() && link.is_some();
        let (revision, document, items, editor) = match reuse {
            #[cfg(all(feature = "pdf", not(target_family = "wasm")))]
            Some(Reuse::Print(_, inputs)) => (None, inputs, None, None),
            Some(Reuse::Components(revision)) => (Some(revision), None, None, None),
            Some(Reuse::Document(inputs)) => (None, Some(inputs), None, None),
            Some(Reuse::Items(items)) => (None, None, Some(items), None),
            Some(Reuse::Editor(headers)) => (None, None, None, Some(headers)),
            None => (None, None, None, None),
        };
        let super::surface::Surface {
            ref root,
            ref sites,
            handlers,
            flow,
            args,
            float_rows,
            hdf5,
            read_stream,
            time,
            files,
            net,
            config,
            testing,
            math,
            math_type,
        } = surface;
        let root = root.clone();
        let plain = link.is_none() && revision.as_deref().is_some_and(|rev| rev.plain_script());
        let (aliases, record_sources) = match link {
            Some(link) => (link.type_aliases.clone(), link.alias_records.clone()),
            None if plain => Default::default(),
            None => super::aliases::Aliases::collect_script(&root)?,
        };
        let imports = |path: &str| {
            // A local glob cannot also activate bundled helpers or roles.
            !plain
                && !link
                    .as_ref()
                    .is_some_and(|link| link.shadows_entry_library(path))
                && root.children().any(|item| {
                    item.kind() == K::UseDeclaration
                        && super::declarations::glob(&item).as_deref() == Ok(path)
                })
        };
        let layout_headers = rows::LayoutHeaders::default();
        let check_only = matches!(report, Some(Inspection::Check(_)));
        let demand =
            self.cell_layout_query(&surface, link, entry, test, &layout_headers, check_only);
        let mut d = self.script_driver(imports)?;
        d.calls = apply::Calls::for_check(
            check_only || matches!(report, Some(Inspection::CellLayouts(.., true))),
        );
        d.cell_planning = Some(match report.as_ref() {
            Some(Inspection::CellLayouts(found, ..)) => references::Planning::Collect(found),
            _ => references::Planning::Apply(&demand),
        });
        d.interfaces = text::Lookup::new(self);
        if let Some(Inspection::Cps(target) | Inspection::Editor(_, _, Some(target))) =
            report.as_ref()
        {
            let controls = sites.control_names || link.as_ref().is_some_and(|l| l.control_names);
            d.cps = Some(Box::new(cps::Capture::new(target, controls)));
        }
        let tail = root.last_child().filter(|n| n.kind() == K::Manuscript);
        let open_parse = imports("std::text::parse");
        if open_parse || sites.parser_actions || link.as_ref().is_some_and(|l| l.parser_actions) {
            // A linked import names the qualified declaration, even
            // for a glob at the root. Install its structure once under
            // that identity and let the linker open the selected names.
            d.load_parse(open_parse && link.is_none())?;
        }
        // The declaration and list implementation are validated together
        // by build/index.rs, including the associated type and failure arm.
        d.attached.index = self.standard_index || imports("std::list");
        d.types.aliases = aliases.clone();
        d.attached.aliases = aliases;
        if let Some(link) = link {
            d.attached.annotations = link.annotations.clone();
            d.attached.bands = link.bands.clone();
        }
        // The suspended tail can affect arbitrary earlier roots. The
        // expression cache does not yet track this backwards dependency.
        let mut revision = revision.filter(|_| {
            tail.is_none()
                && link.is_none()
                && !testing
                && !flow
                && sites.local_libraries.is_empty()
                && !args
                && !float_rows
                && !hdf5
                && !read_stream
                && !files
                && !net
                && !config
                && !time
                && !test
        });
        // Demand partitions contain only ordinary file-scope statements.
        // Feed exactly the same view to the recursive and script compilers.
        let stream = || {
            items.into_iter().flatten().cloned().chain(
                items
                    .is_none()
                    .then(|| super::modules::Link::stream(link.as_ref(), &root))
                    .into_iter()
                    .flatten(),
            )
        };
        let mut statements = Vec::new();
        let mut flat_items = None;
        if link.is_none() {
            let cache = revision.as_deref_mut().and_then(|r| r.objects());
            d.library = if plain {
                let (library, items) = self.flat_library(&root, &d.types, cache)?;
                flat_items = Some(items);
                library
            } else {
                self.recursive_library(stream, &d.types, cache)?
            };
        }
        if (testing || link.is_some() || test)
            && let Some(module) = &self.testing
        {
            d.load_testing(Node::new_root(module.clone()), test)?;
        }
        d.effects.intercept_output = link.is_some();
        if let Some(link) = link {
            d.effects.catalog.lexical_arm_exports = link.lexical_arm_exports.clone();
        }
        d.link = link.as_ref();
        d.entry = Some(entry);
        // The bundled file module (also loaded by config) uses a loop
        // inside fold_lines even when the importing script has none.
        if (self.standard_flow || imports("std::control::flow"))
            && (link.is_some() || flow || files || config)
            && d.loops.is_none()
        {
            d.load_flow()?;
        }
        // Row annotations and handler patterns need the same nominal
        // declarations as expressions, before the first group is solved.
        use super::prelude::Module;
        for (requested, kind) in [
            (hdf5 || link.as_ref().is_some_and(|l| l.hdf5), Module::Hdf5),
            (
                read_stream || link.as_ref().is_some_and(|l| l.read_stream),
                Module::ReadStream,
            ),
        ] {
            if !self.standard_entry || !requested {
                continue;
            }
            d.load_library("std::text::bytes")?;
            d.load_library("std::text::path")?;
            let module = self.bundled(kind)?;
            let mut scope = super::declarations::Scope::default();
            scope.path_layout = Some(
                d.attached
                    .layouts
                    .get(text::PATH)
                    .ok_or_else(|| unsupported(&module))?
                    .id,
            );
            d.effects.catalog.library_act(
                &one(&module, K::ActDeclaration)?,
                &scope,
                self.exports.acts.len(),
                "std::io",
                &d.attached,
            )?;
        }
        for (requested, kind) in [
            (args || link.as_ref().is_some_and(|l| l.args), Module::Args),
            (
                float_rows || link.as_ref().is_some_and(|l| l.float_rows),
                Module::FloatRows,
            ),
        ] {
            if !self.standard_entry || !requested {
                continue;
            }
            let module = self.bundled(kind)?;
            let act = one(&module, K::ActDeclaration)?;
            d.effects.catalog.library_act(
                &act,
                &d.types,
                self.exports.acts.len(),
                "std::io",
                &d.attached,
            )?;
        }
        if link.as_ref().is_some_and(|l| l.uses_typeset()) {
            for kind in [Module::Layout, Module::Resource] {
                let module = self.bundled(kind)?;
                d.effects.catalog.library_act(
                    &one(&module, K::ActDeclaration)?,
                    &d.types,
                    self.exports.acts.len(),
                    "std::yumark",
                    &d.attached,
                )?;
            }
        }
        for path in &sites.local_libraries {
            if !link.as_ref().is_some_and(|l| l.shadows_entry_library(path)) {
                d.load_library(path)?;
            }
        }
        if files {
            d.load_library("std::io::file")?;
        }
        if net {
            d.load_library("std::io::net")?;
        }
        if config {
            d.load_library("std::text::config")?;
        }
        if time {
            d.load_library("std::time")?;
        }
        if let Some(link) = link {
            for path in &link.libraries {
                d.load_library(path)?;
            }
        }
        // The visible role and companion declarations belong to the entire
        // file. Runtime bindings still execute in their original order.
        let mut roles = Vec::new();
        let render_role = d.load_manuscript(tail.is_some())?;
        #[cfg(all(feature = "pdf", not(target_family = "wasm")))]
        let mut window = None;
        if let Some(inputs) = document
            && d.effects.manuscript.is_some()
        {
            inputs.install(&mut d);
            #[cfg(all(feature = "pdf", not(target_family = "wasm")))]
            if save.is_some() {
                window = Some(inputs.window());
            }
        }
        if let Some(link) = link {
            d.effects.catalog.install_names(link.effect_names());
        }
        let mut preamble = super::modules::Preamble::default();
        let mut structures = Vec::new();
        let mut sums = Vec::new();
        let mut cast_nodes = Vec::new();
        let mut implementations = attached::Implementations::default();
        let mut anchors = Vec::new();
        let headers = link.iter().flat_map(|l| l.headers.iter().cloned());
        let mut fixed_prefix = self.standard_entry && link.is_none() && !test && !testing && !flow;
        for item in headers.chain((!plain).then(stream).into_iter().flatten()) {
            if matches!(
                item.kind(),
                K::TypeDeclaration
                    | K::UseDeclaration
                    | K::ActDeclaration
                    | K::ErrorDeclaration
                    | K::EnumDeclaration
                    | K::CastDeclaration
            ) {
                fixed_prefix = false;
            }
            match item.kind() {
                _ if super::aliases::declaration(&item) => continue,
                K::Manuscript if link.is_none() => {
                    for site in sites.declarations(&root) {
                        anchors.push(statements.len());
                        statements.push(site);
                    }
                    statements.push(item);
                }
                K::IdentifierExpression | K::StringLiteral => {
                    anchors.push(statements.len());
                    statements.push(item);
                }
                K::ErrorDeclaration => {
                    let (key, name) = match link.as_ref().and_then(|l| l.effect(statements.len())) {
                        Some((key, path)) => (Some(key), path.to_owned()),
                        None => (None, identifier(&item)?),
                    };
                    d.effects.catalog.error_decl(
                        &item,
                        &d.types,
                        self.exports.acts.len(),
                        name.clone(),
                        key,
                    )?;
                    if item.children().any(|n| n.kind() == K::DerivesClause) {
                        sums.push((name, item.clone()));
                    }
                    if link.is_some() {
                        statements.push(item);
                    }
                }
                K::ActDeclaration => {
                    if d.link.is_some_and(|link| link.in_typeset(&item))
                        && item
                            .first_child()
                            .is_some_and(|head| identifier(&head).as_deref() == Ok("print_job"))
                    {
                        d.effects.catalog.library_act(
                            &item,
                            &d.types,
                            self.exports.acts.len(),
                            "std::yumark",
                            &d.attached,
                        )?;
                    } else {
                        d.effects
                            .catalog
                            .declare_script_act(
                                &item,
                                &d.types,
                                self.exports.acts.len(),
                                d.link.map(|_| statements.len()),
                                d.link.and_then(|l| l.effect(statements.len())),
                            )
                            .map_err(|e| d.locate(&item, e))?;
                    }
                    if d.link.is_some() {
                        statements.push(item);
                    }
                }
                K::EnumDeclaration => {
                    if let Some(link) = link {
                        let key = link.at(statements.len()).key();
                        sums.push((link.enum_name(&key).unwrap().to_owned(), item.clone()));
                        d.types.declare_linked_enum(&item, key)?;
                        statements.push(item);
                    } else {
                        d.types.declare_script_enum(&item)?;
                        sums.push((identifier(&item)?, item));
                    }
                }
                K::UseDeclaration
                    if link.is_none()
                        && let Ok(path) = super::declarations::glob(&item)
                        && preamble.open(self, &path)? => {}
                K::UseDeclaration
                    if link.is_none()
                        && let Some(path) = d.bundled.imports.library(self, &item)? =>
                {
                    d.load_library(path)?;
                }
                K::UseDeclaration if link.is_none() && d.open_enum(&item)? => {}
                K::CastDeclaration => {
                    let position = statements.len();
                    cast_nodes.push((position, item.clone()));
                    statements.push(item);
                }
                K::RoleDeclaration => roles.push(item),
                K::StructDeclaration | K::TypeDeclaration => {
                    // Keep the declaring slot for all companion methods.
                    // Recovering it by name scans every structure per method.
                    let position = statements.len();
                    let owner = link
                        .as_ref()
                        .and_then(|l| l.structure(&l.at(position).key()))
                        .map(|name| (name, position));
                    if owner.is_some() || item.kind() == K::TypeDeclaration {
                        statements.push(item.clone());
                    }
                    structures.push((item, owner));
                }
                K::ImplDeclaration => implementations.push(item)?,
                _ => statements.push(item),
            }
        }
        if let Some(link) = link {
            d.import_linked_enums(link)?;
        } else {
            d.import_enum_names(&root)?;
        }
        let preamble = link.as_ref().map_or(&preamble, |l| &l.preamble);
        for item in &preamble.declarations {
            match item.kind() {
                K::RoleDeclaration => roles.push(item.clone()),
                K::StructDeclaration => structures.push((item.clone(), None)),
                K::ImplDeclaration => implementations.push(item.clone())?,
                _ => return Err(unsupported(item)),
            }
        }
        let statements = if let Some(items) = flat_items {
            debug_assert!(statements.is_empty() && roles.is_empty());
            items
        } else {
            d.result_imports(&roles, &mut statements)?;
            super::modules::Statements::Ready(statements)
        };
        let mut file_scope;
        let scope = if let Some(link) = link {
            link
        } else {
            file_scope = match revision.as_deref_mut() {
                Some(rev) => rev.file_scope(&statements),
                None => super::modules::Link::file_scope(statements.all(), None, |_| None),
            }?;
            file_scope.set_empty_file_root(&root);
            &file_scope
        };
        if let Some(Inspection::Editor(Some(index), _, _)) = &mut report {
            index.resolve(scope, statements.all(), Some((self, &d.bundled.imports)));
        }
        d.selections = match &report {
            Some(Inspection::Editor(_, query, _) | Inspection::Completion(query)) => Some(*query),
            _ => None,
        };
        // The flat link is now available to operator lookup. A body
        // read against a missing link must not supply this pass.
        if d.link.is_none() {
            d.body_reads = Default::default();
        }
        d.link = Some(scope);
        // The surface scan includes every identifier named `any`, even
        // in type positions. The lightweight file scope has no sites.
        d.may_use_any = sites.control_names || scope.control_names;
        let typeset = scope.uses_typeset();
        if typeset || !anchors.is_empty() {
            structures.push((
                d.load_references(statements.all(), &anchors, typeset)?,
                None,
            ));
        }
        if link.is_none() && d.bundled.imports.has_named() {
            for item in statements
                .all()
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
        // Register nominal identities before resolving operation replies.
        // A companion's methods still wait for act and role declarations.
        if math
            || preamble.math()
            || link.as_ref().is_some_and(|l| l.math)
            || (math_type
                && !structures
                    .iter()
                    .any(|(s, _)| identifier(s).is_ok_and(|key| key == "math")))
        {
            let module = self.bundled(Module::Math)?;
            structures.insert(0, (one(&module, K::StructDeclaration)?, None));
        }
        let mut structures = structures
            .into_iter()
            .map(|(node, owner)| {
                let (name, position) = match owner {
                    Some((name, position)) => (name.to_owned(), Some(position)),
                    None => (identifier(&node)?, None),
                };
                Ok((node, name, position, None))
            })
            .collect::<Check<Vec<_>>>()?;
        if link.is_none() {
            d.bundled.open_layouts(&root, |name| {
                structures
                    .iter()
                    .find_map(|(node, local, _, _)| (local == name).then_some(node))
                    .or_else(|| {
                        (scope.file_binding(name) || d.types.declared_type(name)).then_some(&root)
                    })
            })?;
        }
        if d.effects.catalog.has_unresolved_replies() {
            for (node, name, _, repr) in &mut structures {
                *repr = Some(d.structure_header(node, name)?);
            }
            let flat_types: std::collections::HashSet<_> = if link.is_some() {
                Default::default()
            } else {
                structures
                    .iter()
                    .filter(|(node, _, _, _)| node.ancestors().last().as_ref() == Some(&root))
                    .map(|(_, name, _, _)| name.as_str())
                    .collect()
            };
            d.effects.catalog.resolve_named_replies(&d.attached, |ty| {
                if let Some(link) = link {
                    return link.structure_annotation(ty).map(str::to_owned);
                }
                let name = ty
                    .first_child()
                    .is_none()
                    .then(|| identifier(ty).ok())
                    .flatten()?;
                flat_types.contains(name.as_str()).then_some(name)
            })?;
        }
        d.effects.catalog.resolve_return_rows()?;
        if items.is_none()
            && let Some(arms) = link.as_ref().and_then(|l| l.catch_arms.as_ref())
        {
            for arm in arms {
                d.check_arm(arm);
            }
        } else if handlers || link.is_some() {
            for item in stream() {
                super::surface::visit_selected(
                    &item,
                    |k, _| k == K::CatchArm,
                    |arm, _| {
                        d.check_arm(&arm);
                        Ok(())
                    },
                )?;
            }
        }
        d.effects.catalog.link_errors()?;
        d.infer_local_libraries(fixed_prefix)?;
        d.link_companions()?;
        let (ordinary, mut defaults) = implementations.split();
        for role in &roles {
            if !preamble.named_roles.is_empty() {
                let head = role
                    .first_child()
                    .filter(|n| n.kind() == K::TypeExpression)
                    .ok_or_else(|| unsupported(role))?;
                let name = identifier(&head)?;
                if preamble.named_roles.contains(&name) {
                    return Err(error(&head, Cause::Duplicate(name)));
                }
            }
            if defaults.take(role)? || result_members::only_members(role) {
                continue;
            }
            d.attached.declare(role, &d.effects.catalog, &d.types)?;
        }
        if let Some(role) = render_role
            && d.attached.needs_document_role()
        {
            d.attached.declare(&role, &d.effects.catalog, &d.types)?;
        }
        d.attached.validate_parents()?;
        for (node, name, position, repr) in &structures {
            if let Some(repr) = repr {
                d.structure_members(node, repr, name, *position)
            } else {
                d.structure_header(node, name)
                    .and_then(|repr| d.structure_members(node, &repr, name, *position))
            }
            .map_err(|e| d.locate(node, e))?;
        }
        for (name, sum) in sums {
            d.declare_variants(&sum, name)?;
        }
        if plain {
            // local::flat excludes type syntax and nominal declarations.
            // Keep the ordinary registry finalization for the prelude.
            kinds::install(&mut d, std::iter::empty, &[], |_, _| None)?;
        } else {
            // Reuse the declaration identities assigned during shape registration.
            // Only kinded declarations need the index, so first-order scripts
            // do not build another syntax table.
            let structure_names = std::cell::OnceCell::new();
            kinds::install(&mut d, stream, &record_sources, |d, item| {
                let names = structure_names.get_or_init(|| {
                    structures
                        .iter()
                        .map(|(node, name, _, _)| (node, name.as_str()))
                        .collect::<rustc_hash::FxHashMap<_, _>>()
                });
                d.attached
                    .layouts
                    .get(names.get(item).copied()?)
                    .map(|layout| kinds::Constructor::Structure(layout.id))
            })?;
        }
        // All nominal identities and parameter kinds are now available,
        // even without the linked module annotation table. Check the
        // user's field declarations, not synthesized or bundled shapes.
        for (node, name, position, _) in structures {
            if node.ancestors().last().as_ref() == Some(&root)
                || link.as_ref().is_some_and(|l| l.source_of(&node).is_some())
            {
                d.check_structure_field_names(&node, &name, position)?;
            }
        }
        // A cast can refer to a later type or applied alias. Resolve both
        // endpoints only after assigning nominal identities and kinds,
        // and publish every signature before inferring any body.
        let cast_headers = d.declare_casts(cast_nodes, link.as_ref())?;
        d.attached.list_keys |= d.attached.kinds.active || d.casts.needs_parameters();
        for role in &roles {
            d.declare_results(role)?;
        }
        d.infer_role_defaults()?;
        for item in ordinary {
            if d.implement_results(&item).map_err(|e| d.locate(&item, e))? {
                continue;
            }
            let index = d.attached.fold_bodies.len();
            d.attached
                .implement(&d.shapes, &item, &d.effects.catalog, &|binder| {
                    d.bundled
                        .types_at(binder, &d.types, &d.lib.exports)
                        .argument_name(binder)
                })
                .map_err(|e| d.locate(&item, e))?;
            d.install_fold(index, None)?;
        }
        d.attached
            .finish_projections(&d.shapes, &d.effects.catalog, &|binder| {
                d.bundled
                    .types_at(binder, &d.types, &d.lib.exports)
                    .argument_name(binder)
            })?;
        d.attached.index_receivers();
        d.attached.index_outputs();
        defaults.install(&mut d)?;
        d.infer_equalities()?;
        let check_sites = sites.needs_site_checks
            || link.as_ref().is_some_and(|l| l.needs_site_checks)
            || d.opens_constructors();
        if check_sites {
            // The active declaration stream includes unused bodies. Even there,
            // a binding must be total independently of specializing calls, and
            // a written type must name a declaration.
            // Without a module table the nominal declarations are not among
            // the items, and every declaration is in this file.
            if link.is_none() {
                d.check_written_sites(&root)?;
            } else {
                for item in scope.headers.iter().chain(statements.all()) {
                    d.check_written_sites(item)?;
                }
            }
        }
        // Both checks below only consume PatternTypeAnnotation sites.
        // Keep their separate diagnostic phases and declaration order.
        let annotations = |item: &Node| {
            let file = item.ancestors().last()?;
            let starts = if file == root {
                sites.pattern_type_starts.as_deref()?
            } else {
                scope.pattern_type_starts(&file)?
            };
            let range = item.text_range();
            let i = starts.partition_point(|&at| at < range.start());
            let rest = &starts[i..];
            Some(&rest[..rest.partition_point(|&at| at < range.end())])
        };
        if !plain {
            for item in scope.headers.iter().chain(statements.all()) {
                let starts = annotations(item);
                if !matches!(starts, Some([])) {
                    d.check_local_written_type_names(item, starts)?;
                }
            }
        }
        let mut group = Vec::new();
        let mut public = Vec::new();
        let mut external = std::collections::HashSet::new();
        let mut aliases = scope.public_aliases(&mut external).into_iter().peekable();
        let mut linked_waits = (!scope.flat
            && tests.is_none()
            && revision.is_none()
            && d.suspendable()
            && d.casts.is_empty())
        .then(rows::LinkedWaits::default);
        let pass = match (editor, &report) {
            (Some(pass), _) => rows::HeaderPass::Editor(pass),
            (_, Some(Inspection::CellLayouts(_, saved, _))) => rows::HeaderPass::Collect(saved),
            (_, None | Some(Inspection::Check(_) | Inspection::Public(_) | Inspection::Cps(_)))
                if record_layout_headers =>
            {
                rows::HeaderPass::Record(&layout_headers)
            }
            _ => rows::HeaderPass::Fresh,
        };
        // Editor and layout probes must still observe the full check.
        let standard_check = self.standard_entry
            && matches!(
                report,
                None | Some(
                    Inspection::Check(_)
                        | Inspection::Public(_)
                        | Inspection::Cps(cps::Target::Prefer(_))
                )
            );
        // Only the native check of a complete entry can issue a local release record.
        #[cfg(not(target_family = "wasm"))]
        let mut imported = (standard_check && self.render_site.is_none() && record_layout_headers)
            .then(|| cache::Functions::new(scope, &surface, d.cps.is_some()))
            .flatten();
        // Operation names, signatures, and nominal identities are now
        // fixed for all the bodies checked by this driver.
        d.branches = control::Branches::start();
        let mut programs = (standard_check && !test && tests.is_none() && revision.is_none())
            .then(|| rows::ProgramPass::begin(&d, scope, &surface, check_sites, check_only))
            .flatten();
        let (mut headers, has_initializers) = d.linked_headers(
            scope,
            linked_waits.as_mut(),
            &statements,
            revision.as_deref_mut().map(|r| (r, &root)),
            pass,
            programs.as_mut(),
            #[cfg(not(target_family = "wasm"))]
            imported.as_mut(),
        )?;
        if let Some(slots) = &d.deferred {
            public.reserve(slots.public_count() + 1);
        }
        let mut cast_headers = cast_headers.into_iter();
        // A declaration-only library has no cuts to schedule. Test
        // discovery also records lexical reads during this traversal.
        let mut frontier = if has_initializers || tests.is_some() {
            d.capture_frontier(scope, &headers)
        } else {
            HashMap::new()
        };
        let mut deferred = Vec::new();
        let mut inspection = rows::Store::inspection(&statements);
        for i in 0..statements.len() {
            while let Some((_, label, key)) = aliases.next_if(|(before, _, _)| *before == i) {
                public.push((label, exports::Export::Global(key.into())));
            }
            if let Some(header) = d.deferred.as_ref().and_then(|slots| slots.header(i)) {
                // Deferred only admits flat, independent function insertions.
                // Publish in source order without opening the retained body.
                if header.public {
                    public.push((header.name().to_owned(), exports::Export::Deferred(i)));
                }
                continue;
            }
            let item = &statements[i];
            if item.kind() == K::TypeDeclaration {
                let name = identifier(item)?;
                let owner = scope.structure(&scope.at(i).key()).unwrap_or(&name);
                d.export_companion(owner, item, &mut public)?;
                continue;
            }
            if matches!(
                item.kind(),
                K::ActDeclaration | K::StructDeclaration | K::EnumDeclaration | K::ErrorDeclaration
            ) {
                continue;
            }
            let position = Some(i);
            if let Some((labels, value)) = headers.take(i) {
                if has_initializers
                    && let Some(f) = value.row_definition()
                    && f.inferred.get().is_none()
                {
                    deferred.push(f.clone());
                }
                if let Data::Function(f) = &value
                    && f.erased().is_some()
                {
                    group.push(f.clone());
                }
                // A checked flat script admits my/our but neither pub
                // nor any reexport that could widen a binding.
                for (label, key) in labels {
                    if !plain && scope.external_value(i, &key) {
                        external.insert(label.clone());
                    }
                    public.push((label, exports::Export::Global(key)));
                }
                continue;
            }
            d.define_group(&mut group)?;
            if item.kind() == K::Manuscript {
                d.check_manuscript(item, position)
                    .map_err(|e| d.locate(item, e))?;
                continue;
            }
            if let Some(plan) = tests.as_deref_mut() {
                plan.start(i, &mut d.steps);
            }
            inspection
                .check(&mut d, &statements, i, &public, revision.as_deref_mut())
                .map_err(|e| d.locate(item, e))?;
            if matches!(
                item.kind(),
                K::OperatorChain | K::ForStatement | K::PostfixIfExpression
            ) {
                let value = d
                    .with_annotations(|d| d.expr(&mut Env::at(position), item))
                    .map_err(|e| d.locate(item, e))?;
                if let Data::Inferred(expr, _) = value {
                    d.push(expr, Event::ScalarRoot);
                } else if let Data::Pending(i) = value {
                    // Scalar roots use the raw value, lists quote their elements.
                    let scalar = Expr::Display(Box::new(Expr::Read(i + 1)));
                    let text = d.delayed_show(i, true, scalar);
                    d.push(text, Event::Root);
                } else {
                    let text = d
                        .render(&value, item, product::Rendering::Debug)
                        .map_err(|e| d.locate(item, e))?;
                    d.push(text, Event::Root);
                }
            } else if item.kind() == K::BindingStatement {
                let mut env = Env::at(position);
                d.with_annotations(|d| d.statement(&mut env, item))
                    .map_err(|e| scope.locate(item, e))?;
                let at = scope.at(i);
                let mut bindings: Vec<_> = env.names.into_entries().collect();
                bindings.sort_unstable_by(|a, b| a.0.cmp(&b.0));
                let visible = exports::public(item);
                for (name, value) in bindings {
                    let key = at.binding_key(&name);
                    if let Some(label) = exports::public_name(visible, name, at) {
                        if !plain && scope.external_value(i, &key) {
                            external.insert(label.clone());
                        }
                        public.push((label, exports::Export::Global(key.clone().into())));
                    }
                    d.globals.insert(key, value);
                }
                // Resolve pending readers at the first cut where all
                // statically known captures have been initialized.
                if let Some(ready) = frontier.remove(&i) {
                    rows::ProgramPass::delayed(
                        programs.as_mut(),
                        &mut d,
                        &ready,
                        linked_waits.as_mut(),
                        Some(i),
                    )?;
                }
            } else if item.kind() == K::CastDeclaration {
                let (_, header) = cast_headers.next().unwrap();
                header
                    .validate(&mut d, item)
                    .map_err(|e| d.locate(item, e))?;
            } else {
                // A lazy library declaration can extend the initial scope.
                linked_waits = None;
                d.declare(item)?;
            }
            if let Some(plan) = tests.as_deref_mut() {
                plan.end(i, &mut d.steps);
            }
        }
        public.extend(aliases.map(|(_, label, key)| (label, exports::Export::Global(key.into()))));
        d.define_group(&mut group)?;
        if has_initializers {
            // A computed capture can supply a type after its initializer.
            // Retry only components which could not yet be generalized.
            deferred.retain(|f| f.inferred.get().is_none());
            rows::ProgramPass::delayed(
                programs.as_mut(),
                &mut d,
                &deferred,
                linked_waits.as_mut(),
                None,
            )?;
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
        for body in std::mem::take(&mut d.attached.fold_bodies) {
            d.check_fold_body(&body)?;
        }
        let instances = d.attached.results.instances().collect::<Vec<_>>();
        for instance in instances {
            d.check_result_member(&instance)
                .map_err(|e| d.locate(&instance.function.body, e))?;
        }
        #[cfg(test)]
        let prerequisites = d.prerequisite_table(&report_bodies);
        if !plain {
            for item in statements.all() {
                let starts = annotations(item);
                if !matches!(starts, Some([])) {
                    d.require_binding_arrows(item, starts)?;
                }
            }
        }
        if let Some((site, diagnostic)) = d.effects.unhandled() {
            return Err(d.locate(site, diagnostic));
        }
        let mut flow = d.resolve_ports(&root)?;
        d.resolve_layouts()?;
        d.arrays.validate(&d.steps)?;
        d.resolve_centers(&root, &mut flow)?;
        let checked = d
            .globals
            .names
            .values()
            .filter_map(Data::row_definition)
            .filter(|f| f.inferred.get().is_some())
            .map(|f| &f.body);
        if let Some(slots) = &d.deferred {
            d.library.complete_added(slots.added_symbol(), checked)?;
        } else {
            d.library.complete(checked)?;
        }
        let public: exports::Public = public
            .into_iter()
            .map(|(label, key)| (label, d.export_scheme(&key).cloned()))
            .collect();
        d.finish_stored(&root, &public)?;
        // A script that used every method needs no second pass.
        if let Some(run) = entry.run
            && !matches!(report, Some(Inspection::CellLayouts(..)))
        {
            run.finish_methods(&d, &root);
        }
        entry
            .warnings
            .replace(d.entry_warnings(&root, sites.case_blocks)?);
        let mut captured = None;
        let report = match report {
            Some(Inspection::CellLayouts(..)) => return Ok(None),
            Some(Inspection::Completion(_)) => None,
            Some(Inspection::Editor(index, members, target)) => {
                if let Some(index) = index {
                    members.declarations(&d);
                    index.inferred(&d);
                }
                captured = target.map(|t| (t, cps::Capture::finish(&mut d)));
                None
            }
            Some(Inspection::Cps(target)) => {
                captured = Some((target, cps::Capture::finish(&mut d)));
                None
            }
            Some(Inspection::Public(types)) => Some(types),
            Some(Inspection::Check(Some(TypeReport::Public(types)))) => Some(types),
            #[cfg(not(target_family = "wasm"))]
            Some(Inspection::Check(Some(TypeReport::Standard(index)))) => {
                index.collect_methods(&d);
                Some(&mut index.types)
            }
            None | Some(Inspection::Check(None)) => None,
        };
        if let Some(interfaces) = d.interfaces.take() {
            interfaces.finish()?;
        }
        // List centers, overload resolution and scalar expansion are
        // complete. Release their tables before allocating the interval
        // graph. Only CPS lowering can still read the global environment.
        drop(d.list_links);
        drop(d.list_roots);
        drop(d.attached);
        drop(d.decisions);
        drop(d.calls);
        drop(d.scalar_calls);
        if captured.is_none() {
            d.globals = Env::default();
        }
        let links = crate::recursive::branch::Links {
            equal: d.weak.ties,
            flow,
        };
        let shared = if !check_only && d.library.functions.is_empty()
            && links.equal.is_empty() && links.flow.is_empty()
            && d.cells.has_spans()
            // Resumption, capture preparation and Set inspect absolute operands.
            && !d.steps.iter().any(|step| matches!(step, Step::Handler(_) | Step::Defer(_) | Step::Set { .. }))
        {
            revision
                .as_deref_mut()
                .and_then(|r| r.bodies())
                .and_then(|cache| d.cells.link(cache))
        } else {
            None
        };
        let assembled = shared.ok_or_else(|| d.cells.expand(d.render_code.as_ref()));
        if let Some(rev) = revision.as_deref_mut() {
            rev.finish_render(d.render_code.take());
        }
        let code = match assembled {
            Ok(code) => code,
            Err(cells) => {
                let f = Function {
                    bindings: cells,
                    body: Expr::Literal(Value::Bit(false)),
                };
                d.library.functions.insert(0, f);
                d.library.sites.insert(0, root.clone());
                let diagnostic = |e: crate::recursive::branch::Diagnostic| {
                    error(&d.library.sites[e.function], Cause::Branch(e.error))
                };
                let prepared = Program::prepare_script(
                    d.library.functions,
                    links,
                    revision.and_then(|r| r.bodies()),
                )
                .map_err(diagnostic)?;
                if check_only {
                    // RegisterCalls.ordered_subset. A failed order probe may
                    // still succeed after pruning a stop. Deferred steps need
                    // the linked image to check their operand ranges.
                    let kind = |i| Event::kind(&d.publish, i);
                    let valid = match prepared.inspect(&d.steps) {
                        Some(solution) => solution.check_steps(&mut d.steps, kind),
                        None => prepared
                            .link()
                            .map_err(diagnostic)?
                            .check_steps(&mut d.steps, kind),
                    };
                    if !valid {
                        return Err(mismatch(&root));
                    }
                    if report.is_some() {
                        exports::finish(public, &d.stored, report, d.deferred.is_some());
                    }
                    rows::ProgramPass::publish(programs);
                    #[cfg(not(target_family = "wasm"))]
                    cache::Functions::publish(imported);
                    return Ok(None);
                }
                // A solved module still owns its instructions. If selection
                // declines, finish that same module without inferring twice.
                if matches!(
                    captured,
                    Some((cps::Target::Prefer(_) | cps::Target::Execute(_), _))
                ) && let Some(solution) = prepared.inspect(&d.steps)
                    && let Some((target, source)) = captured.take()
                    && !target.needs_script(
                        self,
                        &root,
                        cps::Source::new(items, d.link, &d.bundled, &d.globals),
                        source.resolve(solution.solved_types()),
                        &d.effects.catalog,
                    )
                {
                    if !solution.check_steps(&mut d.steps, |i| Event::kind(&d.publish, i)) {
                        return Err(mismatch(&root));
                    }
                    rows::ProgramPass::publish(programs);
                    #[cfg(not(target_family = "wasm"))]
                    cache::Functions::publish(imported);
                    return Ok(None);
                }
                prepared.link().map_err(diagnostic)?
            }
        };
        if !code.check_steps(&mut d.steps, |i| Event::kind(&d.publish, i)) {
            return Err(mismatch(&root));
        }
        if let Some((target, source)) = captured
            && !target.needs_script(
                self,
                &root,
                cps::Source::new(items, d.link, &d.bundled, &d.globals),
                source.resolve(code.solved_types()),
                &d.effects.catalog,
            )
        {
            rows::ProgramPass::publish(programs);
            #[cfg(not(target_family = "wasm"))]
            cache::Functions::publish(imported);
            return Ok(None);
        }
        if let (Some(plan), Some(link)) = (tests, link) {
            plan.finish(link, entry);
        }
        #[cfg(all(feature = "pdf", not(target_family = "wasm")))]
        if let Some(output) = save {
            let _ = output.record(&code, &d.steps, &d.publish, &d.effects.host_sites, window);
        }
        let mut script = Script::new(code, d.steps, d.publish);
        script.schemes = exports::finish(public, &d.stored, report, d.deferred.is_some());
        script.external_values = external;
        script.host_sites = d.effects.host_sites;
        #[cfg(all(feature = "pdf", not(target_arch = "wasm32")))]
        if let Some(reader) = d.effects.manuscript {
            script.panel_calls = reader.panel_calls;
        }
        if self.render_site.is_some()
            && let Some(link) = link
        {
            script.render_sources = link.sources.iter().map(|(_, file)| file.clone()).collect();
        }
        #[cfg(test)]
        {
            script.constant_hits = d.stored.constant_hits;
            script.method_reports = d.method_reports;
            script.recursive_report = recursive_report;
            script.prerequisites = prerequisites.map(|table| attached::table::Report {
                table,
                queries: d.prerequisite_reports,
                calls: d.dictionary_calls,
                packets: d.effects.packets,
            });
        }
        rows::ProgramPass::publish(programs);
        #[cfg(not(target_family = "wasm"))]
        cache::Functions::publish(imported);
        Ok(Some(script))
    }
}

type Check<T> = Result<T, Diagnostic>;
use flow::Env;
type Fields = HashMap<String, Data>;
type Shapes = super::modules::NameMap<Rc<attached::Shape>>;

// The two declaration spaces have independent IDs. Both can own
// immutable children and slices of children in a recursive frame.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
enum TreeFamily {
    Enum(usize),
    Struct(usize),
}

#[derive(Clone)]
struct ArithmeticEvidence {
    selected: Option<rows::arithmetic::Choice>,
    origin: Node,
}

#[derive(Clone)]
enum Data {
    Manuscript(usize),
    // An abstract parameter has no inspectable representation in its body.
    Abstract(usize),
    Scalar(Base, Expr),
    // A scalar supplied by a call whose SCC is solved with the whole image.
    // A control join may already have a unique upper tag even when
    // the selected value still has the narrower representation.
    Inferred(Expr, Option<Base>),
    Tuple(Rc<[Data]>),
    // Structural elements stay in their original representation. A
    // checked enum center belongs to the list, even when it is empty.
    List(lists::Items),
    Segments(Rc<[lists::Segment]>),
    ListView(Rc<Data>),
    // The first list supplied to the curried node constructor.
    Constructor(crate::effect::nominal::Key, Rc<Vec<Data>>),
    Packed(Rc<lists::Packed>),
    Sequence(usize),
    Dense(dense::Operand),
    Numeric(dense::Function),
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
    ReferenceGet(Rc<Data>),
    ReferenceRun(Rc<Data>),
    CheckedRun(references::Center, Rc<Data>),
    SelectedRun(Rc<references::RunChoice>),
    CheckedUpdate(references::Center, Rc<Data>),
    ReadFirst(usize),
    Patch(Rc<references::Patch>),
    Lambda(Rc<Env>, Node, usize),
    Thunk(Rc<Env>, Rc<super::branch::condition::SavedGroup>, Node),
    Fold(Rc<fold::Partial>),
    // The receiver can be supplied before the last argument.
    Keyed(Rc<Data>, attached::PendingInput),
    Arithmetic(Arithmetic, Rc<Data>, ArithmeticEvidence),
    Restricted(usize, Rc<Data>),
    Continuation(Rc<Env>, Node, Node),
    // Keep the endpoint expressions out of every recursive evaluator frame.
    Range(Rc<flow::Range>),
    Operation(usize, Rc<str>, Node),
    Handler(Rc<effects::Template>, Option<Rc<effects::Bound>>),
    Callback(Rc<effects::Callback>),
    Computation(Rc<effects::Computation>),
    Resume(Rc<effects::Resumption>),
    Queue(usize),
    Closure(usize),
    // A strict prefix saved before dispatching a recursive result.
    ReturnedArgs(usize, Rc<Vec<Data>>),
    Variant(usize, Option<Rc<effects::PacketOrigin>>),
    // A value whose branches have different representations. The slot
    // keeps which branch ran. Only a use that treats every member on its
    // own may open it, so any other use has no arm for it and is refused.
    Choice(usize),
    Parser(Arc<crate::recursive::branch::recognizer::Rule>),
    RuleAction(Rc<rule::Action>),
    Function(Rc<bindings::Definition>),
    OpenMember(Rc<apply::OpenMember>),
    Partial(Rc<apply::Partial>),
    Symbol(Tag, Option<Rc<Data>>),
}

// The native print record needs the register kinds and publications.
// Pending slots cannot be persisted. Writer and element metadata have
// finished their work during compilation and restore as None.
#[cfg_attr(
    all(feature = "pdf", not(target_family = "wasm")),
    derive(serde::Serialize, serde::Deserialize)
)]
enum Event {
    Private,
    Opaque(Kind),
    // Keep compile-time metadata in the register's existing layout slot.
    // Only the list kind is visible to the executor.
    List {
        #[cfg_attr(all(feature = "pdf", not(target_family = "wasm")), serde(skip))]
        writer: Option<lists::Writer>,
        #[cfg_attr(all(feature = "pdf", not(target_family = "wasm")), serde(skip))]
        tag: Option<Base>,
    },
    Root,
    ScalarRoot,
    Write,
    Destination,
    Command,
    #[cfg_attr(all(feature = "pdf", not(target_family = "wasm")), serde(skip))]
    Pending(usize),
}

// Register publication once the program has been checked. A long
// manuscript may have millions of short-lived list registers. The
// executor does not need a writer, type tag or pending slot per entry.
// Deferred evaluations may use locals but must still reject opaque
// registers, even though neither is printed by the ordinary runner.
#[derive(Clone, Copy)]
enum Emission {
    Local,
    Pending,
    Opaque,
    Root,
    ScalarRoot,
    Write,
    Destination,
    Command,
}

impl From<&Event> for Emission {
    fn from(event: &Event) -> Self {
        match event {
            Event::Private | Event::List { .. } => Self::Local,
            Event::Pending(_) => Self::Pending,
            Event::Opaque(_) => Self::Opaque,
            Event::Root => Self::Root,
            Event::ScalarRoot => Self::ScalarRoot,
            Event::Write => Self::Write,
            Event::Destination => Self::Destination,
            Event::Command => Self::Command,
        }
    }
}

// Only store resolved syntax inside calls (depth > 0). Standalone
// bindings rarely repeat a site. Values, pins and diagnostics stay local.
#[derive(Default)]
struct Annotations<'a> {
    active: bool,
    targets: rustc_hash::FxHashMap<Node, (Node, product::AnnotationTarget<'a>)>,
    columns: std::cell::RefCell<HashMap<String, lists::RecordLayout>>,
}

impl<'a> Annotations<'a> {
    // Equal green nodes at the same offset can belong to distinct source
    // roots. A private layout or a lexical alias depends on that root.
    fn target(&self, ty: &Node) -> Option<product::AnnotationTarget<'a>> {
        let (root, target) = self.targets.get(ty)?;
        (ty.ancestors().last().as_ref() == Some(root)).then_some(*target)
    }

    fn remember(&mut self, ty: &Node, target: product::AnnotationTarget<'a>) {
        let root = ty.ancestors().last().unwrap();
        self.targets.insert(ty.clone(), (root, target));
    }

    // Each table starts empty and grows only by insertion. Keeping the
    // allocation for a singleton amortizes small calls across initializers.
    // Release larger tables so later clears never scan a past peak.
    fn suspend(&mut self) -> bool {
        let active = std::mem::take(&mut self.active);
        let columns = self.columns.get_mut();
        if self.targets.len() > 1 || columns.len() > 1 {
            *self = Self::default();
        } else if !self.targets.is_empty() || !columns.is_empty() {
            self.targets.clear();
            columns.clear();
        }
        active
    }
}

struct Driver<'a> {
    cps: Option<Box<cps::Capture>>,
    #[cfg(test)]
    prerequisite_reports: Vec<String>,
    #[cfg(test)]
    dictionary_calls: Vec<attached::table::Call>,
    #[cfg(test)]
    method_reports: Vec<Box<str>>,
    lib: &'a Prelude,
    interfaces: Option<text::Lookup<'a>>,
    library: super::branch::recursion::Library,
    types: super::declarations::Scope,
    link: Option<&'a super::modules::Link>,
    may_use_any: bool,
    selections: Option<&'a editor::Members>,
    entry: Option<&'a Entry<'a>>,
    cells: render::Cells,
    render_code: Option<render::Cache>,
    publish: Vec<Event>,
    globals: Env,
    deferred: Option<Box<rows::Deferred<'a>>>,
    // Reset at the start of one inference attempt. Even an optional
    // lookup can change its answer after a computed initializer.
    missed_slot: std::cell::Cell<bool>,
    // These tables only index syntax by Rowan identity
    // (node address and offset). Keep randomized hashing for source names.
    with_plans: std::cell::RefCell<rustc_hash::FxHashMap<Node, Rc<bindings::with_scope::Plan>>>,
    decisions: rows::Decisions,
    parameters: rustc_hash::FxHashMap<Node, effects::Parameter>,
    checked_scalar_bindings: rustc_hash::FxHashMap<Node, formals::ScalarBinding>,
    annotations: Annotations<'a>,
    calls: Option<Box<apply::Calls>>,
    scalar_calls: scalar_calls::Cache,
    records: rustc_hash::FxHashMap<Node, Rc<[product::Entry]>>,
    record_arms: patterns::RecordArms,
    tagged_product_annotations: patterns::TaggedProductAnnotations,
    chains: expression::Chains,
    single_arms: rustc_hash::FxHashMap<Node, control::SingleArm>,
    branches: Option<control::Branches>,
    strings: rustc_hash::FxHashMap<Node, Rc<[super::format::Chunk]>>,
    statements: rustc_hash::FxHashMap<Node, bindings::LocalStep>,
    body_reads: bindings::Bodies,
    evidence: Option<Rc<rows::Evidence>>,
    shapes: Shapes,
    attached: attached::Catalog,
    methods: bindings::Methods,
    sleeping: rustc_hash::FxHashMap<*const bindings::Definition, Rc<bindings::Definition>>,
    bundled: text::Modules,
    casts: Rc<Casts>,
    /// The module whose conversions apply, when it is not that of the site.
    writer: Option<casts::Module>,
    uses: Vec<ambiguity::Uses>,
    depth: usize,
    // Reference liveness needs an identity only for cells and deferred reentry.
    region: Option<Rc<()>>,
    next_cell: usize,
    cell_planning: Option<references::Planning<'a>>,
    weak: weak::Groups,
    stored: rows::Store,
    effects: effects::Effects,
    layouts: layout::Layouts,
    // Monomorphic results and explicit pins seed center propagation.
    list_roots: Vec<(usize, Base)>,
    list_links: Vec<(usize, usize)>,
    arrays: arrays::Uses,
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
            Some(Event::List { .. }) => Kind::List,
            _ => Kind::Scalar,
        }
    }
}

impl Driver<'_> {
    // Specializations in a single initializer share declarations. A lazy
    // library load ends that interval, even if compilation later resumes.
    #[inline]
    fn with_annotations<T>(&mut self, f: impl FnOnce(&mut Self) -> Check<T>) -> Check<T> {
        debug_assert!(!self.annotations.active);
        self.annotations.active = true;
        let result = f(self);
        self.annotations.suspend();
        result
    }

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
        if let Some(value) = env.local_at(self, name, site) {
            return Ok(Some(value));
        }
        self.nonlocal_value(env, name, site)
    }

    fn nonlocal_value(&self, env: &Env, name: &str, site: &Node) -> Check<Option<Data>> {
        if let Some(value) = self.result_implementation(env, site) {
            return Ok(Some(value.clone()));
        }
        let Some((original, key)) = self.global_entry(env.position, name, site)? else {
            return Ok(None);
        };
        let mut callee = original.clone();
        if let Some(choices) = self.result_choices(env, site) {
            callee.attach_results(choices);
        }
        let roles = self
            .stored
            .resolve_roles(self.role_choices(env, site), site, key, &mut callee);
        if let Some((f, _)) = callee.definition() {
            let arithmetic = env
                .numeric
                .as_ref()
                .and_then(|s| s.calls.get(&u32::from(site.text_range().start())));
            let transmitted = self.representation_arguments(env, site, f);
            if arithmetic.is_some() || transmitted.is_some() || roles.is_some() {
                callee.attach_selection(arithmetic.cloned(), transmitted, roles);
            }
        } else if roles.is_some() {
            callee.attach_selection(None, None, roles);
        }
        Ok(Some(callee))
    }

    fn lookup_global<'d>(
        &'d self,
        env: &'d Env,
        name: &str,
        site: &Node,
    ) -> Check<Option<&'d Data>> {
        if let Some(value) = self.result_implementation(env, site) {
            return Ok(Some(value));
        }
        self.global_at(env.position, name, site)
    }

    fn global_at(&self, position: Option<usize>, name: &str, site: &Node) -> Check<Option<&Data>> {
        Ok(self.global_entry(position, name, site)?.map(|(v, _)| v))
    }

    // A deferred function already has a portable scheme. Publishing
    // its type alone must not instantiate a definition.
    fn export_scheme<'a>(&'a self, export: &'a exports::Export<'_>) -> Option<&'a Arc<Scheme>> {
        match export {
            exports::Export::Deferred(i) => Some(self.deferred.as_ref()?.scheme(*i)),
            exports::Export::Global(key) => self.stored.original(key, self.linked_value(key)?),
            exports::Export::Method(f) => f.inferred.get(),
        }
    }

    // Linked reexports keep the canonical key even across library boundaries.
    fn linked_value(&self, key: &str) -> Option<&Data> {
        let value = self.globals.get(key).or_else(|| self.bundled.imported(key));
        if value.is_none() {
            self.missed_slot.set(true);
        }
        value
    }

    fn global_entry(
        &self,
        position: Option<usize>,
        name: &str,
        site: &Node,
    ) -> Check<Option<(&Data, Option<&str>)>> {
        if let Some(value) = self.bundled.local(name, site) {
            return Ok(Some((value, None)));
        }
        if let Some(link) = self.link
            && let Some(key) =
                link.value_key(position, name, site, || self.globals.get(name).is_some())?
        {
            if let Some(slots) = &self.deferred
                && let Some((i, item)) = link.file_local(name, key)
                && let Some(value) = slots.get(i, item, &self.library)
            {
                return Ok(Some((value, Some(key))));
            }
            return self
                .linked_value(key)
                .map(|v| Some((v, Some(key))))
                .ok_or_else(|| error(site, Cause::BeforeInitialization(name.into())));
        }
        if let Some(key) = self.bundled.imports.named(name) {
            return Ok(self.bundled.imported(key).map(|v| (v, None)));
        }
        if let Some(value) = self.globals.get(name) {
            return Ok(Some((value, None)));
        }
        Ok(self
            .bundled
            .imports
            .lookup(name, site)?
            .and_then(|key| self.bundled.imported(key))
            .map(|v| (v, None)))
    }
}

impl Data {
    fn incompatible(&self, site: &Node, required: &str) -> Diagnostic {
        let mut diagnostic = mismatch(site);
        let actual = match self {
            Self::Scalar(base, _) => base.name().to_owned(),
            Self::Tuple(items) => format!("tuple({})", items.len()),
            Self::Record(Some(_), _) if self.is_reference() => "std::prelude::ref".to_owned(),
            Self::Record(Some(owner), _) => owner.clone(),
            Self::Record(None, fields) => {
                let mut keys = fields.keys().map(String::as_str).collect::<Vec<_>>();
                keys.sort_unstable();
                format!("record {{{}}}", keys.join(", "))
            }
            Self::Symbol(Tag::Symbol(tag), _) => format!("polymorphic variant {{{tag}}}"),
            Self::Arithmetic(..) => "function".to_owned(),
            value if value.dispatchable() => "function".to_owned(),
            _ => return diagnostic,
        };
        if actual != required {
            diagnostic.shape = Some(Box::new(ShapeMismatch {
                actual,
                required: required.to_owned(),
                related: None,
            }));
        }
        diagnostic
    }
}

// §5.8. Only a failed field projection after method resolution can
// demand a structural record. Preserve the unknown member and its span.
fn missing_projection(site: &Node, name: &str, receiver: Option<&str>) -> Diagnostic {
    let mut diagnostic = error(site, Cause::Unknown(name.into()));
    if let Some(actual) = receiver {
        diagnostic.shape = Some(Box::new(ShapeMismatch {
            actual: actual.to_owned(),
            required: format!("record {{{name}}}"),
            related: None,
        }));
    }
    diagnostic
}

fn mismatch(site: &Node) -> Diagnostic {
    error(site, Cause::InconsistentTypes)
}

// The next node after a name is often an argument. A dependency
// only needs its cursor for a qualified path. Skip intervening tokens
// exactly as next_sibling does, including at a zero-width occurrence.
fn path_tail(site: &Node) -> Option<Node> {
    let parent = site.parent()?;
    let green = parent.green();
    let next = green
        .children()
        .skip(site.index() + 1)
        .find_map(rowan::NodeOrToken::into_node)?;
    if next.kind() == K::PathTail.into() {
        site.next_sibling()
    } else {
        None
    }
}

fn single(n: &Node) -> Check<Node> {
    // A speculative read of an application should not materialize
    // cursors for both the head and the first argument on failure.
    let green = n.green();
    if green.children().len() > 1
        && green
            .children()
            .filter_map(rowan::NodeOrToken::into_node)
            .nth(1)
            .is_some()
    {
        return Err(unsupported(n));
    }
    n.first_child().ok_or_else(|| unsupported(n))
}

// Derived GreenNode equality recurses through the entire tree. Keep
// just the current pair of paths for deep bodies and patterns.
pub(super) fn same_tree(left: &rowan::GreenNodeData, right: &rowan::GreenNodeData) -> bool {
    use rowan::NodeOrToken::{Node, Token};
    if std::ptr::eq(left, right) {
        return true;
    }
    let mut path = smallvec::SmallVec::<[_; 8]>::new();
    let mut pair = (left, right);
    loop {
        let (a, b) = pair;
        if a.kind() != b.kind()
            || a.text_len() != b.text_len()
            || a.children().len() != b.children().len()
        {
            return false;
        }
        path.push(a.children().zip(b.children()));
        loop {
            let Some(kids) = path.last_mut() else {
                return true;
            };
            match kids.next() {
                Some((Node(a), Node(b))) => {
                    pair = (a, b);
                    break;
                }
                Some((Token(a), Token(b))) if a == b => {}
                Some(_) => return false,
                None => {
                    path.pop();
                }
            }
        }
    }
}
