//! §2.1. Keep a whole connected set of declarations together. The
//! partition is only an optimization. Both halves use the ordinary
//! compiler, on the original nodes and at their original source offsets.
use super::*;
use crate::effect::nominal::syntax::{binders, modules};
use std::{collections::HashSet, path::Path};

#[derive(Debug)]
pub enum ScriptError {
    /// The VM has not run.
    Compile(Diagnostic),
    Runtime(RunError),
    /// The VM returned successfully before this diagnostic.
    AfterRun(Diagnostic),
    Both(RunError, Diagnostic),
}

/// A single choice after validation. Only the script path can use a
/// renderer or return the host's root values.
#[doc(hidden)]
pub enum RunTarget<'a> {
    Registers(&'a cps::Program),
    Script(&'a Script, Option<std::collections::BTreeSet<String>>),
}

/// Preparation has no execution effects. Only a saved standard entry can
/// avoid constructing the prelude. Every other client checks fresh.
#[doc(hidden)]
pub struct RunInput<'a> {
    text: &'a Arc<str>,
    file: Option<&'a Path>,
    render: bool,
    prefer_registers: bool,
    input: Input<'a>,
    #[cfg(all(feature = "pdf", not(target_family = "wasm")))]
    print_cache: bool,
    warn: Option<&'a mut dyn FnMut(&Warning)>,
    #[cfg(not(target_family = "wasm"))]
    request: Option<cache::Request<'a>>,
    #[cfg(not(target_family = "wasm"))]
    lock: Option<&'a mut super::super::realm::Lock>,
}

enum Input<'a> {
    #[cfg(not(target_family = "wasm"))]
    Ready(Box<cps::Program>),
    #[cfg(all(feature = "pdf", not(target_family = "wasm")))]
    Printed(Box<cache::print::Checked>),
    Check(&'a Prelude),
}

fn registers(surface: &super::super::surface::Surface) -> bool {
    !surface.net
        && !surface.float_rows
        && !surface.hdf5
        && !surface.read_stream
        && !surface.testing
        && surface.sites.embeds.is_empty()
}

#[cfg(not(target_family = "wasm"))]
pub(super) fn whole(surface: &super::super::surface::Surface) -> bool {
    registers(surface) && Partition::read(&surface.root).is_none()
}

impl Prelude {
    /// Execute once, then validate independent private declarations.
    /// A compile error may therefore follow externally visible effects.
    /// Use compile_at first when the entire script must pass before I/O.
    pub fn run_at(
        &self,
        text: Arc<str>,
        file: Option<&Path>,
        out: &mut impl io::Write,
        depth: usize,
        host: Host,
        args: &[String],
    ) -> Result<Vec<String>, ScriptError> {
        self.run_entry(text, file, false, |script, _| {
            script.run_with_args(out, depth, host, args)
        })
    }

    /// Select a renderer from the actual linked dependencies. Commands are
    /// produced only by execution, never by scanning the manuscript text.
    #[doc(hidden)]
    pub fn run_entry(
        &self,
        text: Arc<str>,
        file: Option<&Path>,
        render: bool,
        execute: impl FnOnce(
            &Script,
            Option<std::collections::BTreeSet<String>>,
        ) -> Result<Vec<String>, RunError>,
    ) -> Result<Vec<String>, ScriptError> {
        self.run_selected(text, file, render, false, |target| {
            let RunTarget::Script(script, literals) = target else {
                unreachable!("only the script was requested")
            };
            execute(script, literals)
        })
    }

    /// Ordinary CLI execution. The caller decides which host features
    /// it needs. The checker and source compiler decide eligibility.
    #[doc(hidden)]
    pub fn run_selected(
        &self,
        text: Arc<str>,
        file: Option<&Path>,
        render: bool,
        prefer_registers: bool,
        execute: impl FnOnce(RunTarget<'_>) -> Result<Vec<String>, RunError>,
    ) -> Result<Vec<String>, ScriptError> {
        RunInput {
            text: &text,
            file,
            render,
            prefer_registers,
            input: Input::Check(self),
            #[cfg(all(feature = "pdf", not(target_family = "wasm")))]
            print_cache: false,
            warn: None,
            #[cfg(not(target_family = "wasm"))]
            request: None,
            #[cfg(not(target_family = "wasm"))]
            lock: None,
        }
        .execute(execute)
    }
}

impl<'a> RunInput<'a> {
    pub fn standard(
        text: &'a Arc<str>,
        file: Option<&'a Path>,
        render: bool,
        prefer_registers: bool,
    ) -> Result<Self, Diagnostic> {
        Self::standard_with_lock(
            text,
            file,
            render,
            prefer_registers,
            #[cfg(not(target_family = "wasm"))]
            None,
        )
    }

    #[doc(hidden)]
    pub fn standard_with_lock(
        text: &'a Arc<str>,
        file: Option<&'a Path>,
        render: bool,
        prefer_registers: bool,
        #[cfg(not(target_family = "wasm"))] mut lock: Option<&'a mut super::super::realm::Lock>,
    ) -> Result<Self, Diagnostic> {
        #[cfg(not(target_family = "wasm"))]
        let request = file
            .filter(|_| prefer_registers)
            .and_then(|path| cache::Request::new(path, text));
        #[cfg(not(target_family = "wasm"))]
        let input = match request
            .as_ref()
            .and_then(|request| request.load(lock.as_deref_mut()))
        {
            Some(image) => Input::Ready(Box::new(image)),
            None => Input::Check(Prelude::standard()?),
        };
        #[cfg(target_family = "wasm")]
        let input = Input::Check(Prelude::standard()?);
        Ok(Self {
            text,
            file,
            render,
            prefer_registers,
            input,
            #[cfg(all(feature = "pdf", not(target_family = "wasm")))]
            print_cache: false,
            warn: None,
            #[cfg(not(target_family = "wasm"))]
            request,
            #[cfg(not(target_family = "wasm"))]
            lock,
        })
    }

    /// Reuse the checked execution tape only for the native print CLI.
    /// It carries no editor analysis or exported type signatures.
    #[cfg(all(feature = "pdf", not(target_family = "wasm")))]
    #[doc(hidden)]
    #[must_use]
    pub fn for_print(mut self) -> Self {
        if self.render
            && let Input::Check(lib) = self.input
            && !self.lock.as_ref().is_some_and(|l| l.requires_full_check())
            && let Some(file) = self.file
            && let Some(request) = cache::Request::new(file, self.text)
        {
            if let Some(image) = request.load_print(lib, file, self.lock.as_deref_mut()) {
                self.input = Input::Printed(Box::new(image));
            }
            self.request = Some(request);
            self.print_cache = true;
        }
        self
    }

    /// Report the advice of the checker before the program starts.
    #[must_use]
    pub fn warn(mut self, report: &'a mut dyn FnMut(&Warning)) -> Self {
        self.warn = Some(report);
        self
    }

    pub fn execute(
        self,
        execute: impl FnOnce(RunTarget<'_>) -> Result<Vec<String>, RunError>,
    ) -> Result<Vec<String>, ScriptError> {
        let Self {
            text,
            file,
            render,
            prefer_registers,
            input,
            #[cfg(all(feature = "pdf", not(target_family = "wasm")))]
            print_cache,
            warn,
            #[cfg(not(target_family = "wasm"))]
            request,
            #[cfg(not(target_family = "wasm"))]
            mut lock,
        } = self;
        let lib = match input {
            #[cfg(not(target_family = "wasm"))]
            Input::Ready(image) => {
                return execute(RunTarget::Registers(&image)).map_err(ScriptError::Runtime);
            }
            #[cfg(all(feature = "pdf", not(target_family = "wasm")))]
            Input::Printed(saved) => {
                let cache::print::Checked { script, strings } = *saved;
                return execute(RunTarget::Script(&script, Some(strings)))
                    .map_err(ScriptError::Runtime);
            }
            Input::Check(lib) => lib,
        };
        // A locking run must finish checking before any initialization.
        #[cfg(not(target_family = "wasm"))]
        let locking = lock.as_ref().is_some_and(|plan| plan.requires_full_check());
        #[cfg(target_family = "wasm")]
        let locking = false;
        let surface = lib
            .surface_for_lock(
                text.clone(),
                file,
                #[cfg(not(target_family = "wasm"))]
                lock.as_deref_mut(),
            )
            .map_err(ScriptError::Compile)?;
        let link = lib
            .link_with_lock(
                &surface,
                file,
                false,
                None,
                None,
                #[cfg(not(target_family = "wasm"))]
                lock,
            )
            .map_err(ScriptError::Compile)?;
        let mut renderer;
        let mut literals = None;
        let lib = if render && link.as_ref().is_some_and(|l| l.uses_typeset()) {
            let mut strings = std::collections::BTreeSet::new();
            render::math_literals(&surface.root, link.as_ref(), |s| {
                strings.insert(s.to_owned());
            });
            literals = Some(strings);
            renderer = lib.clone();
            renderer.render_site = Some(("paper", "site"));
            &renderer
        } else {
            lib
        };
        // The partitioner has no edges for a file's infix bindings.
        let split = if locking || surface.sites.infixes.active() {
            None
        } else {
            Partition::read(&surface.root)
        };
        #[cfg(all(feature = "pdf", not(target_family = "wasm")))]
        let capture = (print_cache && split.is_none() && literals.is_some())
            .then(cache::print::Capture::default);
        let compile = |items: Option<&[Node]>, inspection: Option<Inspection<'_>>| {
            let reuse = items.map(Reuse::Items);
            #[cfg(all(feature = "pdf", not(target_family = "wasm")))]
            if let Some(capture) = &capture
                && let Some(linked) = &link
                && let Some((key, mut inputs)) = document::Inputs::printable(&surface, text, linked)
            {
                if let Some(script) = cache::print::restore(lib, &surface, linked, &key, &inputs) {
                    return Ok((Some(script), Vec::new()));
                }
                // As in ManuscriptSession, a specialized expression may
                // require a literal. Discard that attempt's diagnostics,
                // then let the ordinary compiler decide in a fresh entry.
                let entry = Entry::new(file, Some(text));
                if let Ok(Some(script)) = lib.compile_body(
                    surface.clone(),
                    &link,
                    &entry,
                    false,
                    None,
                    None,
                    Some(Reuse::Print(capture, Some(&mut inputs))),
                ) {
                    return Ok((Some(script), entry.warnings.take()));
                }
            }
            #[cfg(all(feature = "pdf", not(target_family = "wasm")))]
            let reuse = reuse.or_else(|| capture.as_ref().map(|c| Reuse::Print(c, None)));
            let entry = Entry::new(file, Some(text));
            let compiled = lib.compile_body(
                surface.clone(),
                &link,
                &entry,
                false,
                inspection,
                None,
                reuse,
            );
            compiled
                .map(|script| (script, entry.warnings.take()))
                .map_err(|e| entry.publish(e))
        };
        let result = {
            let mut program = None;
            // Skip source capture for services with no register implementation.
            // The operation catalogue decides eligibility for remaining requests.
            let eligible = prefer_registers && literals.is_none() && registers(&surface);
            let inspection = eligible.then_some(Inspection::Cps(cps::Target::Prefer(&mut program)));
            let (script, warnings) = compile(split.as_ref().map(|p| p.now.as_slice()), inspection)
                .map_err(ScriptError::Compile)?;
            if let Some(warn) = warn {
                warnings.iter().for_each(warn);
            }
            #[cfg(all(feature = "pdf", not(target_family = "wasm")))]
            if warnings.is_empty()
                && let (Some(capture), Some(request), Some(link), Some(strings)) = (
                    capture.as_ref(),
                    request.as_ref(),
                    link.as_ref(),
                    literals.as_ref(),
                )
            {
                let _ = request.publish_print(link, capture, strings);
            }
            // A saved image runs without a check, so it could not repeat
            // the warnings.
            #[cfg(not(target_family = "wasm"))]
            if split.is_none()
                && warnings.is_empty()
                && let (Some(request), Some(link), Some(image)) = (request, link.as_ref(), &program)
            {
                let _ = request.publish(link, image);
            }
            let target = match (&program, &script) {
                (Some(p), None) => RunTarget::Registers(p),
                (None, Some(s)) => RunTarget::Script(s, literals),
                _ => unreachable!("exactly one image is prepared"),
            };
            execute(target)
        };
        // No fallback past the execution boundary, including on abort.
        let check = split.and_then(|p| compile(Some(&p.later), None).err());
        match (result, check) {
            (Ok(values), None) => Ok(values),
            (Ok(_), Some(e)) => Err(ScriptError::AfterRun(e)),
            (Err(e), None) => Err(ScriptError::Runtime(e)),
            (Err(e), Some(d)) => Err(ScriptError::Both(e, d)),
        }
    }
}

struct Partition {
    now: Vec<Node>,
    later: Vec<Node>,
}

impl Partition {
    fn read(root: &Node) -> Option<Self> {
        let mut names = HashMap::new();
        let mut items = Vec::new();
        let mut strict = Vec::new();
        for item in root.children() {
            let i = items.len();
            match item.kind() {
                K::BindingStatement if modules::function(&item) && !exports::public(&item) => {
                    let header = item.first_child()?;
                    if tokens(&header).next()?.kind() != K::MyKw {
                        return None;
                    }
                    let binder = header.first_child()?.first_child()?;
                    let name = plain_identifier(&binder)?;
                    if binder.kind() != K::IdentifierPattern
                        || names.insert(name.to_owned(), i).is_some()
                    {
                        return None;
                    }
                }
                K::BindingStatement
                | K::OperatorChain
                | K::ForStatement
                | K::PostfixIfExpression => strict.push(i),
                // Keep linked modules, roles, operator declarations and
                // manuscript rendering in their original shared scope.
                _ => return None,
            }
            items.push(item);
        }
        if names.is_empty() || strict.is_empty() {
            return None;
        }
        let mut graph = Demand::new(items.len());
        let mut params = HashSet::new();
        // Look at the roots first. Most scripts use all of their helpers,
        // so stop as soon as there is nothing left to defer.
        for &i in &strict {
            graph.require(i);
        }
        for i in strict {
            graph.scan(i, &items[i], &names, &params)?;
            if graph.work.len() == items.len() {
                return None;
            }
        }
        for &i in names.values() {
            let item = &items[i];
            params.clear();
            if !graph.required[i] {
                for part in item.first_child()?.first_child()?.children().skip(1) {
                    if matches!(
                        part.kind(),
                        K::PatternCallTail | K::PatternMlApplicationTail
                    ) {
                        for arg in part.children() {
                            binders::extend(&arg, &mut params).ok()?;
                        }
                    }
                }
            }
            graph.scan(i, item, &names, &params)?;
        }
        graph.close();
        if graph.required.iter().all(|x| *x) {
            return None;
        }
        let mut now = Vec::new();
        let mut later = Vec::new();
        for (item, needed) in items.into_iter().zip(graph.required) {
            if needed {
                now.push(item);
            } else {
                later.push(item);
            }
        }
        Some(Self { now, later })
    }
}

struct Demand {
    edges: Vec<Vec<usize>>,
    required: Vec<bool>,
    work: Vec<usize>,
}

impl Demand {
    fn new(n: usize) -> Self {
        Self {
            edges: vec![Vec::new(); n],
            required: vec![false; n],
            work: Vec::new(),
        }
    }

    fn require(&mut self, i: usize) {
        if !std::mem::replace(&mut self.required[i], true) {
            self.work.push(i);
        }
    }

    // Include *all* occurrences of candidate names, even pattern binders,
    // labels and shadowing declarations. A false edge can only move work
    // earlier. An unresolved global or computed capture keeps its reader
    // in the original scope. Avoid creating red nodes for token visits.
    fn scan(
        &mut self,
        i: usize,
        item: &Node,
        names: &HashMap<String, usize>,
        params: &HashSet<String>,
    ) -> Option<()> {
        let green = item.green();
        let mut stack = smallvec::SmallVec::<[(_, _); 12]>::new();
        stack.push((green.kind(), green.children()));
        while let Some((kind, rest)) = stack.last_mut() {
            match rest.next() {
                None => {
                    stack.pop();
                }
                Some(rowan::NodeOrToken::Node(n)) => {
                    if n.kind() == K::InlineDocumentExpression.into()
                        || n.kind() == K::BlockDocumentExpression.into()
                        || n.kind() == K::RuleExpression.into()
                        || n.kind() == K::RuleLiteral.into()
                    {
                        return None;
                    }
                    stack.push((n.kind(), n.children()));
                }
                Some(rowan::NodeOrToken::Token(t)) => {
                    if t.kind() == K::SigilIdentifier.into() {
                        self.require(i);
                    }
                    if t.kind() != K::Identifier.into() && t.kind() != K::Operator.into() {
                        continue;
                    }
                    if let Some(&j) = names.get(t.text()) {
                        if self.required[i] {
                            self.require(j);
                        } else if self.required[j] {
                            self.require(i);
                        } else if i != j {
                            self.edges[i].push(j);
                            self.edges[j].push(i);
                        }
                    } else if (*kind == K::IdentifierExpression.into()
                        || *kind == K::PrefixOperatorUse.into()
                        || *kind == K::NullfixOperatorUse.into())
                        && t.kind() == K::Identifier.into()
                        && !self.required[i]
                        && !matches!(t.text(), "true" | "false")
                        && !params.contains(t.text())
                    {
                        self.require(i);
                    }
                }
            }
        }
        Some(())
    }

    fn close(&mut self) {
        while let Some(i) = self.work.pop() {
            for &j in &self.edges[i] {
                if !std::mem::replace(&mut self.required[j], true) {
                    self.work.push(j);
                }
            }
        }
    }
}
