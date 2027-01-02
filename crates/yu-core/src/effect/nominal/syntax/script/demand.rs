//! §2.1. Check the dependencies of executable roots before running.
//! Both views use the ordinary compiler at the original source offsets.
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
    /// Execute once, then validate the remaining declarations.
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

    /// Report advice as each phase completes, before execution for the first view.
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
        let collect_literals = |link| {
            let mut strings = std::collections::BTreeSet::new();
            render::math_literals(&surface.root, link, |s| {
                strings.insert(s.to_owned());
            });
            strings
        };
        #[cfg(all(feature = "pdf", not(target_family = "wasm")))]
        let draft = {
            let mut inputs = None;
            if print_cache
                && let Some(script) = cache::print::restore(lib, &surface, text, &mut inputs)
            {
                let target = RunTarget::Script(&script, Some(collect_literals(None)));
                return execute(target).map_err(ScriptError::Runtime);
            }
            std::cell::Cell::new(inputs)
        };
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
            literals = Some(collect_literals(link.as_ref()));
            renderer = lib.clone();
            renderer.render_site = Some(("paper", "site"));
            &renderer
        } else {
            lib
        };
        // The partitioner has no edges for a file's infix bindings.
        let split = if locking || link.is_some() || surface.sites.infixes.active() {
            None
        } else {
            Partition::read(&surface.root)
        };
        #[cfg(all(feature = "pdf", not(target_family = "wasm")))]
        let capture = (print_cache && split.is_none() && literals.is_some())
            .then(cache::print::Capture::default);
        let methods = rows::RunHeaders::new(split.as_ref().map_or(&[], |p| p.shared.as_slice()));
        let compile = |items: Option<&[Node]>, inspection: Option<Inspection<'_>>| {
            let reuse = items.map(Reuse::Items);
            #[cfg(all(feature = "pdf", not(target_family = "wasm")))]
            if let Some(capture) = &capture
                && let Some(linked) = &link
                && let Some(mut inputs) =
                    document::Inputs::for_capture(&surface, text, linked, draft.take())
            {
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
            let mut entry = Entry::new(file, Some(text));
            // The CLI also asks about rendering for regular files. Use
            // the actual document and link, not the caller's capability.
            if (!matches!(inspection, Some(Inspection::Check(_)))
                || methods.remaining.get()
                || methods.sharing())
                && !locking
                && !surface.sites.infixes.active()
                && link.is_none()
                && !surface
                    .root
                    .last_child()
                    .is_some_and(|n| n.kind() == K::Manuscript)
            {
                entry.run = Some(&methods);
            }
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
        let mut program = None;
        let mut warn = warn;
        let (result, reported) = {
            // Skip source capture for services with no register implementation.
            // The operation catalogue decides eligibility for remaining requests.
            let eligible = prefer_registers && literals.is_none() && registers(&surface);
            let inspection = eligible.then_some(Inspection::Cps(cps::Target::Prefer(&mut program)));
            let (script, warnings) = compile(split.as_ref().map(|p| p.now.as_slice()), inspection)
                .map_err(ScriptError::Compile)?;
            if let Some(warn) = warn.as_deref_mut() {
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
                && let (Some(request), Some(link), Some(image)) =
                    (request.as_ref(), link.as_ref(), &program)
            {
                let _ = request.publish(link, image);
            }
            let target = match (&program, &script) {
                (Some(p), None) => RunTarget::Registers(p),
                (None, Some(s)) => RunTarget::Script(s, literals),
                _ => unreachable!("exactly one image is prepared"),
            };
            (execute(target), warnings)
        };
        // No fallback past the execution boundary, including on abort.
        // Check the remaining declarations without generating a second
        // executable. Only a successful check can authorize a future hit.
        methods.checking.set(true);
        let check = (split.is_some() || methods.remaining.get())
            .then(|| match split {
                Some(p) => p.later,
                None => methods.declarations.take(),
            })
            .and_then(|later| {
                let warnings = match compile(later.as_deref(), Some(Inspection::Check(None))) {
                    Ok((_, warnings)) => warnings,
                    Err(e) => return Some(e),
                };
                if let Some(warn) = warn {
                    // Some advice inspects the whole syntax tree, and a
                    // provider may be checked in both views.
                    let mut previous = reported.iter().peekable();
                    for warning in &warnings {
                        while previous
                            .next_if(|w| w.range.start < warning.range.start)
                            .is_some()
                        {}
                        if !previous
                            .clone()
                            .take_while(|w| w.range.start == warning.range.start)
                            .any(|w| w == warning)
                        {
                            warn(warning);
                        }
                    }
                }
                #[cfg(not(target_family = "wasm"))]
                if reported.is_empty()
                    && warnings.is_empty()
                    && let (Some(request), Some(image)) = (request, &program)
                {
                    let _ = request.publish_flat(image);
                }
                None
            });
        match (result, check) {
            (Ok(values), None) => Ok(values),
            (Ok(_), Some(e)) => Err(ScriptError::AfterRun(e)),
            (Err(e), None) => Err(ScriptError::Runtime(e)),
            (Err(e), Some(d)) => Err(ScriptError::Both(e, d)),
        }
    }
}

// SharedProviders.overlap_exact. Both environments contain every
// provider reached across the cut. The executable keeps the first view.
struct Partition {
    now: Vec<Node>,
    shared: Vec<Node>,
    later: Option<Vec<Node>>,
}

impl Partition {
    fn read(root: &Node) -> Option<Self> {
        let mut names = HashMap::new();
        let mut values = HashSet::new();
        let mut items = Vec::new();
        let mut strict = Vec::new();
        let mut structures = false;
        for item in root.children() {
            let i = items.len();
            match item.kind() {
                K::BindingStatement => {
                    let header = item.first_child()?;
                    if !matches!(
                        tokens(&header).next()?.kind(),
                        K::MyKw | K::OurKw | K::PubKw
                    ) {
                        return None;
                    }
                    let pattern = header.first_child()?;
                    if pattern.children().any(|n| n.kind() == K::PatternFieldTail) {
                        return None;
                    }
                    if modules::function(&item) {
                        let binder = pattern.first_child()?;
                        let name = plain_identifier(&binder)?;
                        if binder.kind() != K::IdentifierPattern
                            || names.insert(name.to_owned(), i).is_some()
                        {
                            return None;
                        }
                    } else {
                        values.extend(binders::names(&pattern).ok()?);
                        strict.push(i);
                    }
                }
                // Keep all type headers and any ordinary function named
                // by their methods. The receiver solver will only open
                // the methods selected by these roots.
                K::StructDeclaration => {
                    structures = true;
                    strict.push(i);
                }
                K::OperatorChain | K::ForStatement | K::PostfixIfExpression => strict.push(i),
                _ => return None,
            }
            items.push(item);
        }
        if names.is_empty() || strict.is_empty() || values.iter().any(|v| names.contains_key(v)) {
            return None;
        }
        let mut graph = Demand::new(items.len());
        let mut needed = vec![false; items.len()];
        let mut remaining = names.len();
        for i in strict {
            needed[i] = true;
            graph.scan(i, &items[i], &names, &values, false)?;
            // Strict statements only occur in the first view. Their
            // direct reads are roots, not candidates for recursion.
            for j in graph.edges[i].drain(..) {
                if !std::mem::replace(&mut needed[j], true) {
                    remaining -= 1;
                    if remaining == 0 {
                        return None;
                    }
                }
            }
        }
        for &i in names.values() {
            graph.scan(i, &items[i], &names, &values, true)?;
        }
        let edges = graph.dependencies(&mut needed);
        close(&edges, &mut needed);
        if needed.iter().all(|&b| b) {
            return None;
        }
        // Walk only edges leaving the as yet unchecked functions,
        // then close their boundary inside the already reached graph.
        // No need to construct or walk a second graph after execution.
        let mut overlap = vec![false; items.len()];
        if structures {
            // The late view needs the original type headers and captures.
            for i in names.into_values() {
                overlap[i] = needed[i];
            }
        } else {
            for (i, targets) in edges.iter().enumerate() {
                if !needed[i] {
                    for &j in targets {
                        overlap[j] = needed[j];
                    }
                }
            }
            close(&edges, &mut overlap);
        }
        let mut now = Vec::new();
        let mut shared = Vec::new();
        let mut later = (!structures).then(Vec::new);
        for (i, item) in items.into_iter().enumerate() {
            if overlap[i] {
                shared.push(item.clone());
            }
            if needed[i] {
                now.push(item.clone());
            }
            if (!needed[i] || overlap[i])
                && let Some(rest) = &mut later
            {
                rest.push(item);
            }
        }
        Some(Self { now, shared, later })
    }
}

fn close(edges: &[Vec<usize>], marked: &mut [bool]) {
    let mut work: Vec<_> = marked
        .iter()
        .enumerate()
        .filter_map(|(i, &b)| b.then_some(i))
        .collect();
    while let Some(i) = work.pop() {
        for &j in &edges[i] {
            if !std::mem::replace(&mut marked[j], true) {
                work.push(j);
            }
        }
    }
}

struct Demand {
    edges: Vec<Vec<usize>>,
    captures: Vec<bool>,
    cases: Vec<bool>,
}

impl Demand {
    fn new(n: usize) -> Self {
        Self {
            edges: vec![Vec::new(); n],
            captures: vec![false; n],
            cases: vec![false; n],
        }
    }

    // Overapproximate reads, including labels, shadowed occurrences and
    // parameters. Skip only the defining name itself: treating that as a
    // self-call would classify every function as recursive.
    fn scan(
        &mut self,
        i: usize,
        item: &Node,
        names: &HashMap<String, usize>,
        values: &HashSet<String>,
        mut defining: bool,
    ) -> Option<()> {
        let green = item.green();
        let mut stack = smallvec::SmallVec::<[_; 12]>::new();
        stack.push(green.children());
        while let Some(rest) = stack.last_mut() {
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
                    self.cases[i] |= n.kind() == K::CaseExpression.into();
                    stack.push(n.children());
                }
                Some(rowan::NodeOrToken::Token(t)) => {
                    if t.kind() == K::SigilIdentifier.into() {
                        self.captures[i] = true;
                    }
                    if t.kind() != K::Identifier.into() && t.kind() != K::Operator.into() {
                        continue;
                    }
                    if let Some(&j) = names.get(t.text()) {
                        if defining && i == j {
                            defining = false;
                        } else {
                            self.edges[i].push(j);
                        }
                    } else if !values.is_empty() && values.contains(t.text()) {
                        self.captures[i] = true;
                    }
                }
            }
        }
        (!defining).then_some(())
    }

    fn dependencies(mut self, needed: &mut [bool]) -> Vec<Vec<usize>> {
        let mut readers = vec![Vec::new(); self.edges.len()];
        for (i, targets) in self.edges.iter().enumerate() {
            for &j in targets {
                readers[j].push(i);
            }
        }
        // branch/recursion.rs selects a compiled calling convention from
        // cycles and lifted cases downwards. Peel off nodes with no
        // remaining readers, counting a case owner as its own reader.
        let mut counts: Vec<_> = readers
            .iter()
            .zip(self.cases)
            .map(|(r, case)| r.len() + usize::from(case))
            .collect();
        let mut work: Vec<_> = counts
            .iter()
            .enumerate()
            .filter_map(|(i, &n)| (n == 0).then_some(i))
            .collect();
        while let Some(i) = work.pop() {
            for &j in &self.edges[i] {
                counts[j] -= 1;
                if counts[j] == 0 {
                    work.push(j);
                }
            }
        }
        for (i, targets) in self.edges.iter_mut().enumerate() {
            targets.extend(readers[i].iter().copied().filter(|&j| counts[j] != 0));
        }
        // Computed bindings and cells can carry weak variables. Keep
        // transitive readers in the same driver as initialization, even
        // through a dependency introduced by a calling convention.
        if self.captures.iter().any(|&b| b) {
            for (i, targets) in self.edges.iter().enumerate() {
                if counts[i] != 0 {
                    readers[i].extend(targets);
                }
            }
            close(&readers, &mut self.captures);
            for (n, capture) in needed.iter_mut().zip(self.captures) {
                *n |= capture;
            }
        }
        self.edges
    }
}
