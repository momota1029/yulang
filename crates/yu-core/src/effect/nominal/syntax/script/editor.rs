//! Read-only inspection of one revision. All locations refer to the
//! original UTF-8 text, including when the compiler lowers a manuscript.
use super::super::{self as syntax, modules::Link};
use super::{Diagnostic, Driver, Inspection, K, Node, Prelude, tokens};
use serde::Serialize;
use std::{
    collections::{HashMap, HashSet},
    ops::Range,
    path::{Path, PathBuf},
    sync::Arc,
};
use yu_syntax::{SyntaxToken, parse_file, scan_header};

#[doc(hidden)]
pub mod attachment;
mod bindings;
#[doc(hidden)]
pub mod citation;
mod colors;
mod completion;
mod members;
pub use members::Member;
pub(super) use members::{Members, Selected};
mod problems;
mod resolve;
mod session;
pub use session::Session;
mod standard;

#[derive(Default, Serialize)]
pub struct Analysis {
    pub files: Vec<File>,
    pub symbols: Vec<Symbol>,
    #[serde(skip)]
    globals: HashMap<String, usize>,
    #[serde(skip)]
    standard: standard::Index,
    #[serde(skip)]
    disk_candidates: HashSet<PathBuf>,
    #[serde(skip)]
    manuscript: bool,
}

#[derive(Clone, Serialize)]
pub struct File {
    pub path: PathBuf,
    #[serde(skip)]
    pub text: Arc<str>,
    pub tokens: Vec<Token>,
    /// Executable headings in source order, before projection to calls.
    #[doc(hidden)]
    #[serde(skip)]
    pub headings: Vec<Heading>,
    pub problems: Vec<Problem>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub warnings: Vec<super::Warning>,
    /// Selected type at the identifier following a dot, keyed by UTF-8 offset.
    #[serde(skip_serializing_if = "HashMap::is_empty")]
    pub selections: HashMap<usize, String>,
    // Token of the command head plus the byte range of its key.
    #[serde(skip)]
    citations: Vec<(usize, Range<usize>)>,
}

#[doc(hidden)]
#[derive(Clone)]
pub struct Heading {
    pub start: usize,
    pub marker: Range<usize>,
    pub key: Option<Range<usize>>,
    pub title: Option<Range<usize>>,
    pub document: Range<usize>,
}

#[derive(Clone, Serialize)]
pub struct Token {
    pub range: Range<usize>,
    pub kind: &'static str,
    pub declaration: bool,
    pub symbol: Option<usize>,
    /// A reference prefix occupies one ASCII byte and one UTF-16 unit.
    #[serde(skip_serializing_if = "std::ops::Not::not")]
    pub sigil: bool,
}

impl Token {
    /// Split only for display. Navigation, scope lookup and diagnostics
    /// continue to address the entire identifier, including its prefix.
    pub fn paint(&self) -> impl Iterator<Item = Self> + use<> {
        let mut name = self.clone();
        let prefix = self.sigil.then(|| {
            name.sigil = false;
            name.range.start += 1;
            Self {
                range: self.range.start..name.range.start,
                kind: "sigil",
                declaration: false,
                symbol: None,
                sigil: false,
            }
        });
        prefix.into_iter().chain(std::iter::once(name))
    }
}

#[derive(Clone, Serialize)]
pub struct Symbol {
    pub file: usize,
    pub name: String,
    pub kind: &'static str,
    pub range: Range<usize>,
    pub scope: Range<usize>,
    pub ty: Option<String>,
    #[serde(skip)]
    local: bool,
}

#[derive(Clone, Serialize)]
pub struct Problem {
    pub range: Range<usize>,
    pub message: String,
}

impl Prelude {
    /// End of a trailing block introducer, excluding comments, recovery
    /// markers and whitespace. An operator like `==` is a different token.
    pub(crate) fn editor_block_opener(&self, text: Arc<str>) -> Option<usize> {
        let header = Arc::new(scan_header(text.clone()));
        let parsed = parse_file(text, header, self.syntax.clone());
        let root = Node::new_root(parsed.green().clone());
        let last = root
            .descendants_with_tokens()
            .filter_map(|e| e.into_token())
            .filter(|t| !t.text().is_empty() && !syntax::trivia(t))
            .last()?;
        matches!(last.kind(), K::Equals | K::Colon).then(|| last.text_range().end().into())
    }

    /// Does the opening brace of this fragment still lack its own closing
    /// token? Nested braces and braces in lexical regions belong to other nodes.
    pub fn editor_open_brace(&self, text: Arc<str>) -> bool {
        let header = Arc::new(scan_header(text.clone()));
        let parsed = parse_file(text, header, self.syntax.clone());
        let root = Node::new_root(parsed.green().clone());
        root.first_token()
            .filter(|token| token.kind() == K::LBrace)
            .and_then(|token| token.parent())
            .is_some_and(|block| {
                block.kind() == K::BracedStatementBlockExpression
                    && !block.children_with_tokens().any(|t| t.kind() == K::RBrace)
            })
    }

    /// Color the active buffer while typesetting is idle. No module
    /// discovery, type inference or execution is needed for local names.
    pub fn editor_tokens(&self, text: Arc<str>) -> Vec<Token> {
        let mut index = Analysis::default();
        let _ = index.parse(self, Path::new(""), text, None, None);
        index.files.remove(0).tokens
    }

    /// Highlight a fragment without opening files or resolving imports.
    /// Use this for incomplete input in the line editor.
    pub fn editor_fragment(&self, source: &str) -> impl Iterator<Item = Token> {
        colors::example(self, source, 0)
    }

    /// Build a name index on request in the typesetter. The supplied
    /// project already contains every unsaved chapter. Do not run the
    /// type checker, the VM or the layout engine to follow a reference.
    pub fn editor_names(&self, path: &Path, sources: &HashMap<PathBuf, Arc<str>>) -> Analysis {
        let mut reader = session::Reader::default();
        if let Some(text) = sources.get(path)
            && let Ok((surface, Some(link))) =
                self.editor_link(&mut reader, path, text.clone(), Some(sources), None)
        {
            let statements: Vec<_> = Link::stream(Some(&link), &surface.root).collect();
            reader.index.resolve(&link, &statements, None);
            reader.index.globals.clear();
        }
        reader.index
    }

    fn editor_link(
        &self,
        reader: &mut session::Reader,
        path: &Path,
        text: Arc<str>,
        sources: Option<&HashMap<PathBuf, Arc<str>>>,
        previous: Option<&session::Revision>,
    ) -> Result<(syntax::surface::Surface, Option<Link>), Diagnostic> {
        let mut surface = reader.index.parse(self, path, text, sources, None)?;
        if let Some(old) = previous {
            old.share_bindings(&mut surface);
        }
        syntax::binders::exports(&surface.root)?;
        let link = self.link_script(&surface, Some(path), false, sources, Some(reader))?;
        Ok((surface, link))
    }

    /// No VM or host effects. A supplied source set is closed, as in the
    /// browser preview. Recoverable syntax keeps its own token index.
    pub fn analyze(
        &self,
        path: &Path,
        text: Arc<str>,
        sources: Option<&HashMap<PathBuf, Arc<str>>>,
    ) -> Analysis {
        self.analyze_with(path, text, sources, None, false)
    }

    fn analyze_with(
        &self,
        path: &Path,
        text: Arc<str>,
        sources: Option<&HashMap<PathBuf, Arc<str>>>,
        mut session: Option<&mut Session>,
        saved: bool,
    ) -> Analysis {
        #[cfg(not(target_family = "wasm"))]
        if let Some(session) = &mut session {
            session.pending = None;
        }
        let mut reader = session::Reader::new(session.as_deref());
        let result = (|| {
            let previous = session.as_deref().and_then(|s| s.headers.as_ref());
            let (surface, link) =
                self.editor_link(&mut reader, path, text.clone(), sources, previous)?;
            let mut headers = session
                .as_deref()
                .and_then(|_| session::Revision::begin(previous, path, &surface, link.as_ref()?));
            let members = Members::inspect(&surface.root);
            // Capture register decisions during this same analysis only
            // for a saved revision. Completion and edits stay memory-only.
            #[cfg(not(target_family = "wasm"))]
            let share = session.is_some()
                && sources.is_none()
                && link
                    .as_ref()
                    .is_some_and(|l| l.disk_entry.is_some() && !l.uses_typeset())
                && super::demand::whole(&surface);
            #[cfg(not(target_family = "wasm"))]
            let edited = (share && !saved && headers.is_some() && super::cache::enabled())
                .then(|| surface.clone());
            #[cfg(not(target_family = "wasm"))]
            let request = if share && saved {
                super::cache::Request::new(path, &text).filter(super::cache::Request::needs_image)
            } else {
                None
            };
            #[cfg(not(target_family = "wasm"))]
            let mut image = None;
            #[cfg(not(target_family = "wasm"))]
            let target = request
                .as_ref()
                .map(|_| super::cps::Target::Prefer(&mut image));
            #[cfg(target_family = "wasm")]
            let target = {
                let _ = saved;
                None
            };
            let entry = super::Entry::new(Some(path), Some(&text));
            let compiled = self.compile_body(
                surface,
                &link,
                &entry,
                false,
                Some(Inspection::Editor(
                    Some(&mut reader.index),
                    &members,
                    target,
                )),
                None,
                headers.as_mut().map(|h| super::Reuse::Editor(&mut h.pass)),
            );
            members.publish(&mut reader.index);
            compiled.map_err(|e| entry.publish(e))?;
            let warnings = entry.warnings.take();
            #[cfg(not(target_family = "wasm"))]
            if warnings.is_empty()
                && let (Some(request), Some(link), Some(image)) = (request, link.as_ref(), image)
            {
                let _ = request.publish(link, &image);
            }
            reader.index.files[0].warnings = warnings;
            if let Some(session) = &mut session {
                reader.commit(session, link.is_some());
                session.headers = headers;
                #[cfg(not(target_family = "wasm"))]
                if let (Some(surface), Some(link)) = (edited, link) {
                    session.remember(path, text.clone(), surface, link);
                }
            }
            Ok(())
        })();
        if let Err(error) = result {
            reader.index.report(error);
        }
        reader.index.globals.clear();
        reader.index
    }
}

impl syntax::modules::ChildParser for Analysis {
    fn disk_candidate(&mut self, path: &Path) {
        self.disk_candidates.insert(path.to_owned());
    }

    fn child(
        &mut self,
        lib: &Prelude,
        id: usize,
        file: &syntax::SourceFile,
        sources: Option<&syntax::modules::Sources>,
        input: syntax::modules::infix::ChildInput<'_, '_>,
    ) -> Result<syntax::surface::Surface, Diagnostic> {
        debug_assert_eq!(self.files.len(), id + 1);
        let surface = self.parse(lib, file, file.0.1.clone(), sources, Some((input, file)))?;
        syntax::binders::exports(&surface.root)?;
        Ok(surface)
    }
}

impl Analysis {
    // Used by the stdio editor only. In-memory source sets never consult disk.
    #[doc(hidden)]
    pub fn depends_on_disk_path(&self, path: &Path) -> bool {
        self.disk_candidates.contains(path)
    }

    #[doc(hidden)]
    pub fn is_manuscript(&self) -> bool {
        self.manuscript
    }

    fn parse(
        &mut self,
        lib: &Prelude,
        path: &Path,
        text: Arc<str>,
        sources: Option<&syntax::modules::Sources>,
        prepared: Option<(
            syntax::modules::infix::ChildInput<'_, '_>,
            &syntax::SourceFile,
        )>,
    ) -> Result<syntax::surface::Surface, Diagnostic> {
        // Even a failed import has a file, tokens, and a place for a diagnostic.
        let observe = |p: &Path| {
            self.disk_candidates.insert(p.to_owned());
        };
        let discovered = match prepared {
            Some((input, file)) => input.parse(lib, file, sources, observe),
            None => lib.script_syntax(text.clone(), Some(path), sources, observe),
        };
        let (parsed, infixes) = match discovered {
            Ok((file, ops)) => (file, Ok(ops)),
            Err(error) => {
                let header = Arc::new(scan_header(text.clone()));
                (
                    parse_file(text.clone(), header, lib.syntax.clone()),
                    Err(error),
                )
            }
        };
        let root = Node::new_root(parsed.green().clone());
        let mut problems = Vec::new();
        let surface = infixes.and_then(|infixes| {
            let issues = syntax::syntax_issues(&parsed)?;
            if let Some(first) = issues.first() {
                let error = syntax::syntax_issue_error(first, &text);
                problems = issues
                    .iter()
                    .map(|issue| problems::describe(issue, &text))
                    .collect();
                return Err(error);
            }
            syntax::modules::infix::project(&parsed, infixes)
        });
        let id = self.files.len();
        if id == 0 {
            self.manuscript = root.last_child().is_some_and(|n| n.kind() == K::Manuscript);
        }
        let start = self.symbols.len();
        bindings::collect(&mut self.symbols, id, &root, surface.as_ref().ok());
        let mut citations = Vec::new();
        let (tokens, headings) = colors::tokens(
            Some(lib),
            &root,
            start,
            &self.symbols[start..],
            &text,
            &mut citations,
        );
        self.files.push(File {
            path: path.into(),
            text,
            tokens,
            headings,
            problems,
            warnings: Vec::new(),
            citations,
            selections: HashMap::new(),
        });
        // Resolving a borrowed power can fail before the linker visits its
        // defining file. Index that revision so its error has the right owner.
        if let Err(issue) = &surface
            && let Some(child) = &issue.source
            && !self.files.iter().any(|f| f.path == **child)
        {
            let _ = self.parse(lib, child, child.0.1.clone(), sources, None);
        }
        surface
    }
}

impl File {
    /// Literal citation sites, excluding locally resolved replacements of bib.
    /// The runtime catalogue and handlers are not available to this query.
    #[doc(hidden)]
    pub fn citations(&self) -> impl Iterator<Item = &Range<usize>> {
        self.citations
            .iter()
            .filter_map(|(head, range)| self.tokens[*head].symbol.is_none().then_some(range))
    }

    /// The end is an insertion point, including for an empty quoted key.
    #[doc(hidden)]
    pub fn citation_at(&self, offset: usize) -> Option<&Range<usize>> {
        let i = self.citations.partition_point(|(_, r)| r.start <= offset);
        let (head, range) = self.citations.get(i.checked_sub(1)?)?;
        (offset <= range.end && self.tokens[*head].symbol.is_none()).then_some(range)
    }

    pub fn token_at(&self, offset: usize) -> Option<&Token> {
        let i = self.tokens.partition_point(|t| t.range.start <= offset);
        let last = self.tokens.get(i.checked_sub(1)?)?;
        if last.range.start == offset && last.symbol.is_none() && i > 1 {
            let before = &self.tokens[i - 2];
            if before.range.end == offset && before.symbol.is_some() {
                return Some(before);
            }
        }
        (last.range.end >= offset).then_some(last)
    }
}

fn span(range: rowan::TextRange) -> Range<usize> {
    usize::from(range.start())..usize::from(range.end())
}
