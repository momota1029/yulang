//! Read-only inspection of one revision. All locations refer to the
//! original UTF-8 text, including when the compiler lowers a manuscript.
use super::super::{self as syntax, modules::Link};
use super::{Diagnostic, Driver, Inspection, K, Node, Prelude, tokens};
use serde::Serialize;
use std::{
    collections::HashMap,
    ops::Range,
    path::{Path, PathBuf},
    sync::Arc,
};
use yu_syntax::{SyntaxToken, parse_file, scan_header};

mod bindings;
mod colors;
mod completion;
mod resolve;

#[derive(Default, Serialize)]
pub struct Analysis {
    pub files: Vec<File>,
    pub symbols: Vec<Symbol>,
    #[serde(skip)]
    globals: HashMap<String, usize>,
}

#[derive(Serialize)]
pub struct File {
    pub path: PathBuf,
    #[serde(skip)]
    pub text: Arc<str>,
    pub tokens: Vec<Token>,
    pub problems: Vec<Problem>,
}

#[derive(Serialize)]
pub struct Token {
    pub range: Range<usize>,
    pub kind: &'static str,
    pub declaration: bool,
    pub symbol: Option<usize>,
}

#[derive(Serialize)]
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

#[derive(Serialize)]
pub struct Problem {
    pub range: Range<usize>,
    pub message: String,
}

impl Prelude {
    /// Color the active buffer while typesetting is idle. No module
    /// discovery, type inference or execution is needed for local names.
    pub fn editor_tokens(&self, text: Arc<str>) -> Vec<Token> {
        let mut index = Analysis::default();
        let _ = index.parse(self, Path::new(""), text);
        index.files.remove(0).tokens
    }

    /// Build a name index on request in the typesetter. The supplied
    /// project already contains every unsaved chapter. Do not run the
    /// type checker, the VM or the layout engine to follow a reference.
    pub fn editor_names(&self, path: &Path, sources: &HashMap<PathBuf, Arc<str>>) -> Analysis {
        let mut index = Analysis::default();
        if let Some(text) = sources.get(path)
            && let Ok((surface, Some(link))) =
                self.editor_link(&mut index, path, text.clone(), Some(sources))
        {
            let statements: Vec<_> = Link::stream(Some(&link), &surface.root).collect();
            index.resolve(&link, &statements);
            index.globals.clear();
        }
        index
    }

    fn editor_link(
        &self,
        index: &mut Analysis,
        path: &Path,
        text: Arc<str>,
        sources: Option<&HashMap<PathBuf, Arc<str>>>,
    ) -> Result<(syntax::surface::Surface, Option<Link>), Diagnostic> {
        let surface = index.parse(self, path, text)?;
        syntax::binders::exports(&surface.root)?;
        let link = self.link_script(&surface, Some(path), false, sources, Some(index))?;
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
        let mut index = Analysis::default();
        let result = (|| {
            let (surface, link) = self.editor_link(&mut index, path, text, sources)?;
            self.compile_linked(
                surface,
                &link,
                false,
                Some(Inspection::Editor(&mut index)),
                None,
                None,
            )
        })();
        if let Err(error) = result {
            let file = error
                .source
                .as_ref()
                .and_then(|child| index.files.iter().position(|f| f.path == **child))
                .unwrap_or(0);
            let mut message = format!("{:?}", error.cause);
            if let Some(origins) = error.origins {
                message.push_str(&format!(
                    " (expected {}, got {})",
                    origins.expected.ty, origins.actual.ty
                ));
            }
            index.files[file].problems.push(Problem {
                range: error.range,
                message,
            });
        }
        index.globals.clear();
        index
    }
}

impl syntax::modules::ChildParser for Analysis {
    fn child(
        &mut self,
        lib: &Prelude,
        id: usize,
        file: &syntax::SourceFile,
    ) -> Result<syntax::surface::Surface, Diagnostic> {
        debug_assert_eq!(self.files.len(), id + 1);
        let surface = self.parse(lib, file, file.0.1.clone())?;
        syntax::binders::exports(&surface.root)?;
        Ok(surface)
    }
}

impl Analysis {
    fn parse(
        &mut self,
        lib: &Prelude,
        path: &Path,
        text: Arc<str>,
    ) -> Result<syntax::surface::Surface, Diagnostic> {
        let header = Arc::new(scan_header(text.clone()));
        let parsed = parse_file(text.clone(), header, lib.syntax.clone());
        let root = Node::new_root(parsed.green().clone());
        let surface = syntax::validate(&parsed).map(|_| syntax::surface::project(&parsed));
        let id = self.files.len();
        let start = self.symbols.len();
        bindings::collect(&mut self.symbols, id, &root, surface.as_ref().ok());
        let tokens = colors::tokens(&root, start, &self.symbols[start..]);
        self.files.push(File {
            path: path.into(),
            text,
            tokens,
            problems: Vec::new(),
        });
        surface
    }
}

impl File {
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
