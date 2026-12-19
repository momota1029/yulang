//! Name completion is an explicit query, independent of the checked
//! revision. In particular a trailing `::` may have no valid syntax tree.
use super::*;

impl Prelude {
    /// Complete a qualified value or a document command in the entry file.
    /// `start` is the UTF-8 offset at the beginning of the name.
    /// Supply the same source policy as for analysis. Only link the
    /// temporary revision, never infer or run it.
    pub fn editor_members(
        &self,
        path: &Path,
        text: &str,
        sources: Option<&HashMap<PathBuf, Arc<str>>>,
        start: usize,
    ) -> Vec<String> {
        let Some(before) = text.get(..start).filter(|s| s.ends_with("::")) else {
            return self.editor_commands(path, path, text, sources, start);
        };
        let Some(parsed) = scratch(self, before, &text[start..]) else {
            return Vec::new();
        };
        let raw = Node::new_root(parsed.green().clone());
        if let Some(names) = standard::members(self, &raw, start) {
            return names;
        }
        let Ok(surface) = syntax::surface::project(&parsed) else {
            return Vec::new();
        };
        if syntax::binders::exports(&surface.root).is_err() {
            return Vec::new();
        }
        let Ok(Some(link)) = self.link_script(&surface, Some(path), false, sources, None) else {
            return Vec::new();
        };
        for (i, item) in Link::stream(Some(&link), &surface.root).enumerate() {
            if !span(item.text_range()).contains(&start)
                || !matches!(link.source_of(&item), Some(None))
            {
                continue;
            }
            let Some(leaf) = item
                .token_at_offset(rowan::TextSize::try_from(start).unwrap())
                .right_biased()
                .filter(|t| {
                    t.kind() == K::Identifier && usize::from(t.text_range().start()) == start
                })
                .and_then(|t| t.parent())
                .filter(|n| n.kind() == K::PathTail)
            else {
                continue;
            };
            let mut rest = Vec::new();
            let mut previous = leaf.prev_sibling();
            while let Some(node) = previous {
                match node.kind() {
                    K::IdentifierExpression => {
                        rest.reverse();
                        return link.at(i).members(&node, &rest);
                    }
                    K::PathTail => {
                        previous = node.prev_sibling();
                        rest.push(node);
                    }
                    _ => break,
                }
            }
        }
        Vec::new()
    }

    /// An unqualified Yumark command uses the enclosing document's
    /// imports. The active chapter and the entry can be different in a
    /// closed set. The speculative spelling never supplies source ranges.
    pub fn editor_commands(
        &self,
        entry: &Path,
        path: &Path,
        text: &str,
        sources: Option<&HashMap<PathBuf, Arc<str>>>,
        start: usize,
    ) -> Vec<String> {
        if !text
            .get(..start)
            .is_some_and(|s| s.ends_with('\\') || s.ends_with("]:"))
        {
            return Vec::new();
        }
        self.visible(entry, path, text, sources, start, true)
    }

    /// Ordinary identifiers may also use the implicit standard prelude.
    #[doc(hidden)]
    pub fn editor_values(
        &self,
        entry: &Path,
        path: &Path,
        text: &str,
        sources: Option<&HashMap<PathBuf, Arc<str>>>,
        start: usize,
    ) -> Vec<String> {
        self.visible(entry, path, text, sources, start, false)
    }

    fn visible(
        &self,
        entry: &Path,
        path: &Path,
        text: &str,
        sources: Option<&HashMap<PathBuf, Arc<str>>>,
        start: usize,
        command: bool,
    ) -> Vec<String> {
        let Some(before) = text.get(..start) else {
            return Vec::new();
        };
        let Some(parsed) = scratch(self, before, &text[start..]) else {
            return Vec::new();
        };
        let raw = Node::new_root(parsed.green().clone());
        let Some(name) = raw
            .token_at_offset(rowan::TextSize::try_from(start).unwrap())
            .right_biased()
            .filter(|t| t.kind() == K::Identifier && usize::from(t.text_range().start()) == start)
        else {
            return Vec::new();
        };
        if !name.parent().is_some_and(|n| {
            if command {
                matches!(n.kind(), K::YmInlineRef | K::YmInlineApplyHead)
            } else {
                n.kind() == K::IdentifierExpression
            }
        }) || name
            .parent_ancestors()
            .any(|n| n.kind() == K::DocCommentDeclaration)
        {
            return Vec::new();
        }

        let Ok(active) = syntax::surface::project(&parsed) else {
            return Vec::new();
        };
        if syntax::binders::exports(&active.root).is_err() {
            return Vec::new();
        }
        let linked = if entry == path {
            self.link_script(&active, Some(entry), false, sources, None)
        } else {
            let Some(main) = sources.and_then(|set| set.get(entry)) else {
                return Vec::new();
            };
            let Ok(root) = self.surface(main.clone()) else {
                return Vec::new();
            };
            let mut chapter = Chapter {
                path: path.into(),
                surface: active.clone(),
            };
            self.link_script(&root, Some(entry), false, sources, Some(&mut chapter))
        };
        let Ok(link) = linked else { return Vec::new() };
        let mut names = std::collections::BTreeSet::new();
        let mut imports = syntax::modules::Imports::default();
        let implicit = if command {
            None
        } else {
            syntax::modules::implicit_values(self).ok()
        };
        if let Some(l) = &link {
            let Some((i, item)) =
                Link::stream(Some(l), &active.root)
                    .enumerate()
                    .find(|(_, item)| {
                        span(item.text_range()).contains(&start)
                            && item.ancestors().last().as_ref() == Some(&active.root)
                    })
            else {
                return Vec::new();
            };
            names.extend(l.at(i).visible_values(&item));
            if let Some(implicit) = implicit {
                names.extend(
                    implicit
                        .keys()
                        .filter(|n| matches!(l.at(i).lookup(n, &item), Ok(None)))
                        .map(String::as_str),
                );
            }
        } else if entry != path {
            return Vec::new();
        } else if !command {
            for item in active
                .root
                .children()
                .filter(|n| n.kind() == K::UseDeclaration)
            {
                if imports.library(self, &item).is_err() {
                    return Vec::new();
                }
            }
            names.extend(
                imports
                    .spellings()
                    .chain(
                        implicit
                            .into_iter()
                            .flat_map(|m| m.keys().map(String::as_str)),
                    )
                    .filter(|name| imports.lookup(name, &active.root).is_ok()),
            );
        }
        let mut symbols = Vec::new();
        bindings::collect(&mut symbols, 0, &raw, Some(&active));
        for s in &symbols {
            if (link.is_none() || s.local) && s.scope.contains(&start) {
                names.insert(s.name.as_str());
            }
        }
        names
            .into_iter()
            .filter(|n| yu_syntax::is_yumark_identifier(n))
            .map(str::to_owned)
            .collect()
    }
}

// File discovery still uses the original closed set. Only the active
// chapter substitutes the already parsed, speculative surface.
struct Chapter {
    path: PathBuf,
    surface: syntax::surface::Surface,
}

impl syntax::modules::ChildParser for Chapter {
    fn child(
        &mut self,
        lib: &Prelude,
        _: usize,
        file: &syntax::SourceFile,
    ) -> Result<syntax::surface::Surface, Diagnostic> {
        if **file == self.path {
            Ok(self.surface.clone())
        } else {
            lib.surface(file.0.1.clone())
        }
    }
}

// A normal identifier makes empty tails and partial keywords parseable.
// Neither the temporary spelling nor the locations escape the query.
fn scratch(lib: &Prelude, before: &str, after: &str) -> Option<yu_syntax::ParsedFile> {
    let text: Arc<str> = format!("{before}candidate{after}").into();
    let header = Arc::new(scan_header(text.clone()));
    let parsed = parse_file(text.clone(), header, lib.syntax.clone());
    let errors = syntax::syntax_issues(&parsed).ok()?;
    if errors.is_empty() {
        return Some(parsed);
    }
    let closed: Arc<str> = close_after(&text, before.len(), &errors)?.into();
    let header = Arc::new(scan_header(closed.clone()));
    syntax::checked_file(closed, header, lib.syntax.clone()).ok()
}

// Only insert an unambiguous closer at an existing recovery point beyond
// the queried name. No deletion, guessed expression, or edit before the
// cursor. The normal parser must accept the resulting copy in full.
fn close_after(text: &str, start: usize, errors: &[yu_syntax::SyntaxDiagnostic]) -> Option<String> {
    use yu_syntax::{ExpectedSyntax as E, SyntaxDiagnosticCause};
    if errors.is_empty() {
        return None;
    }
    let mut out = String::with_capacity(text.len() + errors.len());
    let mut previous = 0;
    for issue in errors {
        let point = issue.primary();
        let SyntaxDiagnosticCause::Structural(s) = issue.cause() else {
            return None;
        };
        if !point.is_empty() || point.start <= start {
            return None;
        }
        let close = match s.expectations()? {
            [E::ClosingParenthesis] => ')',
            [E::ClosingBracket] => ']',
            [E::ClosingBrace] => '}',
            [E::ClosingDelimiter]
                if matches!(s.parent(), K::YmYulangArgs | K::YmInlineApplyArgs) =>
            {
                ')'
            }
            _ => return None,
        };
        out.push_str(text.get(previous..point.start)?);
        out.push(close);
        previous = point.start;
    }
    out.push_str(text.get(previous..)?);
    Some(out)
}
