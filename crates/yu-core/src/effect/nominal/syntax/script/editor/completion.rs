//! Name completion is an explicit query, independent of the checked
//! revision. In particular a trailing `::` may have no valid syntax tree.
use super::*;
use std::cell::RefCell;

enum Lookup<'a> {
    Command,
    Values,
    Argument(&'a str, &'a mut HashMap<String, String>),
}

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
        let Some((parsed, infixes)) = scratch(self, path, sources, before, &text[start..]) else {
            return Vec::new();
        };
        let raw = Node::new_root(parsed.green().clone());
        if let Some(names) = standard::members(self, &raw, start) {
            return names;
        }
        let Ok(surface) = syntax::modules::infix::project(&parsed, infixes) else {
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
        self.visible(entry, path, text, sources, start, Lookup::Command)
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
        self.visible(entry, path, text, sources, start, Lookup::Values)
    }

    /// Rank only named candidates from the current scope. Failure to
    /// identify an argument type must not hide any ordinary completions.
    #[doc(hidden)]
    pub fn editor_arguments(
        &self,
        entry: &Path,
        path: &Path,
        text: &str,
        sources: Option<&HashMap<PathBuf, Arc<str>>>,
        start: usize,
        prefix: &str,
    ) -> (Vec<String>, HashMap<String, String>) {
        let mut fitting = HashMap::new();
        let names = self.visible(
            entry,
            path,
            text,
            sources,
            start,
            Lookup::Argument(prefix, &mut fitting),
        );
        (names, fitting)
    }

    fn visible(
        &self,
        entry: &Path,
        path: &Path,
        text: &str,
        sources: Option<&HashMap<PathBuf, Arc<str>>>,
        start: usize,
        lookup: Lookup<'_>,
    ) -> Vec<String> {
        let command = matches!(lookup, Lookup::Command);
        let Some(before) = text.get(..start) else {
            return Vec::new();
        };
        let Some((parsed, infixes)) = scratch(self, path, sources, before, &text[start..]) else {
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

        let Ok(active) = syntax::modules::infix::project(&parsed, infixes) else {
            return Vec::new();
        };
        if syntax::binders::exports(&active.root).is_err() {
            return Vec::new();
        }
        let Some((root, link)) = self.link_completion(entry, path, &active, sources) else {
            return Vec::new();
        };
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
        if let Lookup::Argument(prefix, out) = lookup {
            let Some(site) = active
                .root
                .token_at_offset(name.text_range().start())
                .right_biased()
                .and_then(|t| t.parent())
            else {
                return Vec::new();
            };
            // The temporary argument may extend a function's scope into
            // trailing whitespace. Derive local candidates in this copy.
            if site.kind() == K::IdentifierExpression
                && site.ancestors().any(|parent| {
                    matches!(
                        parent.kind(),
                        K::CallTail | K::MlArgument | K::ColonApplicationTail
                    )
                })
            {
                let choices = symbols
                    .iter()
                    .filter(|s| {
                        s.scope.contains(&start)
                            && matches!(s.kind, "function" | "variable" | "parameter")
                    })
                    .map(|s| s.name.as_str())
                    .filter(|name| name.starts_with(prefix) && names.contains(name))
                    .collect::<std::collections::BTreeSet<_>>();
                if !choices.is_empty() {
                    let query = Members::Argument {
                        site,
                        choices: choices.iter().map(|s| s.to_string()).collect(),
                        fitting: RefCell::default(),
                    };
                    self.check_completion(entry, root, &link, &query);
                    if let Members::Argument { fitting, .. } = query {
                        *out = fitting.into_inner();
                    }
                }
                if prefix.is_empty() {
                    names = choices;
                }
            } else if prefix.is_empty() {
                return Vec::new();
            }
        }
        names
            .into_iter()
            .filter(|n| yu_syntax::is_yumark_identifier(n))
            .map(str::to_owned)
            .collect()
    }

    fn link_completion(
        &self,
        entry: &Path,
        path: &Path,
        active: &syntax::surface::Surface,
        sources: Option<&HashMap<PathBuf, Arc<str>>>,
    ) -> Option<(syntax::surface::Surface, Option<Link>)> {
        if entry == path {
            let link = self
                .link_script(active, Some(entry), false, sources, None)
                .ok()?;
            Some((active.clone(), link))
        } else {
            let root = self
                .surface_at(sources?.get(entry)?.clone(), Some(entry), sources)
                .ok()?;
            let mut chapter = Chapter {
                path: path.into(),
                surface: active.clone(),
            };
            let link = self
                .link_script(&root, Some(entry), false, sources, Some(&mut chapter))
                .ok()?;
            Some((root, link))
        }
    }

    /// Check one incomplete selection in isolation. Only the member at
    /// this exact CST site is a hole, even if a user named a method
    /// "candidate". No speculative diagnostics or offsets escape.
    #[doc(hidden)]
    pub fn editor_methods(
        &self,
        entry: &Path,
        path: &Path,
        text: &str,
        sources: Option<&HashMap<PathBuf, Arc<str>>>,
        start: usize,
        prefix: &str,
    ) -> Vec<Member> {
        let Some(before) = text.get(..start).filter(|s| s.ends_with('.')) else {
            return Vec::new();
        };
        let Some((parsed, infixes)) = scratch(self, path, sources, before, &text[start..]) else {
            return Vec::new();
        };
        let Ok(active) = syntax::modules::infix::project(&parsed, infixes) else {
            return Vec::new();
        };
        let Some(field) = active
            .root
            .token_at_offset(rowan::TextSize::try_from(start).unwrap())
            .right_biased()
            .filter(|t| t.kind() == K::Identifier && usize::from(t.text_range().start()) == start)
            .and_then(|t| t.parent())
            .filter(|n| n.kind() == K::FieldTail)
        else {
            return Vec::new();
        };
        if syntax::binders::exports(&active.root).is_err() {
            return Vec::new();
        }
        let Some((root, link)) = self.link_completion(entry, path, &active, sources) else {
            return Vec::new();
        };
        let query = Members::Complete {
            field,
            prefix: prefix.to_owned(),
            matches: RefCell::default(),
        };
        self.check_completion(entry, root, &link, &query);
        let Members::Complete { matches, .. } = query else {
            unreachable!()
        };
        matches.into_inner()
    }

    fn check_completion(
        &self,
        entry: &Path,
        root: syntax::surface::Surface,
        link: &Option<Link>,
        query: &Members,
    ) {
        // A later statement may still be invalid. A completed projection
        // has already been recorded when the selected component solved.
        let _ = self.compile_linked(
            root,
            link,
            super::super::Entry::new(Some(entry), None),
            false,
            Some(Inspection::Completion(query)),
            None,
            None,
        );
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
        sources: Option<&syntax::modules::Sources>,
        prepared: Option<syntax::modules::infix::Prepared>,
    ) -> Result<syntax::surface::Surface, Diagnostic> {
        if **file == self.path {
            Ok(self.surface.clone())
        } else if let Some(parsed) = prepared {
            Prelude::prepared_surface(parsed)
        } else {
            lib.surface_at(file.0.1.clone(), Some(file), sources)
        }
    }
}

// A normal identifier makes empty tails and partial keywords parseable.
// Neither the temporary spelling nor the locations escape the query.
fn scratch(
    lib: &Prelude,
    path: &Path,
    sources: Option<&syntax::modules::Sources>,
    before: &str,
    after: &str,
) -> Option<(yu_syntax::ParsedFile, syntax::modules::infix::Infixes)> {
    let text: Arc<str> = format!("{before}candidate{after}").into();
    let (parsed, infixes) = lib
        .script_syntax(text.clone(), Some(path), sources, |_| {})
        .ok()?;
    let errors = syntax::syntax_issues(&parsed).ok()?;
    if errors.is_empty() {
        return Some((parsed, infixes));
    }
    let closed: Arc<str> = close_after(&text, before.len(), &errors)?.into();
    let result = lib
        .script_syntax(closed, Some(path), sources, |_| {})
        .ok()?;
    syntax::validate(&result.0).ok()?;
    Some(result)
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
