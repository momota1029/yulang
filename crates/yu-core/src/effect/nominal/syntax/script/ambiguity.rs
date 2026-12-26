//! Entry file diagnostics for §3b.2 and §6.5.
//! A join of types with a conversion between them stays a union
//! until an expected type arrives. Warn once at the name where such a
//! value starts, if no use in the file ever expects one of its types.
//! A value whose uses are not all visible here gives no warning.
use super::*;
use std::collections::HashSet;

#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize)]
pub struct Warning {
    /// Bytes of the name or pattern in the entry file.
    pub range: std::ops::Range<usize>,
    pub message: String,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(super) enum Name {
    /// The key of a declaration, shared by every graph that reads it.
    Global(String),
    /// The pattern of a binding inside a body.
    Local(Node),
}

/// A name whose value has several types related by a conversion.
#[derive(Clone)]
pub(super) struct Union {
    pub name: Name,
    pub head: Node,
    pub types: Vec<String>,
    /// The names that this value comes from.
    pub sources: Vec<Name>,
}

/// What one solved graph says about its names.
#[derive(Clone, Default)]
pub(super) struct Uses {
    pub unions: Vec<Union>,
    /// Names that reach an expected type, or leave what the graph shows.
    pub settled: Vec<Name>,
    pub reads: Vec<Node>,
}

impl Driver<'_> {
    pub(super) fn entry_warnings(&self, root: &Node, cases: bool) -> Check<Vec<Warning>> {
        let mut found = self.ambiguities(root);
        if cases {
            super::super::surface::visit_selected(
                root,
                |kind, _| kind == K::CaseBlock,
                |block, _| {
                    self.shadowed_arms(&block, &mut found);
                    Ok(())
                },
            )?;
        }
        found.sort_by_key(|warning| warning.range.start);
        Ok(found)
    }

    // §3b.2. Inspect the source once, independently of how many
    // specializations reached a given arm. A guard can still fail.
    fn shadowed_arms(&self, block: &Node, found: &mut Vec<Warning>) {
        use super::super::branch::decision::pattern::{Atom, ungroup};
        let mut binder = None;
        for arm in block.children().filter(|n| n.kind() == K::CaseArm) {
            let Ok((pat, guard, _)) = control::case_arm(&arm) else {
                continue;
            };
            if let Some(name) = &binder {
                let range = pat.text_range();
                found.push(Warning {
                    range: range.start().into()..range.end().into(),
                    message: format!(
                        "unreachable case arm: the earlier pattern `{name}` binds every value"
                    ),
                });
            } else if guard.is_none()
                && let Ok(head) = one(&ungroup(&pat), K::IdentifierPattern)
                && let Ok(Atom::Bind(name)) = Atom::read(self.types_at(&head), &head)
                && !name.is_empty()
            {
                binder = Some(name);
            }
        }
    }

    fn ambiguities(&self, root: &Node) -> Vec<Warning> {
        let mut unions: HashMap<&Name, &Union> = HashMap::new();
        for union in self.uses.iter().flat_map(|uses| &uses.unions) {
            unions.insert(&union.name, union);
        }
        if unions.is_empty() {
            return Vec::new();
        }
        let mut work: Vec<_> = self.uses.iter().flat_map(|uses| &uses.settled).collect();
        work.extend(self.unchecked(root, &unions));
        let mut settled = HashSet::new();
        while let Some(name) = work.pop() {
            if settled.insert(name)
                && let Some(union) = unions.get(name)
            {
                work.extend(&union.sources);
            }
        }
        let open = |name: &Name| unions.contains_key(name) && !settled.contains(name);
        unions
            .values()
            .filter(|union| {
                open(&union.name)
                    && !union.sources.iter().any(open)
                    && union.head.ancestors().last().as_ref() == Some(root)
            })
            .filter_map(|union| {
                let token = binder(&union.head)?;
                let range = token.text_range();
                Some(Warning {
                    range: range.start().into()..range.end().into(),
                    message: format!(
                        "`{}` can be {}, and no use expects one of them",
                        token.text(),
                        union.types.join(" or "),
                    ),
                })
            })
            .collect()
    }

    // A body that inference left to the emitter can still convert a name.
    fn unchecked<'a>(
        &'a self,
        root: &Node,
        unions: &HashMap<&'a Name, &'a Union>,
    ) -> Vec<&'a Name> {
        let mut spelled: HashMap<String, Vec<&Name>> = HashMap::new();
        for (&name, union) in unions {
            if let Some(token) = binder(&union.head) {
                spelled.entry(token.text().into()).or_default().push(name);
            }
        }
        let reads: HashSet<_> = self.uses.iter().flat_map(|uses| &uses.reads).collect();
        // A file below the entry can read the names of the entry.
        let files = self.link.into_iter().flat_map(|link| link.program_files());
        std::iter::once(root)
            .chain(files)
            .flat_map(|file| file.descendants())
            .filter(|n| n.kind() == K::IdentifierExpression && !reads.contains(n))
            .filter_map(|n| spelled.get(&identifier(&n).ok()?))
            .flatten()
            .copied()
            .collect()
    }
}

pub(super) fn binder(head: &Node) -> Option<yu_syntax::SyntaxToken> {
    tokens(head).find(|t| t.kind() == K::Identifier)
}
