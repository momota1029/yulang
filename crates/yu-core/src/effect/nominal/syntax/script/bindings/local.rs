//! §2.1 and §4.7. The same lexical declarations and dependency order
//! drive checking and closure construction. Each use creates new captures.
use super::*;
use crate::recursive::graph::partition;

pub(in super::super) struct Group {
    pub functions: Vec<(String, Data)>,
    pub components: Vec<crate::recursive::graph::Group>,
    pub(super) after: Option<Node>,
}

impl Group {
    pub fn read(d: &Driver<'_>, position: Option<usize>, first: &Node) -> Check<Rc<Self>> {
        let mut names = HashMap::new();
        let mut functions = Vec::new();
        let mut after = first.parent();
        while let Some(stmt) = after.as_ref() {
            if stmt.kind() == K::BlockStatementSeparator {
                after = stmt.next_sibling();
                continue;
            }
            let item = single(stmt)?;
            if item.kind() != K::BindingStatement || !super::super::super::modules::function(&item)
            {
                break;
            }
            let (key, Rhs::Function(value)) =
                d.declaration(position, BindingSyntax::read(&item)?, None)?
            else {
                return Err(unsupported(&item));
            };
            // Rebinding starts a new scope for this name.
            if names.contains_key(&key) {
                break;
            }
            names.insert(key.clone(), functions.len());
            functions.push((key, value));
            after = stmt.next_sibling();
        }
        Self::assemble(names, functions, after)
    }

    // A look-ahead at a file initializer owns no live definition slots.
    // Reuse lexical lifting to check the references to earlier bindings.
    pub(in super::super) fn preview(d: &Driver<'_>, pos: usize, item: &Node) -> Check<Rc<Self>> {
        let (name, Rhs::Function(value)) =
            d.declaration(Some(pos), BindingSyntax::read(item)?, None)?
        else {
            return Err(unsupported(item));
        };
        Self::assemble(
            HashMap::from([(name.clone(), 0)]),
            vec![(name, value)],
            None,
        )
    }

    fn assemble(
        names: HashMap<String, usize>,
        functions: Vec<(String, Data)>,
        after: Option<Node>,
    ) -> Check<Rc<Self>> {
        let edges: Vec<Vec<_>> = functions
            .iter()
            .map(|(_, value)| {
                value
                    .row_definition()
                    .into_iter()
                    .flat_map(|f| f.lexical_names())
                    .filter_map(|name| names.get(name).copied())
                    .collect()
            })
            .collect();
        let components = partition(&edges, std::iter::empty()).members;
        for members in &components {
            if members.len() > 1 || edges[members[0]].contains(&members[0]) {
                for &i in members {
                    if let Some(f) = functions[i].1.row_definition() {
                        f.recursive.set(true);
                    }
                }
            }
        }
        Ok(Rc::new(Self {
            functions,
            components,
            after,
        }))
    }

    pub(in super::super) fn install(&self, local: &mut Env) {
        for indices in &self.components {
            let recursive = indices.len() > 1
                || self.functions[indices[0]]
                    .1
                    .row_definition()
                    .is_some_and(|f| f.recursive.get());
            if recursive {
                let members = indices.iter().map(|&i| self.functions[i].clone()).collect();
                apply::Partial::install_recursive(local, members);
            } else {
                let (key, value) = &self.functions[indices[0]];
                if key != "_" {
                    let value = apply::Partial::capture(value, local, key);
                    local.insert(key.clone(), value);
                }
            }
        }
    }
}

pub(in super::super) fn local_name(token: &yu_syntax::SyntaxToken) -> bool {
    !token
        .parent()
        .and_then(|n| n.next_sibling())
        .is_some_and(|p| p.kind() == K::PathTail)
}

impl Definition {
    pub(in super::super) fn lexical_names(&self) -> impl Iterator<Item = &str> {
        self.references
            .iter()
            .filter(|t| !self.has_qualified_reads || local_name(t))
            .map(|token| token.text())
    }
}
