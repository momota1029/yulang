//! §4.6. Resolve transparent aliases once per compilation unit. A
//! declaration depends on the aliases used by its right-hand side.
//! No declaration creates a value slot, and name lookup walks no chain.
use super::{Cause, Diagnostic, K, Node, error, identifier, one, tokens, unsupported};
use crate::interval::Base;
use std::{
    collections::{HashMap, HashSet},
    sync::Arc,
};

#[derive(Clone, Default)]
pub(super) struct Aliases(Arc<Table>);

#[derive(Default)]
struct Table {
    names: HashMap<String, Resolved>,
    has_records: bool,
}

#[derive(Clone)]
enum Resolved {
    Scalar(&'static str),
    Record(RecordShape),
}

#[derive(Clone)]
struct RecordShape {
    group: rowan::GreenNode,
    nodes: usize,
    depth: usize,
}

enum Source {
    Name(String),
    Record {
        shape: RecordShape,
        depends_on: Vec<(String, usize)>,
        origin: Node,
    },
}

// Unit is the empty product, not a scalar register kind.
fn builtin(name: &str) -> Option<&'static str> {
    if name == "unit" {
        Some("unit")
    } else {
        Base::from_name(name).map(Base::name)
    }
}

fn empty_tuple(ty: &Node) -> bool {
    tokens(ty).next().is_none()
        && one(ty, K::ParenthesizedTypeGroup).is_ok_and(|g| super::acts::empty_call(&g).is_ok())
}

fn ungroup_source(mut ty: Node) -> Node {
    while tokens(&ty).next().is_none()
        && let Ok(group) = one(&ty, K::ParenthesizedTypeGroup)
        && !tokens(&group).any(|t| t.kind() == K::Comma)
        && let Ok(inner) = one(&group, K::TypeExpression)
    {
        ty = inner;
    }
    ty
}

pub(super) fn declaration(n: &Node) -> bool {
    n.kind() == K::TypeDeclaration && n.children().any(|t| t.kind() == K::TypeExpression)
}

fn record_rhs(ty: Node) -> Option<Node> {
    let ty = ungroup_source(ty);
    if tokens(&ty).next().is_some() {
        return None;
    }
    one(&ty, K::NamedRecordType).ok()
}

fn bare_name(ty: &Node) -> Option<String> {
    tokens(ty)
        .map(|t| t.kind())
        .eq([K::Identifier])
        .then(|| identifier(ty).ok())
        .flatten()
}

fn record_source(group: Node) -> Result<Source, Diagnostic> {
    let mut names = Vec::new();
    let mut nodes = 0;
    let mut depth = 0;
    for ty in group.descendants() {
        nodes += 1;
        if ty.kind() != K::TypeExpression {
            continue;
        }
        let nesting = ty
            .ancestors()
            .take_while(|n| *n != group)
            .filter(|n| n.kind() == K::TypeExpression)
            .count();
        depth = depth.max(nesting);
        if bare_name(&ty).as_deref() == Some("list") && one(&ty, K::TypeApplyArgument).is_ok() {
            // Visit the element below for dependencies. The ordinary
            // column descriptor still requires a scalar list element.
            continue;
        }
        if ty.first_child().is_none()
            && let Some(name) = bare_name(&ty)
        {
            if builtin(&name).is_none() && name != "range" {
                names.push((name, nesting));
            }
        } else if tokens(&ty).next().is_some()
            || !matches!(
                ty.first_child().map(|child| child.kind()),
                Some(K::NamedRecordType | K::ParenthesizedTypeGroup)
            )
            || ty.children().count() != 1
        {
            return Err(unsupported(&ty));
        }
    }
    Ok(Source::Record {
        shape: RecordShape {
            group: group.green().into_owned(),
            nodes,
            depth,
        },
        depends_on: names,
        origin: group,
    })
}

impl RecordShape {
    fn expand(&mut self, other: &Self, nesting: usize) -> bool {
        // Graph and runtime records are structural trees. Check the size
        // here, before resolving a short alias DAG to a deep or wide tree.
        self.nodes = self.nodes.saturating_add(other.nodes);
        self.depth = self.depth.max(nesting.saturating_add(other.depth));
        self.nodes <= 16_384 && self.depth <= 64
    }
}

impl Aliases {
    pub fn collect(root: &Node) -> Result<Self, Diagnostic> {
        Self::collect_in(root, false).map(|(aliases, _)| aliases)
    }

    pub fn collect_script(root: &Node) -> Result<(Self, Vec<Node>), Diagnostic> {
        Self::collect_in(root, true)
    }

    fn collect_in(root: &Node, records: bool) -> Result<(Self, Vec<Node>), Diagnostic> {
        let mut names = HashSet::new();
        let mut edges = Vec::new();
        for decl in root.children().filter(declaration) {
            let name = identifier(&decl)?;
            let ty = one(&decl, K::TypeExpression)?;
            let rhs = ungroup_source(ty.clone());
            let source = if empty_tuple(&rhs) {
                Source::Name("unit".into())
            } else if rhs.first_child().is_none()
                && let Some(name) = bare_name(&rhs)
            {
                Source::Name(name)
            } else if records && let Some(group) = record_rhs(rhs) {
                record_source(group)?
            } else {
                return Err(unsupported(&decl));
            };
            if builtin(&name).is_some() {
                return Err(unsupported(&decl));
            }
            if !names.insert(name.clone()) {
                return Err(error(&decl, Cause::Duplicate(name)));
            }
            edges.push((source, name, ty, decl));
        }
        if edges.is_empty() {
            return Ok((Self::default(), Vec::new()));
        }
        for decl in root.children().filter(|n| {
            matches!(
                n.kind(),
                K::EnumDeclaration | K::StructDeclaration | K::ActDeclaration | K::TypeDeclaration
            ) && !declaration(n)
        }) {
            let name = if decl.kind() == K::ActDeclaration {
                identifier(&decl.first_child().ok_or_else(|| unsupported(&decl))?)?
            } else {
                identifier(&decl)?
            };
            if names.contains(&name) {
                return Err(error(&decl, Cause::Duplicate(name)));
            }
            if builtin(&name).is_some() {
                return Err(unsupported(&decl));
            }
        }

        let mut users: HashMap<String, Vec<usize>> = HashMap::new();
        let mut missing = vec![0; edges.len()];
        let mut todo = Vec::new();
        for (index, (source, _, _, _)) in edges.iter().enumerate() {
            let mut add = |name: &String| {
                users.entry(name.clone()).or_default().push(index);
                missing[index] += 1;
            };
            match source {
                Source::Name(name) if builtin(name).is_none() => add(name),
                Source::Name(_) => {}
                Source::Record { depends_on, .. } => {
                    for (name, _) in depends_on {
                        add(name);
                    }
                }
            }
            if missing[index] == 0 {
                todo.push(index);
            }
        }
        // Reject cycles even when they pass through a field and even
        // when no value annotation refers to the declaration.
        let mut table = Table {
            names: HashMap::with_capacity(names.len()),
            ..Table::default()
        };
        let mut record_sources = Vec::new();
        while let Some(index) = todo.pop() {
            let (source, name, _, decl) = &edges[index];
            let value = match source {
                Source::Name(from) => builtin(from)
                    .map(Resolved::Scalar)
                    .unwrap_or_else(|| table.names[from].clone()),
                Source::Record {
                    shape,
                    depends_on,
                    origin,
                } => {
                    let mut shape = shape.clone();
                    for (source, nesting) in depends_on {
                        if let Resolved::Record(child) = &table.names[source]
                            && !shape.expand(child, *nesting)
                        {
                            return Err(unsupported(decl));
                        }
                    }
                    // Validate this attached shape after its referenced
                    // declarations, so errors never point into a detached copy.
                    record_sources.push(origin.clone());
                    Resolved::Record(shape)
                }
            };
            if matches!(value, Resolved::Record(_)) {
                if name == "range"
                    || decl
                        .children()
                        .any(|n| n.kind() == K::DeclarationTypeParameterList)
                {
                    return Err(unsupported(decl));
                }
                table.has_records = true;
            }
            table.names.insert(name.clone(), value);
            if let Some(children) = users.remove(name.as_str()) {
                for child in children {
                    missing[child] -= 1;
                    if missing[child] == 0 {
                        todo.push(child);
                    }
                }
            }
        }
        if let Some((_, _, ty, _)) = edges
            .iter()
            .find(|(_, alias, _, _)| !table.names.contains_key(alias))
        {
            return Err(unsupported(ty));
        }
        Ok((Self(Arc::new(table)), record_sources))
    }

    pub fn canonical<'a>(&self, name: &'a str) -> &'a str {
        match self.0.names.get(name) {
            Some(Resolved::Scalar(base)) => base,
            _ => name,
        }
    }

    pub fn has_records(&self) -> bool {
        self.0.has_records
    }

    pub fn record(&self, ty: &Node, result_row: bool) -> Option<Node> {
        if !self.has_records() {
            return None;
        }
        let ungrouped;
        let ty = if result_row {
            one(ty, K::BracketRow).ok()?;
            ty
        } else {
            ungrouped = ungroup_source(ty.clone());
            if ungrouped.first_child().is_some() {
                return None;
            }
            &ungrouped
        };
        let Resolved::Record(shape) = self.0.names.get(&bare_name(ty)?)? else {
            return None;
        };
        Some(Node::new_root(shape.group.clone()))
    }

    pub fn unit(&self, ty: &Node) -> bool {
        empty_tuple(ty)
            || (ty.first_child().is_none()
                && tokens(ty).map(|t| t.kind()).eq([K::Identifier])
                && identifier(ty).is_ok_and(|name| self.canonical(&name) == "unit"))
    }

    pub fn primitive(&self, name: &str) -> Option<Base> {
        Base::from_name(self.canonical(name))
    }
}
