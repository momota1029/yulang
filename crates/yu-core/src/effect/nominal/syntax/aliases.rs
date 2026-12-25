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
    templates: Vec<Arc<Template>>,
    scopes: HashMap<ScopeKey, Aliases>,
    // Own every green root used by a key for the table's lifetime.
    _roots: Vec<rowan::GreenNode>,
    parent: Option<Aliases>,
}

#[derive(PartialEq, Eq, Hash)]
struct ScopeKey {
    source: usize,
    body: usize,
    offset: rowan::TextSize,
}

impl ScopeKey {
    fn green_address(node: &Node) -> usize {
        let green = node.green();
        (&*green as *const rowan::GreenNodeData).addr()
    }

    fn new(source: usize, node: &Node) -> Self {
        Self {
            source,
            body: Self::green_address(node),
            offset: node.text_range().start(),
        }
    }
}

#[derive(Clone)]
enum Resolved {
    Scalar(&'static str),
    Record(RecordShape),
    Template(Arc<Template>),
    Hidden,
}

#[derive(Clone)]
struct RecordShape {
    source: rowan::GreenNode,
    range: rowan::TextRange,
    nodes: usize,
    depth: usize,
}

// A saturated transparent alias is resolved at the declaration site.
// Preserve that lexical scope when the alias is imported or shadowed.
pub(super) struct Template {
    pub params: Vec<String>,
    source: rowan::GreenNode,
    range: rowan::TextRange,
}

impl Template {
    pub fn id(&self) -> usize {
        std::ptr::from_ref(self).addr()
    }

    pub fn body(&self) -> Node {
        let root = Node::new_root(self.source.clone());
        let n = match root.covering_element(self.range) {
            rowan::NodeOrToken::Node(n) => n,
            rowan::NodeOrToken::Token(t) => t.parent().expect("attached alias"),
        };
        n.ancestors()
            .find(|v| v.kind() == K::TypeExpression && v.text_range() == self.range)
            .expect("declared type expression")
    }

    fn read(decl: &Node, params: Option<&Node>, ty: &Node) -> Result<Source, Diagnostic> {
        let mut names = Vec::new();
        if let Some(list) = params {
            for token in tokens(list).filter(|t| t.kind() == K::SigilIdentifier) {
                let p = token.text().to_string();
                if names.contains(&p) {
                    return Err(error(list, Cause::Duplicate(p)));
                }
                names.push(p);
            }
        }
        let mut dependencies = Vec::new();
        for node in ty.descendants() {
            match node.kind() {
                K::TypeExpression => {
                    if let Some(head) = tokens(&node).next() {
                        match head.kind() {
                            K::SigilIdentifier if !names.iter().any(|s| s == head.text()) => {
                                return Err(error(&node, Cause::Unknown(head.text().to_owned())));
                            }
                            K::Identifier if head.text() == "_" => return Err(unsupported(&node)),
                            K::Identifier => dependencies.push(head.text().to_owned()),
                            _ => (),
                        }
                    }
                }
                K::TypeArrowTail | K::NamedRecordType | K::BracketRow => {
                    return Err(unsupported(&node));
                }
                _ => (),
            }
        }
        let template = Self {
            source: decl.ancestors().last().unwrap().green().into_owned(),
            range: ty.text_range(),
            params: names,
        };
        Ok(Source::Template(Arc::new(template), dependencies))
    }
}

enum Source {
    Name(String),
    Template(Arc<Template>, Vec<String>),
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

pub(super) fn ungroup_source(mut ty: Node) -> Node {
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
        if matches!(bare_name(&ty).as_deref(), Some("list" | "array"))
            && one(&ty, K::TypeApplyArgument).is_ok()
        {
            // Visit the scalar element below in its declaring scope.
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
            source: group.ancestors().last().unwrap().green().into_owned(),
            range: group.text_range(),
            nodes,
            depth,
        },
        depends_on: names,
        origin: group,
    })
}

impl RecordShape {
    // Reattach a structural record to its defining source. A red node
    // detached at the record would lose the module frame of its fields.
    fn group(&self) -> Option<Node> {
        let root = Node::new_root(self.source.clone());
        let element = root.covering_element(self.range);
        let node = match element {
            rowan::NodeOrToken::Node(node) => node,
            rowan::NodeOrToken::Token(token) => token.parent()?,
        };
        node.ancestors()
            .find(|site| site.kind() == K::NamedRecordType && site.text_range() == self.range)
    }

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
        Self::collect_nodes(root.children(), records, None, HashSet::new())
    }

    pub fn collect_linked(
        root: &Node,
        parent: Option<&Self>,
        nominal_imports: HashSet<String>,
    ) -> Result<(Self, Vec<Node>), Diagnostic> {
        let items = root.children().filter_map(|node| {
            if node.kind() == K::Statement {
                node.first_child()
            } else {
                Some(node)
            }
        });
        Self::collect_nodes(items, true, parent, nominal_imports)
    }

    pub fn scoped(
        frames: Vec<(Node, Self)>,
        locate: impl Fn(&Node, Diagnostic) -> Diagnostic,
    ) -> Result<Self, Diagnostic> {
        let mut table = Table::default();
        for (body, aliases) in frames {
            table.has_records |= aliases.has_records();
            table.templates.extend(aliases.0.templates.iter().cloned());
            let root = body.ancestors().last().unwrap();
            let key = ScopeKey::new(ScopeKey::green_address(&root), &body);
            match table.scopes.entry(key) {
                std::collections::hash_map::Entry::Occupied(entry) => {
                    // Reused source is harmless only if lexical aliases
                    // have the same meaning in both mounts.
                    if !aliases.same_frame(entry.get()) {
                        return Err(locate(&body, unsupported(&body)));
                    }
                    continue;
                }
                std::collections::hash_map::Entry::Vacant(entry) => {
                    entry.insert(aliases);
                }
            }
            table._roots.push(root.green().into_owned());
        }
        Ok(Self(Arc::new(table)))
    }

    fn same_frame(&self, other: &Self) -> bool {
        let (mut left, mut right) = (self, other);
        loop {
            if Arc::ptr_eq(&left.0, &right.0) {
                return true;
            }
            if left.0.names.len() != right.0.names.len()
                || !left.0.names.iter().all(|(name, value)| {
                    match (value, right.0.names.get(name)) {
                        (Resolved::Scalar(a), Some(Resolved::Scalar(b))) => a == b,
                        (Resolved::Hidden, Some(Resolved::Hidden)) => true,
                        (Resolved::Template(a), Some(Resolved::Template(b))) => {
                            std::ptr::eq(&*a.source, &*b.source) && a.range == b.range
                        }
                        (Resolved::Record(a), Some(Resolved::Record(b))) => {
                            std::ptr::eq(&*a.source, &*b.source) && a.range == b.range
                        }
                        _ => false,
                    }
                })
            {
                return false;
            }
            match (&left.0.parent, &right.0.parent) {
                (Some(a), Some(b)) => (left, right) = (a, b),
                (None, None) => return true,
                _ => return false,
            }
        }
    }

    fn collect_nodes(
        items: impl Iterator<Item = Node> + Clone,
        records: bool,
        parent: Option<&Self>,
        mut shadowed: HashSet<String>,
    ) -> Result<(Self, Vec<Node>), Diagnostic> {
        let mut names = HashSet::new();
        let mut edges = Vec::new();
        for decl in items.clone().filter(declaration) {
            let name = identifier(&decl)?;
            let mut parts = decl.children().peekable();
            let params = parts.next_if(|n| n.kind() == K::DeclarationTypeParameterList);
            let ty = parts
                .next()
                .filter(|n| n.kind() == K::TypeExpression && parts.peek().is_none())
                .ok_or_else(|| unsupported(&decl))?;
            let rhs = ungroup_source(ty.clone());
            let source = if records
                && (params.is_some() || rhs.children().any(|n| n.kind() == K::TypeApplyArgument))
            {
                Template::read(&decl, params.as_ref(), &ty)?
            } else if params.is_some() {
                return Err(unsupported(&decl));
            } else if empty_tuple(&rhs) {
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
        if edges.is_empty() && parent.is_none() {
            return Ok((Self::default(), Vec::new()));
        }
        shadowed.retain(|name| {
            !names.contains(name) && parent.is_some_and(|p| p.resolved(name).is_some())
        });
        for decl in items.filter(|n| {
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
            if !edges.is_empty() && builtin(&name).is_some() {
                return Err(unsupported(&decl));
            }
            if parent.is_some_and(|p| p.resolved(&name).is_some()) {
                shadowed.insert(name);
            }
        }
        if edges.is_empty() && shadowed.is_empty() {
            return Ok((parent.cloned().unwrap_or_default(), Vec::new()));
        }
        let inherited = |name: &str| {
            if names.contains(name) || shadowed.contains(name) {
                return None;
            }
            parent.and_then(|p| p.resolved(name))
        };

        let mut users: HashMap<String, Vec<usize>> = HashMap::new();
        let mut missing = vec![0; edges.len()];
        let mut todo = Vec::new();
        for (index, (source, _, _, _)) in edges.iter().enumerate() {
            let mut add = |name: &String| {
                users.entry(name.clone()).or_default().push(index);
                missing[index] += 1;
            };
            match source {
                Source::Name(name) if builtin(name).is_none() && inherited(name).is_none() => {
                    add(name)
                }
                Source::Name(_) => {}
                Source::Template(_, dependencies) => {
                    for name in dependencies {
                        if names.contains(name) {
                            add(name);
                        }
                    }
                }
                Source::Record { depends_on, .. } => {
                    for (name, _) in depends_on {
                        if inherited(name).is_none() {
                            add(name);
                        }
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
            names: HashMap::with_capacity(names.len() + shadowed.len()),
            parent: parent.cloned(),
            ..Table::default()
        };
        let mut record_sources = Vec::new();
        while let Some(index) = todo.pop() {
            let (source, name, _, decl) = &edges[index];
            let value = match source {
                Source::Template(template, _) => {
                    table.templates.push(template.clone());
                    Resolved::Template(template.clone())
                }
                Source::Name(from) => builtin(from).map(Resolved::Scalar).unwrap_or_else(|| {
                    table
                        .names
                        .get(from)
                        .or_else(|| inherited(from))
                        .unwrap()
                        .clone()
                }),
                Source::Record {
                    shape,
                    depends_on,
                    origin,
                } => {
                    let mut shape = shape.clone();
                    for (source, nesting) in depends_on {
                        if let Some(Resolved::Record(child)) =
                            table.names.get(source).or_else(|| inherited(source))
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
            if let Resolved::Template(t) = &value
                && !t.params.is_empty()
                && matches!(source, Source::Name(_))
            {
                return Err(error(decl, Cause::Arity));
            }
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
        table
            .names
            .extend(shadowed.into_iter().map(|name| (name, Resolved::Hidden)));
        Ok((Self(Arc::new(table)), record_sources))
    }

    fn resolved(&self, name: &str) -> Option<&Resolved> {
        let mut aliases = self;
        loop {
            match aliases.0.names.get(name) {
                Some(Resolved::Hidden) => return None,
                Some(value) => return Some(value),
                None => aliases = aliases.0.parent.as_ref()?,
            }
        }
    }

    fn canonical<'a>(&self, name: &'a str) -> &'a str {
        match self.resolved(name) {
            Some(Resolved::Scalar(base)) => base,
            _ => name,
        }
    }

    pub fn canonical_at<'a>(&self, site: &Node, name: &'a str) -> &'a str {
        if self.0.scopes.is_empty() {
            return self.canonical(name);
        }
        self.linked_scalar(site, name).unwrap_or(name)
    }

    pub fn linked_scalar_at(&self, site: &Node) -> Option<&'static str> {
        if self.0.scopes.is_empty() {
            return None;
        }
        self.linked_scalar(site, &identifier(site).ok()?)
    }

    // Preserve the same ordinary scalar annotation when a script can
    // skip module linking. Structural and packet columns are read by
    // their own parsers and retain the standard Range spelling there.
    pub fn ordinary_scalar_annotation_at(&self, site: &Node) -> Option<&'static str> {
        if self.0.scopes.is_empty()
            && tokens(site)
                .next()
                .is_some_and(|t| t.kind() == K::Identifier && t.text() == "range")
        {
            return self.linked_scalar(site, "range");
        }
        self.linked_scalar_at(site)
    }

    fn linked_scalar(&self, site: &Node, name: &str) -> Option<&'static str> {
        // Alias expansion supplies the resolved scalar to the existing
        // §6 checker; it is not a path resolver or a type application.
        if !tokens(site).map(|t| t.kind()).eq([K::Identifier])
            || site.children().any(|n| n.kind() != K::BracketRow)
        {
            return None;
        }
        self.linked_scalar_name(site, name)
    }

    // Operation syntax attaches its one validated result arrow to the
    // original scalar domain node. Preserve that node's lexical scope.
    pub fn operation_domain(&self, sig: &Node) -> Option<&'static str> {
        if self.0.scopes.is_empty() || !tokens(sig).map(|t| t.kind()).eq([K::Identifier]) {
            return None;
        }
        let arrow = one(sig, K::TypeArrowTail).ok()?;
        if !tokens(&arrow).map(|t| t.kind()).eq([K::Arrow]) {
            return None;
        }
        self.linked_scalar_name(sig, &identifier(sig).ok()?)
    }

    fn linked_scalar_name(&self, site: &Node, name: &str) -> Option<&'static str> {
        let Resolved::Scalar(name) = self.resolved_at(site, name)? else {
            return None;
        };
        Some(*name)
    }

    pub fn templates(&self) -> &[Arc<Template>] {
        &self.0.templates
    }

    pub fn applied_at(&self, site: &Node) -> Option<&Template> {
        if self.0.templates.is_empty() || site.children().any(|t| t.kind() == K::TypePathTail) {
            return None;
        }
        let Resolved::Template(t) = self.resolved_at(site, &identifier(site).ok()?)? else {
            return None;
        };
        Some(t)
    }

    pub fn contains_at(&self, site: &Node, name: &str) -> bool {
        self.resolved_at(site, name).is_some()
    }

    fn resolved_at(&self, site: &Node, name: &str) -> Option<&Resolved> {
        if self.0.scopes.is_empty() {
            return self.resolved(name);
        }
        let root = site.ancestors().last().unwrap();
        let source = ScopeKey::green_address(&root);
        site.ancestors()
            .find_map(|node| self.0.scopes.get(&ScopeKey::new(source, &node)))?
            .resolved(name)
    }

    // The parser puts an arrow tail on the input's original type node.
    // Resolve that scalar atom in its lexical scope without constructing
    // a synthetic node. A hidden/non-scalar name must not become builtin.
    pub fn scalar_endpoint_at(&self, site: &Node, name: &str) -> Result<Option<&'static str>, ()> {
        let mut table = if self.0.scopes.is_empty() {
            self
        } else {
            let root = site.ancestors().last().ok_or(())?;
            let source = ScopeKey::green_address(&root);
            site.ancestors()
                .find_map(|n| self.0.scopes.get(&ScopeKey::new(source, &n)))
                .ok_or(())?
        };
        loop {
            match table.0.names.get(name) {
                Some(Resolved::Scalar(name)) => return Ok(Some(*name)),
                Some(_) => return Ok(None),
                None => match table.0.parent.as_ref() {
                    Some(parent) => table = parent,
                    None => return builtin(name).map(Some).ok_or(()),
                },
            }
        }
    }

    pub fn primitive_at(&self, site: &Node, name: &str) -> Option<Base> {
        Base::from_name(self.canonical_at(site, name))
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
        let Resolved::Record(shape) = self.resolved_at(ty, &bare_name(ty)?)? else {
            return None;
        };
        shape.group()
    }

    pub fn unit(&self, ty: &Node) -> bool {
        empty_tuple(ty)
            || (ty.first_child().is_none()
                && tokens(ty).map(|t| t.kind()).eq([K::Identifier])
                && identifier(ty).is_ok_and(|name| self.canonical_at(ty, &name) == "unit"))
    }
}
