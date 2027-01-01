//! §4.6. Resolve transparent aliases once per compilation unit. A
//! declaration depends on the aliases used by its right-hand side.
//! No declaration creates a value slot, and name lookup walks no chain.
use super::{Cause, Diagnostic, K, Node, error, identifier, one, tokens, unsupported};
use crate::interval::Base;
use std::{
    borrow::Cow,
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
    // A closed list or array of records keeps the entire application
    // in the same lexical frame as a direct record declaration.
    kind: K,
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
                            K::Identifier => {
                                dependencies.push(spelled(&node, head.text()).into_owned());
                            }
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
    super::has_tokens(ty, [])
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

// This is a syntax check only. Column::check_argument resolves the
// owner in the declaration frame, including the installed option type.
fn column_argument(ty: &Node) -> Option<Node> {
    let name = bare_name(ty)?;
    if !matches!(
        spelled(ty, &name).as_ref(),
        "list" | "array" | "opt" | "std::data::opt::opt" | "std::prelude::opt"
    ) {
        return None;
    }
    let mut args = after_path(ty);
    let arg = args.next().filter(|n| n.kind() == K::TypeApplyArgument)?;
    if args.next().is_some() {
        return None;
    }
    one(&arg, K::TypeExpression).ok()
}

// An anonymous record at the end of a saturated column type has no
// nominal constructor for the ordinary template resolver to look up.
fn column_leaf(mut ty: Node) -> Option<Node> {
    let mut nested = false;
    while let Some(arg) = column_argument(&ty) {
        ty = ungroup_source(arg);
        nested = true;
    }
    nested.then_some(ty)
}

fn bare_name(ty: &Node) -> Option<Cow<'_, str>> {
    super::has_tokens(ty, [K::Identifier])
        .then(|| super::identifier_text(ty).ok())
        .flatten()
}

/// The name or the path that is all of a written type.
pub(super) fn written_name(ty: &Node) -> Option<String> {
    atomic(ty)
        .then(|| bare_name(ty))
        .flatten()
        .map(|name| spelled(ty, &name).into_owned())
}

/// The parts of a written type that do not belong to its name.
pub(super) fn after_path(ty: &Node) -> impl Iterator<Item = Node> + use<> {
    ty.children().filter(|n| n.kind() != K::TypePathTail)
}

pub(super) fn has_path(ty: &Node) -> bool {
    path_segments(&ty.green()).next().is_some()
}

// A TypePathTail uses identifier_token directly, including on editable
// trees. Preserve missing or ambiguous names for callers which reject
// them. A lexical lookup can instead skip those segments as before.
pub(super) fn path_segments(green: &rowan::GreenNodeData) -> impl Iterator<Item = Option<&str>> {
    green
        .children()
        .filter_map(rowan::NodeOrToken::into_node)
        .filter(|n| n.kind() == K::TypePathTail.into())
        .map(|tail| super::identifier_token(tail, K::TypePathTail))
}

/// Whether a type is written with nothing after its name or its path.
pub(super) fn atomic(ty: &Node) -> bool {
    ty.green()
        .children()
        .filter_map(rowan::NodeOrToken::into_node)
        .all(|n| n.kind() == K::TypePathTail.into())
}

/// The path that starts with a name, or the name itself. Some readers
/// pass the whole path already.
fn spelled<'a>(site: &Node, name: &'a str) -> Cow<'a, str> {
    let mut path = Cow::Borrowed(name);
    if name.contains("::") {
        return path;
    }
    for next in path_segments(&site.green()).flatten() {
        let path = path.to_mut();
        path.push_str("::");
        path.push_str(next);
    }
    path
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
        if column_argument(&ty).is_some() {
            // The declaration checker resolves the constructor. Its
            // argument still contributes alias edges, including cycles.
            continue;
        }
        // A nominal or alias head can be applied here. Walk its
        // children separately so a nested argument still creates
        // a dependency, even when the outer constructor is unused.
        if let Some(name) = bare_name(&ty)
            && after_path(&ty).all(|arg| arg.kind() == K::TypeApplyArgument)
        {
            let name = spelled(&ty, &name).into_owned();
            if builtin(&name).is_none() && name != "range" {
                names.push((name, nesting));
            }
        } else if tokens(&ty).next().is_some()
            || !matches!(
                ty.first_child().map(|child| child.kind()),
                Some(K::NamedRecordType | K::ParenthesizedTypeGroup | K::PolymorphicVariantType)
            )
            || ty.children().count() != 1
        {
            return Err(unsupported(&ty));
        }
    }
    Ok(Source::Record {
        shape: RecordShape {
            kind: group.kind(),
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
            .find(|site| site.kind() == self.kind && site.text_range() == self.range)
    }

    fn expand(&mut self, other: &Self, nesting: usize) -> bool {
        // Graph and runtime records are structural trees. Check the size
        // here, before resolving a short alias DAG to a deep or wide tree.
        self.nodes = self.nodes.saturating_add(other.nodes);
        self.depth = self.depth.max(nesting.saturating_add(other.depth));
        self.nodes <= 16_384 && self.depth <= 64
    }
}

/// The aliases of one module, and the names from other modules that it sees.
#[derive(Default)]
pub(super) struct Frame {
    pub items: Vec<Node>,
    pub parent: Option<usize>,
    /// A spelling with no target hides an alias of a module around this one.
    pub names: HashMap<String, Option<Binding<Target>>>,
}

/// An alias creates a dependency edge. A nominal declaration already
/// supplies a name and keeps the identity chosen by the module linker.
pub(super) enum Binding<T> {
    Alias(T),
    Nominal,
}

/// The module and the name of a declaration.
pub(super) type Target = (usize, String);

pub(super) struct Linked {
    pub scopes: Vec<Aliases>,
    /// Every alias comes after those that it uses.
    pub templates: Vec<Arc<Template>>,
    pub records: Vec<Node>,
}

struct Declared {
    frame: usize,
    source: Source,
    name: String,
    ty: Node,
    decl: Node,
}

/// The aliases and the nominal types that one module declares.
#[derive(Default)]
struct Names {
    aliases: HashMap<String, usize>,
    nominal: HashSet<String>,
}

fn declared(frame: usize, decl: Node, records: bool) -> Result<Declared, Diagnostic> {
    let name = identifier(&decl)?;
    let mut parts = decl.children().peekable();
    let params = parts.next_if(|n| n.kind() == K::DeclarationTypeParameterList);
    let ty = parts
        .next()
        .filter(|n| n.kind() == K::TypeExpression && parts.peek().is_none())
        .ok_or_else(|| unsupported(&decl))?;
    let rhs = ungroup_source(ty.clone());
    let source =
        if records && params.is_none() && column_leaf(rhs.clone()).and_then(record_rhs).is_some() {
            record_source(rhs)?
        } else if records
            && (params.is_some() || rhs.children().any(|n| n.kind() == K::TypeApplyArgument))
        {
            Template::read(&decl, params.as_ref(), &ty)?
        } else if params.is_some() {
            return Err(unsupported(&decl));
        } else if empty_tuple(&rhs) {
            Source::Name("unit".into())
        } else if let Some(name) = written_name(&rhs) {
            Source::Name(name)
        } else if records && let Some(group) = record_rhs(rhs.clone()) {
            record_source(group)?
        } else if records && one(&rhs, K::ParenthesizedTypeGroup).is_ok() {
            Template::read(&decl, None, &ty)?
        } else {
            return Err(unsupported(&decl));
        };
    if builtin(&name).is_some() {
        return Err(unsupported(&decl));
    }
    Ok(Declared {
        frame,
        source,
        name,
        ty,
        decl,
    })
}

fn declared_names(
    index: usize,
    frame: &Frame,
    records: bool,
    edges: &mut Vec<Declared>,
) -> Result<Names, Diagnostic> {
    let mut names = Names::default();
    for decl in frame.items.iter().filter(|n| declaration(n)) {
        let edge = declared(index, decl.clone(), records)?;
        if names
            .aliases
            .insert(edge.name.clone(), edges.len())
            .is_some()
        {
            return Err(error(decl, Cause::Duplicate(edge.name)));
        }
        edges.push(edge);
    }
    for decl in frame.items.iter().filter(|n| {
        matches!(
            n.kind(),
            K::EnumDeclaration
                | K::StructDeclaration
                | K::ActDeclaration
                | K::ErrorDeclaration
                | K::TypeDeclaration
        ) && !declaration(n)
    }) {
        let name = if decl.kind() == K::ActDeclaration {
            identifier(&decl.first_child().ok_or_else(|| unsupported(decl))?)?
        } else {
            identifier(decl)?
        };
        if names.aliases.contains_key(&name) {
            return Err(error(decl, Cause::Duplicate(name)));
        }
        if !names.aliases.is_empty() && builtin(&name).is_some() {
            return Err(unsupported(decl));
        }
        names.nominal.insert(name);
    }
    Ok(names)
}

/// Resolve the aliases of every module together, so a declaration can use
/// one that another module exports. A failure names its module.
pub(super) fn collect_frames(
    frames: &[Frame],
    records: bool,
) -> Result<Linked, (usize, Diagnostic)> {
    let mut edges = Vec::new();
    let mut names = Vec::with_capacity(frames.len());
    for (index, frame) in frames.iter().enumerate() {
        names.push(declared_names(index, frame, records, &mut edges).map_err(|e| (index, e))?);
    }
    let lookup = |mut frame: usize, name: &str| {
        loop {
            if let Some(&edge) = names[frame].aliases.get(name) {
                return Some(Binding::Alias(edge));
            }
            if names[frame].nominal.contains(name) {
                return Some(Binding::Nominal);
            }
            if let Some(target) = frames[frame].names.get(name) {
                return match target.as_ref()? {
                    Binding::Alias((frame, name)) => {
                        names[*frame].aliases.get(name).copied().map(Binding::Alias)
                    }
                    Binding::Nominal => Some(Binding::Nominal),
                };
            }
            frame = frames[frame].parent?;
        }
    };
    let find = |frame, name: &str| match lookup(frame, name) {
        Some(Binding::Alias(index)) => Some(index),
        _ => None,
    };

    // A name that no alias declares can be a nominal type. Its own lookup
    // reads the right-hand side in the scope of the declaration.
    for index in 0..edges.len() {
        let edge = &edges[index];
        if records
            && let Source::Name(name) = &edge.source
            && builtin(name).is_none()
            && find(edge.frame, name).is_none()
        {
            let source = Template::read(&edge.decl, None, &edge.ty);
            edges[index].source = source.map_err(|e| (edges[index].frame, e))?;
        }
    }

    let mut users: HashMap<usize, Vec<usize>> = HashMap::new();
    let mut missing = vec![0; edges.len()];
    let mut todo = Vec::new();
    for (index, edge) in edges.iter().enumerate() {
        let mut add = |name: &str, required: bool| match lookup(edge.frame, name) {
            Some(Binding::Alias(source)) => {
                users.entry(source).or_default().push(index);
                missing[index] += 1;
            }
            // The field checker verifies the nominal head after
            // collecting structures in the declaring module.
            Some(Binding::Nominal) if matches!(edge.source, Source::Record { .. }) => (),
            _ if required => missing[index] += 1,
            _ => (),
        };
        match &edge.source {
            Source::Name(name) if builtin(name).is_some() => (),
            Source::Name(name) => add(name, true),
            Source::Template(_, dependencies) => {
                for name in dependencies {
                    add(name, false);
                }
            }
            Source::Record { depends_on, .. } => {
                for (name, _) in depends_on {
                    // An alias named any still participates in ordering
                    // and cycle checks. Without one, the field checker
                    // resolves the top type in its declaring scope.
                    add(name, name != "any");
                }
            }
        }
        if missing[index] == 0 {
            todo.push(index);
        }
    }
    // Reject cycles even when they pass through a field and even
    // when no value annotation refers to the declaration.
    let mut resolved: Vec<Option<Resolved>> = vec![None; edges.len()];
    let mut templates = Vec::new();
    let mut record_sources = Vec::new();
    while let Some(index) = todo.pop() {
        let edge = &edges[index];
        let fail = |e| (edge.frame, e);
        let source = |name: &str| find(edge.frame, name).and_then(|i| resolved[i].as_ref());
        // A named record inside a list, array or option is known only
        // after resolving its alias, including forward references.
        let structural;
        let rhs = if let Source::Template(t, _) = &edge.source
            && t.params.is_empty()
            && let ty = ungroup_source(edge.ty.clone())
            && let Some(leaf) = column_leaf(ty.clone())
            && let Some(name) = written_name(&leaf)
            && matches!(source(&name), Some(Resolved::Record(_)))
        {
            structural = record_source(ty).map_err(fail)?;
            &structural
        } else {
            &edge.source
        };
        let value = match rhs {
            Source::Template(template, _) => {
                templates.push(template.clone());
                Resolved::Template(template.clone())
            }
            Source::Name(from) => builtin(from)
                .map(Resolved::Scalar)
                .unwrap_or_else(|| source(from).unwrap().clone()),
            Source::Record {
                shape,
                depends_on,
                origin,
            } => {
                let mut shape = shape.clone();
                for (name, nesting) in depends_on {
                    if let Some(Resolved::Record(child)) = source(name)
                        && !shape.expand(child, *nesting)
                    {
                        return Err(fail(unsupported(&edge.decl)));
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
            && matches!(edge.source, Source::Name(_))
        {
            return Err(fail(error(&edge.decl, Cause::Arity)));
        }
        if matches!(value, Resolved::Record(_))
            && (edge.name == "range"
                || edge
                    .decl
                    .children()
                    .any(|n| n.kind() == K::DeclarationTypeParameterList))
        {
            return Err(fail(unsupported(&edge.decl)));
        }
        resolved[index] = Some(value);
        for child in users.remove(&index).into_iter().flatten() {
            missing[child] -= 1;
            if missing[child] == 0 {
                todo.push(child);
            }
        }
    }
    if let Some((edge, _)) = edges.iter().zip(&resolved).find(|(_, r)| r.is_none()) {
        return Err((edge.frame, unsupported(&edge.ty)));
    }

    let mut scopes: Vec<Aliases> = Vec::with_capacity(frames.len());
    for (index, frame) in frames.iter().enumerate() {
        let parent = frame.parent.map(|i| scopes[i].clone());
        let Names { aliases, nominal } = &names[index];
        let mut table = HashMap::with_capacity(aliases.len() + frame.names.len());
        for (name, &edge) in aliases {
            table.insert(name.clone(), resolved[edge].clone().unwrap());
        }
        for name in nominal.iter().chain(frame.names.keys()) {
            if table.contains_key(name) {
                continue;
            }
            if let Some(edge) = find(index, name) {
                table.insert(name.clone(), resolved[edge].clone().unwrap());
            } else if parent.as_ref().is_some_and(|p| p.resolved(name).is_some()) {
                table.insert(name.clone(), Resolved::Hidden);
            }
        }
        if table.is_empty() {
            scopes.push(parent.unwrap_or_default());
            continue;
        }
        scopes.push(Aliases(Arc::new(Table {
            has_records: table.values().any(|r| matches!(r, Resolved::Record(_))),
            names: table,
            parent,
            ..Table::default()
        })));
    }
    Ok(Linked {
        scopes,
        templates,
        records: record_sources,
    })
}

impl Aliases {
    pub fn collect(root: &Node) -> Result<Self, Diagnostic> {
        Self::collect_in(root, false).map(|(aliases, _)| aliases)
    }

    pub fn collect_script(root: &Node) -> Result<(Self, Vec<Node>), Diagnostic> {
        Self::collect_in(root, true)
    }

    fn collect_in(root: &Node, records: bool) -> Result<(Self, Vec<Node>), Diagnostic> {
        let frame = Frame {
            items: root.children().collect(),
            ..Frame::default()
        };
        let mut linked = collect_frames(&[frame], records).map_err(|(_, e)| e)?;
        let aliases = linked.scopes.pop().unwrap_or_default();
        if linked.templates.is_empty() {
            return Ok((aliases, linked.records));
        }
        let mut table = Arc::into_inner(aliases.0).expect("a new table");
        table.templates = linked.templates;
        Ok((Self(Arc::new(table)), linked.records))
    }

    pub fn scoped(
        frames: Vec<(Node, Self)>,
        templates: Vec<Arc<Template>>,
        locate: impl Fn(&Node, Diagnostic) -> Diagnostic,
    ) -> Result<Self, Diagnostic> {
        let mut table = Table {
            templates,
            ..Table::default()
        };
        for (body, aliases) in frames {
            table.has_records |= aliases.has_records();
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
            || site
                .children()
                .any(|n| !matches!(n.kind(), K::BracketRow | K::TypePathTail))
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
        let mut parts = after_path(sig);
        let arrow = parts.next().filter(|n| n.kind() == K::TypeArrowTail)?;
        if parts.next().is_some() || !tokens(&arrow).map(|t| t.kind()).eq([K::Arrow]) {
            return None;
        }
        self.linked_scalar_name(sig, &identifier(sig).ok()?)
    }

    pub fn linked_scalar_name(&self, site: &Node, name: &str) -> Option<&'static str> {
        let Resolved::Scalar(name) = self.resolved_at(site, name)? else {
            return None;
        };
        Some(*name)
    }

    pub fn templates(&self) -> &[Arc<Template>] {
        &self.0.templates
    }

    pub fn applied_at(&self, site: &Node) -> Option<&Template> {
        if self.0.templates.is_empty() {
            return None;
        }
        let Resolved::Template(t) = self.resolved_at(site, &identifier(site).ok()?)? else {
            return None;
        };
        Some(t)
    }

    /// The right-hand side that an alias without parameters stands for. It
    /// keeps the scope of its declaration.
    pub fn declared_at(&self, site: &Node) -> Option<Node> {
        if self.0.templates.is_empty() && !self.has_records() {
            return None;
        }
        match self.resolved_at(site, &identifier(site).ok()?)? {
            Resolved::Record(s) if s.kind == K::TypeExpression => s.group(),
            Resolved::Template(t) if t.params.is_empty() => Some(ungroup_source(t.body())),
            _ => None,
        }
    }

    /// The whole name, product or container denoted by an alias.
    /// An annotation reads its parts in the declaration's scope.
    pub fn plain_at(&self, ty: &Node) -> Option<Node> {
        // The effect row belongs to the arrow, outside the result
        // alias. Never expand a partial or over-applied alias here.
        if !atomic(ty) && !after_path(ty).map(|n| n.kind()).eq([K::BracketRow]) {
            return None;
        }
        self.declared_at(ty).filter(|declared| {
            atomic(declared)
                || tokens(declared).next().is_none()
                || column_argument(declared).is_some()
        })
    }

    pub fn contains_at(&self, site: &Node, name: &str) -> bool {
        self.resolved_at(site, name).is_some()
    }

    fn resolved_at(&self, site: &Node, name: &str) -> Option<&Resolved> {
        let name = &*spelled(site, name);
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
        let name = &*spelled(site, name);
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
        if has_path(site) {
            // Only an alias can give a path the meaning of a scalar.
            return Base::from_name(self.linked_scalar_name(site, name)?);
        }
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
            if !after_path(ty).map(|n| n.kind()).eq([K::BracketRow]) {
                return None;
            }
            ty
        } else {
            ungrouped = ungroup_source(ty.clone());
            written_name(&ungrouped)?;
            &ungrouped
        };
        let Resolved::Record(shape) = self.resolved_at(ty, &bare_name(ty)?)? else {
            return None;
        };
        if shape.kind != K::NamedRecordType {
            return None;
        }
        shape.group()
    }

    pub fn unit(&self, ty: &Node) -> bool {
        empty_tuple(ty)
            || atomic(ty)
                && bare_name(ty)
                    .is_some_and(|name| self.canonical_at(ty, &spelled(ty, &name)) == "unit")
    }
}

#[test]
fn path_segments_agree_with_cursor_lookup_including_recovery() {
    let mut builder = rowan::GreenNodeBuilder::new();
    builder.start_node(K::TypeExpression.into());
    builder.token(K::Identifier.into(), "pkg");
    for names in [&["first"][..], &[], &["two", "words"], &["末尾"]] {
        builder.start_node(K::TypePathTail.into());
        for name in names {
            builder.token(K::Identifier.into(), name);
        }
        builder.finish_node();
    }
    builder.finish_node();
    let root = Node::new_root(builder.finish());
    for ty in [root.clone(), root.clone_for_update()] {
        let expected: Vec<_> = ty.children().map(|n| identifier(&n).ok()).collect();
        assert!(path_segments(&ty.green()).eq(expected.iter().map(Option::as_deref)));
        assert_eq!(spelled(&ty, "pkg"), "pkg::first::末尾");
        assert_eq!(spelled(&ty, "a::b"), "a::b");
        assert!(has_path(&ty) && atomic(&ty));
    }
}
