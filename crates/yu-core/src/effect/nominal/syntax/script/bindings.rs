use super::super::{
    binders, children, has_children,
    modules::{At, Link},
};
use super::*;
use rowan::GreenNodeData;

mod declaration;
pub(super) use declaration::Declaration;
mod dependencies;
mod parameter_shape;
use parameter_shape::ParameterShape;
mod methods;
pub(super) use methods::Methods;
mod local;
#[cfg(test)]
mod local_block;
pub(super) mod with_scope;
pub(super) use local::{Group, local_name};

pub(super) const CALL_LIMIT: usize = 64;

// Scope and specialization remain with each caller. Store only the
// lexical tokens and syntactic eligibility of nested bodies.
pub(super) use dependencies::{Bodies, Reference};

// A bare lambda RHS can be wrapped in a one-operand operator chain.
fn direct_lambda(rhs: &Node) -> Option<Node> {
    match rhs.kind() {
        K::LambdaExpression => Some(rhs.clone()),
        K::OperatorChain => one(rhs, K::LambdaExpression).ok(),
        _ => None,
    }
}

pub(super) fn named_value_annotation(pattern: &Node) -> Option<Node> {
    value_annotation(pattern, false)
}

// Discarding the value is not the same as discarding its annotation.
// Keep the name-dependent storage and owner decisions on the stricter reader.
fn value_annotation(pattern: &Node, include_discarded: bool) -> Option<Node> {
    let green = pattern.green();
    let (name, Some(_)) = identifier_binding(&green)? else {
        return None;
    };
    if matches!(name, "true" | "false") || (!include_discarded && name == "_") {
        return None;
    }
    pattern.last_child()?.first_child()
}

// Only a single identifier, optionally followed by one type annotation.
// Alias and application tails must go through the full pattern reader.
pub(super) fn identifier_binding(
    pattern: &GreenNodeData,
) -> Option<(&str, Option<&GreenNodeData>)> {
    let mut parts = pattern.children().filter_map(|c| c.into_node());
    let head = parts.next()?;
    if head.kind() != K::IdentifierPattern.into() {
        return None;
    }
    let annotation = if let Some(ann) = parts.next() {
        if ann.kind() != K::PatternTypeAnnotation.into() || parts.next().is_some() {
            return None;
        }
        Some(single_child(ann).filter(|ty| ty.kind() == K::TypeExpression.into())?)
    } else {
        None
    };
    Some((single_name(head)?, annotation))
}

pub(super) fn single_child(green: &GreenNodeData) -> Option<&GreenNodeData> {
    let mut nodes = green.children().filter_map(|c| c.into_node());
    let first = nodes.next()?;
    nodes.next().is_none().then_some(first)
}

pub(super) fn single_name(green: &GreenNodeData) -> Option<&str> {
    let mut words = spellings(green);
    let (K::Identifier, name) = words.next()? else {
        return None;
    };
    words.next().is_none().then_some(name)
}

impl Driver<'_> {
    // §§3b.7, 4.2. Inspect only a complete, positional binder tree.
    // A parenthesized type belongs to its original leaf, not to the tuple.
    // Do not enter defaults, constructor/alias/or patterns, records, or lists.
    fn positional_type_names(&self, pattern: &Node) -> smallvec::SmallVec<[Node; 2]> {
        let tuple = |pat: &Node| {
            one(pat, K::ParenthesizedPattern)
                .ok()
                .filter(product::comma)
        };
        let Some(root) = tuple(pattern) else {
            return smallvec::SmallVec::new();
        };
        // No new lexical scope occurs in this restricted positional tree.
        let types = self.types_at(pattern);
        let mut pending = smallvec::SmallVec::<[Node; 8]>::new();
        let mut annotations = smallvec::SmallVec::new();
        let push = |pending: &mut smallvec::SmallVec<[Node; 8]>, group: &Node| {
            let start = pending.len();
            for child in group.children() {
                if child.kind() != K::Pattern {
                    return false;
                }
                pending.push(child);
            }
            pending[start..].reverse();
            start < pending.len()
        };
        if !push(&mut pending, &root) {
            return smallvec::SmallVec::new();
        }
        while let Some(pat) = pending.pop() {
            let Some(pat) = parameter_pattern(pat) else {
                return smallvec::SmallVec::new();
            };
            let ordinary_leaf = |head: &Node| {
                plain_identifier(head).is_some_and(|name| {
                    name == "_"
                        || (!matches!(name, "true" | "false")
                            && !types.opens_constructor(name)
                            && !self.lib.exports.opens_constructor(name))
                })
            };
            if let Some(ty) = value_annotation(&pat, true) {
                if !pat.first_child().is_some_and(|head| ordinary_leaf(&head)) {
                    return smallvec::SmallVec::new();
                }
                annotations.push(ty);
            } else if let Some(group) = tuple(&pat) {
                if !push(&mut pending, &group) {
                    return smallvec::SmallVec::new();
                }
            } else if !one(&pat, K::IdentifierPattern).is_ok_and(|head| ordinary_leaf(&head)) {
                // Never publish a partial check for an unsupported binder tree.
                return smallvec::SmallVec::new();
            }
        }
        annotations
    }

    fn written_pattern_type_names(&self, pattern: Node) -> smallvec::SmallVec<[Node; 2]> {
        let Some(pattern) = parameter_pattern(pattern) else {
            return smallvec::SmallVec::new();
        };
        if let Some(ty) = value_annotation(&pattern, true) {
            smallvec::smallvec![ty]
        } else {
            self.positional_type_names(&pattern)
        }
    }
}

pub(super) fn free_references(link: Option<&Link>, node: &Node) -> Vec<Reference> {
    let mut reads = dependencies::Reads::default();
    reads.scan(link, node, "", &|_| false);
    reads.references
}

impl Driver<'_> {
    // Dependency collection visits bodies and defaults without folding
    // branches or requiring that their expressions lower to the graph.
    fn check_closed_module_references(
        &self,
        position: Option<usize>,
        references: &[Reference],
    ) -> Check<()> {
        for read in references {
            // A qualified head always retains its cursor.
            let Reference::Exact(token) = read else {
                continue;
            };
            if token.text() != "std" {
                continue;
            }
            let Some(head) = token.parent() else { continue };
            if head.kind() != K::IdentifierExpression
                || self
                    .link
                    .is_some_and(|link| link.shadows_bundled_std(position, &head))
            {
                continue;
            }
            let mut path = head
                .siblings(rowan::Direction::Next)
                .skip(1)
                .take_while(|tail| tail.kind() == K::PathTail);
            let Some(first) = path.next() else { continue };
            let (owner, leaf) = super::linked::member("std".into(), first, path)?;
            let name = identifier(&leaf)?;
            if self.lib.direct_module_export(&owner, &name) == Some(false) {
                return Err(self.locate(&head, error(&leaf, Cause::Unknown(name))));
            }
        }
        Ok(())
    }
}

pub(super) mod values;

pub(super) struct Receiver {
    pub name: String,
    pub owner: String,
    pub inherited: Box<[attached::FixedReceiver]>,
    private: Option<Node>,
    access: Access,
}

impl Definition {
    // The editor may retain the result of reading an ordinary module
    // binding before the first solve. Each image must have *new*
    // inference cells, including for a function solved only after an
    // initializer. A handler or receiver has additional lexical inputs.
    // A complete polymorphic signature owns a write-once entry in
    // the current shared-code table. Never carry that cell across.
    pub(super) fn unbound_module_function(&self) -> bool {
        self.module_binding
            && self.scheme.is_none()
            && self.receiver.is_none()
            && self.local_loop.is_none()
            && self.entry.is_none()
            && self.inferred.get().is_none()
            && self.lifted.get().is_none()
    }

    pub(super) fn unbound_copy(&self) -> Option<Self> {
        if !self.unbound_module_function() {
            return None;
        }
        Some(Self {
            inferred: Default::default(),
            lifted: Default::default(),
            recursive: self.recursive.clone(),
            scheme: None,
            scalar_duplicate: self.scalar_duplicate.clone(),
            references: self.references.clone(),
            has_qualified_reads: self.has_qualified_reads,
            position: self.position,
            entry: None,
            module_binding: self.module_binding,
            params: self.params.clone(),
            clauses: self.clauses.clone(),
            body: self.body.clone(),
            result: self.result.clone(),
            receiver: None,
            local_loop: None,
        })
    }

    // Shared code forgets quantified values. A body which sends one with an
    // operation, receives one from it or chooses between multiple
    // arguments of the result type needs the ordinary instances (§4.7).
    pub(super) fn erased(&self) -> Option<&Rc<poly::Scheme>> {
        self.scheme.as_ref().filter(|s| {
            !s.result_needs_value && !self.inferred.get().is_some_and(|s| s.live_variables)
        })
    }

    pub(super) fn scalar_duplicate(&self) -> Option<Diagnostic> {
        let (site, name) = self.scalar_duplicate.as_ref()?;
        Some(error(site, Cause::Duplicate(name.clone())))
    }

    // §2.2. A private companion method is selectable only inside that
    // companion, including nested expressions and delayed calls. An `our`
    // method is selectable in the files of its band.
    pub(super) fn visible_at(&self, site: &Node, bands: &Bands) -> bool {
        self.receiver.as_ref().is_none_or(|r| {
            r.access.reaches(site, bands)
                && r.private
                    .as_ref()
                    .is_none_or(|scope| site.ancestors().any(|node| &node == scope))
        })
    }
}

pub(super) struct Definition {
    pub inferred: std::cell::OnceCell<Arc<rows::Scheme>>,
    // A local scheme can have additional arguments for lexical captures.
    // Its dictionary sites still belong to this body, its arity does not.
    pub lifted: std::cell::OnceCell<Arc<rows::Scheme>>,
    pub scheme: Option<Rc<poly::Scheme>>,
    scalar_duplicate: Option<(Node, String)>,
    pub recursive: std::cell::Cell<bool>,
    pub references: declaration::Sites<Reference>,
    has_qualified_reads: bool,
    pub position: Option<usize>,
    pub entry: Option<usize>,
    pub module_binding: bool,
    pub params: declaration::Sites<Param>,
    pub clauses: Vec<Node>,
    pub body: Node,
    pub receiver: Option<Receiver>,
    pub result: Option<Node>,
    pub local_loop: Option<Box<rows::Handler>>,
}

#[derive(Clone)]
pub(super) enum Param {
    Unit,
    Pattern {
        node: Node,
        // Computed once on this occurrence. A failed read is still
        // unsupported by the row solver, even on a later attempt.
        effective: ParameterShape,
        optional_record: bool,
        computation: bool,
        binds_only: std::cell::OnceCell<bool>,
    },
}

/// A single irrefutable input is shared by the checked head and every alias.
/// Choice and constructor tails still belong to case matching, not binding.
pub(super) struct BindingShape {
    pub head: Node,
    pub annotation: Option<Node>,
    pub aliases: Vec<(String, Node)>,
}

struct OpenParameter {
    node: Node,
    shape: Option<BindingShape>,
}

impl OpenParameter {
    fn read(node: Node) -> Option<Self> {
        let node = parameter_pattern(node)?;
        let shape = BindingShape::read_parameter(&node).ok();
        Some(Self { node, shape })
    }
}

impl BindingShape {
    pub fn read(pat: &Node) -> Check<Self> {
        let mut parts = pat.children();
        let head = parts.next().ok_or_else(|| unsupported(pat))?;
        let mut annotation = None;
        let mut aliases = Vec::new();
        for tail in parts {
            match tail.kind() {
                K::PatternTypeAnnotation if annotation.is_none() => {
                    annotation = Some(one(&tail, K::TypeExpression)?);
                }
                K::PatternAliasTail => {
                    let name = identifier(&tail)?;
                    if name != "_" {
                        aliases.push((name, tail));
                    }
                }
                _ => return Err(unsupported(pat)),
            }
        }
        Ok(Self {
            head,
            annotation,
            aliases,
        })
    }

    pub fn read_parameter(pat: &Node) -> Check<Self> {
        let mut shape = Self::read(pat)?;
        while shape.head.kind() == K::ParenthesizedPattern && !product::comma(&shape.head) {
            let Ok(inner) = one(&shape.head, K::Pattern) else {
                break;
            };
            let mut inside = Self::read(&inner)?;
            if shape.annotation.is_some() && inside.annotation.is_some() {
                break;
            }
            inside.annotation = inside.annotation.or(shape.annotation);
            inside.aliases.extend(shape.aliases);
            shape = inside;
        }
        Ok(shape)
    }
}

/// §3b.3. With no front or back elements a single spread binds the
/// original list. Any other length or subpattern needs a matching arm.
pub(super) fn whole_list_binding(head: &Node) -> Check<Option<Node>> {
    let spread = one(head, K::ListPatternSpreadItem)?;
    if spread.first_child().is_none() {
        return Ok(None);
    }
    // Parentheses around the sole rest binder do not change the value
    // or its irrefutability. Reuse the ordinary strict grouping reader:
    // a tuple, annotation, as-pattern or alternative is not a group.
    let pattern = one(&spread, K::Pattern)?;
    let binder = parameter_pattern(pattern.clone()).ok_or_else(|| unsupported(&pattern))?;
    let id = one(&binder, K::IdentifierPattern)?;
    match plain_identifier(&id) {
        Some("_") => Ok(None),
        Some("true" | "false") | None => Err(unsupported(&id)),
        Some(_) => Ok(Some(id)),
    }
}

impl Driver<'_> {
    pub(super) fn whole_list_binding_name(&self, head: &Node) -> Check<Option<String>> {
        let Some(id) = whole_list_binding(head)? else {
            return Ok(None);
        };
        if self.types_at(&id).resolve(&id, None)?.is_some()
            || self.lib.exports.resolve(&id, None)?.is_some()
        {
            return Err(unsupported(&id));
        }
        Ok(Some(identifier(&id)?))
    }
}

pub(super) fn scalar_initializer_alias(pat: &Node) -> Option<BindingShape> {
    let shape = super::scalar_alias_shape(pat)?;
    // A grouped annotation checks only its subpattern. Flattening that
    // view into the initializer would also convert an outer alias.
    (shape.annotation.is_none()
        || pat
            .first_child()
            .is_some_and(|head| head.kind() == K::IdentifierPattern))
    .then_some(shape)
}

pub(in super::super) fn parameter_pattern(mut node: Node) -> Option<Node> {
    while apply::argument_shape(&node, [K::ParenthesizedPattern]) {
        let group = node.first_child()?;
        let inner = group.first_child()?;
        if product::comma(&group) || !apply::argument_shape(&group, [K::Pattern]) {
            break;
        }
        node = inner;
    }
    Some(node)
}

// A single identifier has no defaults or aliases. Retain its original
// pattern for later resolution, without opening a cursor for the head.
pub(super) fn bare_parameter(node: &Node) -> Option<&str> {
    let std::borrow::Cow::Borrowed(pattern) = node.green() else {
        return None;
    };
    bare_pattern(pattern)
}

pub(super) fn bare_pattern(pattern: &GreenNodeData) -> Option<&str> {
    let head = single_child(pattern)?;
    if pattern.kind() != K::Pattern.into()
        || head.kind() != K::IdentifierPattern.into()
        || head.children().any(|part| part.into_node().is_some())
    {
        return None;
    }
    let name = single_name(head)?;
    (!matches!(name, "true" | "false")).then_some(name)
}

fn primitive_scalar_annotation(ty: &Node) -> bool {
    primitive_scalar_type(&ty.green())
}

fn primitive_scalar_type(ty: &GreenNodeData) -> bool {
    ty.children().all(|c| c.into_node().is_none())
        && single_name(ty).is_some_and(|name| Base::from_name(name).is_some())
}

impl Param {
    // No annotation, alias, default, computation or pattern work can
    // precede the first read of the function body.
    pub(super) fn plain_binder(&self) -> Option<&str> {
        let Self::Pattern {
            node,
            effective: ParameterShape::Direct,
            optional_record: false,
            computation: false,
            ..
        } = self
        else {
            return None;
        };
        let std::borrow::Cow::Borrowed(pattern) = node.green() else {
            return None;
        };
        let (name, None) = identifier_binding(pattern)? else {
            return None;
        };
        (!matches!(name, "true" | "false")).then_some(name)
    }

    // §2.1. Independently written scalar stages are lambda binders;
    // two names in a product or a shared call tail are not separate stages.
    // Return the original pattern. Only a duplicate diagnostic needs
    // a cursor for the identifier itself.
    fn scalar_stage(&self) -> Option<(&Node, bool)> {
        let Self::Pattern {
            node,
            optional_record: false,
            computation: false,
            ..
        } = self
        else {
            return None;
        };
        let green = node.green();
        let (_, annotation) = identifier_binding(&green)?;
        if annotation.is_some_and(|ty| !primitive_scalar_type(ty)) {
            return None;
        }
        node.ancestors()
            .find(|n| matches!(n.kind(), K::PatternMlApplicationTail | K::PatternCallTail))
            .filter(|stage| single_child(&stage.green()).is_some())?;
        Some((node, annotation.is_some()))
    }

    pub(super) fn is_single_scalar_stage(&self) -> bool {
        self.scalar_stage().is_some()
    }

    pub(super) fn read(node: Node) -> Self {
        if bare_parameter(&node).is_some() {
            return Self::bare(node);
        }
        Self::from_open(OpenParameter::read(node))
    }

    fn bare(node: Node) -> Self {
        Self::Pattern {
            node,
            effective: ParameterShape::Direct,
            optional_record: false,
            computation: false,
            binds_only: Default::default(),
        }
    }

    fn from_open(open: Option<OpenParameter>) -> Self {
        let Some(OpenParameter {
            node,
            shape: effective,
        }) = open
        else {
            return Self::Unit;
        };
        let optional_record = effective
            .as_ref()
            .map(|shape| shape.head.clone())
            .or_else(|| node.first_child())
            .filter(|n| n.kind() == K::RecordPattern)
            .is_some_and(|pat| {
                pat.children().all(|field| {
                    field.kind() == K::RecordPatternField
                        && field
                            .last_child()
                            .is_some_and(|rhs| rhs.kind() == K::OperatorChain)
                })
            });
        let computation = effective
            .as_ref()
            .and_then(|shape| shape.annotation.as_ref())
            .is_some_and(|ty| rows::annotation(ty).is_some());
        let effective = ParameterShape::record(&node, effective.as_ref());
        Self::Pattern {
            node,
            effective,
            optional_record,
            computation,
            binds_only: Default::default(),
        }
    }
}

// Pure decisions about an immutable statement. Keep bindings, captured
// environments, continuation values and type checks out of this cache.
#[derive(Clone)]
pub(super) enum LocalStep {
    Expr(Node),
    Functions(Node),
    Continue(Node, Node, Node),
    Value(Node, ValuePattern, Node),
}

#[derive(Clone)]
pub(super) enum ValuePattern {
    Check(Node),
    Bind(smol_str::SmolStr),
}

// LocalBlock.one. The caller has already identified the first child
// of the pattern. A following child would be an annotation or alias.
pub(super) fn plain_local<'a>(pattern: &Node, head: &'a Node) -> Option<&'a str> {
    #[cfg(test)]
    if local_block::OPEN.get() {
        return None;
    }
    if !has_children(pattern, [K::IdentifierPattern]) || !has_children(head, []) {
        return None;
    }
    plain_identifier(head).filter(|name| !name.starts_with('$'))
}

impl LocalStep {
    pub(super) fn read(stmt: &Node) -> Check<Self> {
        let item = single(stmt)?;
        Ok(if item.kind() != K::BindingStatement {
            Self::Expr(item)
        } else if super::super::modules::function(&item) {
            Self::Functions(item)
        } else {
            match local_binding(&item)? {
                (pat, rhs, Some(marker)) => Self::Continue(pat, rhs, marker),
                (pat, rhs, None) => Self::Value(item, ValuePattern::Check(pat), rhs),
            }
        })
    }

    // LocalBlock.one. The ordinary declaration reader consults the
    // namespace for annotations and published lambdas even when the
    // name is plain. Exclude both before replacing the header.
    fn prepare(&mut self, stmt: &Node) {
        let Self::Value(_, target, _) = self else {
            return;
        };
        let ValuePattern::Check(pat) = target else {
            return;
        };
        let Some(head) = pat.parent() else { return };
        if !has_tokens(&head, [K::MyKw, K::Equals])
            || !has_children(&head, [K::Pattern])
            || !stmt.parent().is_some_and(|block| match block.kind() {
                K::BracedStatementBlockExpression => true,
                K::IndentedStatementBlock => !block
                    .parent()
                    .is_some_and(|p| p.kind() == K::ModDeclaration),
                _ => false,
            })
        {
            return;
        }
        if let Some(id) = pat.first_child()
            && let Some(name) = plain_local(pat, &id)
        {
            #[cfg(test)]
            local_block::PREPARED.update(|n| n + 1);
            *target = ValuePattern::Bind(name.into());
        }
    }
}

// Keep the opened syntax through declaration checking. Only a local
// value has already checked the body arity while looking for a marker.
// Elsewhere the pattern and signature checks must still run first.
struct BindingSyntax<'a> {
    node: &'a Node,
    head: Node,
    pattern: Node,
    body: Node,
    rhs: Option<Node>,
}

impl<'a> BindingSyntax<'a> {
    fn read(node: &'a Node) -> Check<Self> {
        let [head, body] = children(node, [K::BindingHeader, K::BindingBody])?;
        let pattern = one(&head, K::Pattern)?;
        Ok(Self {
            node,
            head,
            pattern,
            body,
            rhs: None,
        })
    }

    fn local(node: &'a Node, pattern: Node, rhs: Node) -> Check<Self> {
        let head = pattern.parent().ok_or_else(|| unsupported(node))?;
        let body = rhs.parent().ok_or_else(|| unsupported(node))?;
        Ok(Self {
            node,
            head,
            pattern,
            body,
            rhs: Some(rhs),
        })
    }

    fn rhs(&self) -> Check<Node> {
        match &self.rhs {
            Some(rhs) => Ok(rhs.clone()),
            None => single(&self.body),
        }
    }
}

enum Rhs {
    Function(Data),
    Initializer {
        body: Node,
        result: Option<Node>,
        id: Node,
        alias: bool,
    },
}

impl Driver<'_> {
    pub(super) fn load_nondet(&mut self) -> Check<()> {
        const PATH: &str = "std::control::nondet";
        let module = self.lib.bundled(super::super::prelude::Module::Nondet)?;
        let mut items = module.children().peekable();
        while let Some(item) = items.next_if(|n| n.kind() == K::ActDeclaration) {
            self.effects
                .catalog
                .declare(&item, &self.types, self.lib.exports.acts.len(), None)?;
        }
        self.effects.catalog.publish_imports(&module, PATH);
        // A value in the bundled module can re-export a method.
        self.effects.catalog.link_methods(&self.types)?;
        for (name, owner) in super::super::modules::operation_exports(&module)? {
            let op = self
                .effects
                .catalog
                .operation(&identifier(&owner)?, &name, &owner)?
                .ok_or_else(|| unsupported(&owner))?;
            let path = identifier(&owner)?;
            self.effects.catalog.publish_operation(PATH, &name, op);
            self.bundled
                .publish(PATH, name, Data::Operation(op, path.into(), owner));
        }
        self.load_functions(
            items.filter(|n| n.kind() != K::UseDeclaration),
            PATH,
            &self.lib.schemes().nondet,
            true,
        )
    }

    // Library functions need open interfaces too. Run the same
    // dependency pass before making their schemes available to users.
    pub(super) fn load_functions(
        &mut self,
        items: impl Iterator<Item = Node>,
        path: &'static str,
        schemes: &rows::LibraryCache,
        open: bool,
    ) -> Check<()> {
        // These libraries can install declarations as well as functions.
        self.annotations.suspend();
        let mut functions = Vec::new();
        for item in items {
            if item.kind() == K::BindingStatement && super::super::modules::function(&item) {
                let (name, value) = self.binding(&mut Env::default(), &item, None)?;
                if let Some(f) = value.row_definition() {
                    functions.push(f.clone());
                }
                if exports::public(&item) {
                    self.bundled.publish(path, name.clone(), value.clone());
                    if open {
                        self.globals.insert(name, value);
                    }
                } else {
                    // Helpers resolve in their own module, even when an
                    // importing script gives a local function the same name.
                    let module = item.ancestors().last().ok_or_else(|| unsupported(&item))?;
                    self.bundled.private_function(path, module, name, value);
                }
            } else {
                self.declare(&item)?;
                if open && exports::public(&item) {
                    let mut values = Vec::new();
                    exports::snapshot(&item, &self.globals, &mut values);
                    for (name, value) in values {
                        self.bundled.publish(path, name, value);
                    }
                }
            }
        }
        self.infer_library(&functions, self.lib.standard_entry.then_some(schemes))
    }

    pub(super) fn declare(&mut self, node: &Node) -> Check<()> {
        match node.kind() {
            K::UseDeclaration => {
                let parts = super::super::declarations::glob(node)?;
                if self.lib.already_open(&parts) {
                    if Prelude::reference_module(&parts)
                        && let Some(capture) = &mut self.cps
                    {
                        capture.open_reference(node);
                    }
                    return Ok(());
                }
                if parts == "std::control::junction" {
                    self.load_junction()?;
                } else if !matches!(
                    parts.as_str(),
                    "std::control::flow"
                        | "std::text::parse"
                        | "std::control::nondet"
                        | "std::data::fold"
                        | "std::list"
                        | "std::num"
                        | "std::core::cmp"
                ) {
                    return Err(unsupported(node));
                }
            }
            K::BindingStatement => {
                let mut local = Env::default();
                self.statement(&mut local, node)?;
                self.globals.publish(local);
            }
            K::StructDeclaration | K::TypeDeclaration => {
                self.structure(node, identifier(node)?, None)?
            }
            K::CastDeclaration => {
                let header = casts::Header::read(self, node, self.link.map(|_| 0))?;
                self.install_cast(&header)?;
                header.validate(self, node)?;
            }
            _ => return Err(unsupported(node)),
        }
        Ok(())
    }

    pub(super) fn structure(
        &mut self,
        node: &Node,
        name: String,
        position: Option<usize>,
    ) -> Check<()> {
        let repr = self.structure_header(node, &name)?;
        self.structure_members(node, &repr, &name, position)
    }

    pub(super) fn structure_header(&mut self, node: &Node, name: &str) -> Check<Node> {
        let repr = if node.kind() == K::TypeDeclaration {
            let companion = node
                .children()
                .find(|n| n.kind() == K::DeclarationCompanion)
                .ok_or_else(|| unsupported(node))?;
            let block = single(&companion)?;
            let first = block
                .children()
                .find(|x| x.kind() == K::Statement)
                .ok_or_else(|| unsupported(&block))?;
            let inner = one(&first, K::StructDeclaration)?;
            if identifier(&inner)? != "self" || inner.children().any(|f| f.kind() != K::StructField)
            {
                return Err(unsupported(&inner));
            }
            inner
        } else {
            node.clone()
        };
        let shape = Rc::new(attached::Shape::read_as(self, node, &repr)?);
        if self.shapes.insert(name.to_owned(), shape.clone()).is_some() {
            return Err(error(node, Cause::Duplicate(name.to_owned())));
        }
        self.attached.register_shape(name, &shape);
        Ok(repr)
    }

    // §§4.4, 4.6. Written field types must resolve even if their
    // constructor is unused. For a parameterized structure, keep the
    // installed declaration kinds instead of reopening each field as
    // an independent signature with fresh variables.
    pub(super) fn check_structure_field_names(
        &self,
        node: &Node,
        name: &str,
        position: Option<usize>,
    ) -> Check<()> {
        let shape = self.shapes.get(name).ok_or_else(|| unsupported(node))?;
        let parameterized = shape.variables().next().is_some();
        let at = self.link.zip(position).map(|(link, i)| link.at(i));
        for (_, ty) in &shape.ordered {
            if let Some(ty) = ty {
                self.check_type_paths(at, ty)
                    .map_err(|e| self.locate(ty, e))?;
                let checked = if parameterized {
                    self.check_parameterized_field_names(ty)
                } else {
                    self.check_ordinary_signature_name(ty)
                };
                checked.map_err(|e| self.locate(ty, e))?;
                self.check_structure_field_effects(at, ty)
                    .map_err(|e| self.locate(ty, e))?;
            }
        }
        Ok(())
    }

    // §§4.6, 5.5. A written callback row denotes named families at
    // the field's declaration site even when the structure is unused.
    // The declaration fixes the number of arguments independently of
    // field-local and parent row variables and argument kind checking.
    fn check_structure_field_effects(&self, at: Option<At<'_>>, ty: &Node) -> Check<()> {
        use super::super::acts;
        use effects::Catalog;

        let catalog = &self.effects.catalog;
        for arrow in ty.descendants().filter(|n| n.kind() == K::TypeArrowTail) {
            let Some(row) = one(&arrow, K::TypeExpression)
                .ok()
                .as_ref()
                .and_then(rows::annotation)
            else {
                continue;
            };
            for entry in row.children() {
                if acts::variable(&entry).is_ok() {
                    continue;
                }
                let Ok((name, count)) = Catalog::row_name(&entry) else {
                    continue;
                };
                if name != "_" {
                    catalog.check_field_family(&entry, name, count)?;
                    // A family is looked up as an effect; the written
                    // types applied to it belong to the type namespace.
                    // Name checking must not instantiate a field-local
                    // variable or treat a row literal as a value type.
                    for arg in kinds::arguments(&entry) {
                        self.check_family_argument_names(at, &arg)?;
                    }
                }
            }
        }
        Ok(())
    }

    pub(super) fn structure_members(
        &mut self,
        node: &Node,
        repr: &Node,
        name: &str,
        position: Option<usize>,
    ) -> Check<()> {
        let shape = self
            .shapes
            .get(name)
            .ok_or_else(|| unsupported(node))?
            .clone();
        self.attached.derive(name, &shape, node)?;
        for companion in node
            .children()
            .filter(|n| n.kind() == K::DeclarationCompanion)
        {
            // Only the indented form wraps its direct derives and statements.
            let body = companion
                .children()
                .find(|n| n.kind() == K::DeclarationCompanionIndentedBody)
                .unwrap_or(companion);
            self.attached.derive(name, &shape, &body)?;
            for stmt in body.children().filter(|n| n.kind() == K::Statement) {
                let item = single(&stmt)?;
                match item.kind() {
                    K::StructDeclaration if &item == repr => {}
                    K::BindingStatement => self.method(&item, name, position)?,
                    K::ImplDeclaration => {
                        let index = self.attached.fold_bodies.len();
                        self.attached.attach(
                            name,
                            &shape,
                            &item,
                            &self.effects.catalog,
                            &|binder| {
                                self.bundled
                                    .types_at(binder, &self.types, &self.lib.exports)
                                    .argument_name(binder)
                            },
                        )?;
                        self.install_fold(index, position)?;
                    }
                    _ => return Err(unsupported(&item)),
                }
            }
        }
        Ok(())
    }

    pub(super) fn install_fold(&mut self, index: usize, position: Option<usize>) -> Check<()> {
        if let Some(body) = self.attached.fold_bodies.get_mut(index) {
            body.position = position;
            let owner = body.owner.clone();
            let binding = body.binding.clone();
            if !self.attached.ambiguous_fold(&owner) {
                self.method(&binding, &owner, position)?;
            }
        }
        Ok(())
    }

    pub(super) fn method(
        &mut self,
        binding: &Node,
        name: &str,
        position: Option<usize>,
    ) -> Check<()> {
        self.method_with_parents(binding, name, position, &[])
    }

    pub(super) fn method_with_parents(
        &mut self,
        binding: &Node,
        name: &str,
        position: Option<usize>,
        inherited: &[attached::FixedReceiver],
    ) -> Check<()> {
        let (method, def) =
            self.binding(&mut Env::at(position), binding, Some((name, inherited)))?;
        if name.is_empty() && self.attached.has(&method, binding) {
            return Err(error(binding, Cause::Ambiguous(method)));
        }
        let Data::Function(f) = def else {
            return Err(unsupported(binding));
        };
        if !self.methods.insert(name, &method, f) {
            return Err(error(binding, Cause::Duplicate(method)));
        }
        Ok(())
    }

    pub(super) fn statement(&mut self, env: &mut Env, node: &Node) -> Check<()> {
        self.statement_syntax(env, BindingSyntax::read(node)?)
    }

    fn statement_syntax(&mut self, env: &mut Env, syntax: BindingSyntax<'_>) -> Check<()> {
        let node = syntax.node;
        let pat = &syntax.pattern;
        if !super::super::modules::function(node)
            && let Some(shape) = scalar_initializer_alias(pat)
        {
            // An alias on a scalar binding uses the same initial value,
            // type view and value restriction as its ordinary spelling.
            // Declaring a sigil cell is not an irrefutable value pattern.
            if !has_tokens(&shape.head, [K::Identifier]) {
                return Err(unsupported(&shape.head));
            }
            self.binding_name(&shape.head)?;
            binders::distinct(pat)?;
            let (name, value) = self.binding_syntax(env, syntax, None)?;
            for (alias, _) in shape.aliases {
                env.insert(alias, value.clone());
            }
            if name != "_" {
                env.insert(name, value);
            }
            self.stored.bind_projections(node, env);
            return Ok(());
        }
        if self.checked_scalar_bindings.contains_key(pat)
            || pat
                .green()
                .children()
                .find_map(|c| c.into_node())
                .is_some_and(|x| {
                    x.kind() == K::ParenthesizedPattern.into()
                        || x.kind() == K::RecordPattern.into()
                        || x.kind() == K::ListPattern.into()
                })
        {
            binders::distinct(pat)?;
            // Evaluate the complete RHS in the old scope. Only defaults
            // may observe the bindings to their left within this pattern.
            let value = self.expr(env, &syntax.rhs()?)?;
            self.bind_value_pattern(env, pat, value, &syntax.body)?;
            self.stored.bind_projections(node, env);
            return Ok(());
        }
        let (name, v) = self.binding_syntax(env, syntax, None)?;
        if name != "_" {
            let v = match v {
                Data::Function(_) | Data::Handler(_, None)
                    if !env.names.is_empty() && super::super::modules::function(node) =>
                {
                    apply::Partial::capture(&v, env, &name)
                }
                v => v,
            };
            env.insert(name, v);
        }
        Ok(())
    }

    pub(super) fn binding(
        &mut self,
        env: &mut Env,
        node: &Node,
        owner: Option<(&str, &[attached::FixedReceiver])>,
    ) -> Check<(String, Data)> {
        self.binding_syntax(env, BindingSyntax::read(node)?, owner)
    }

    fn restricted_rhs(&mut self, env: &mut Env, body: &Node, result: Option<&Node>) -> Check<Data> {
        let value = self.error_constructor(env, body, result)?;
        Ok(self.restrict_binding(value, body, env))
    }

    fn binding_syntax(
        &mut self,
        env: &mut Env,
        syntax: BindingSyntax<'_>,
        owner: Option<(&str, &[attached::FixedReceiver])>,
    ) -> Check<(String, Data)> {
        let node = syntax.node;
        let (name, rhs) = self.declaration(env.position, syntax, owner)?;
        let v = match rhs {
            Rhs::Function(value) => value,
            Rhs::Initializer {
                body,
                result,
                id,
                alias,
            } => {
                let mut v = self.restricted_rhs(env, &body, result.as_ref())?;
                let arrow = !alias
                    && !name.starts_with('$')
                    && name != "_"
                    && result
                        .as_ref()
                        .is_some_and(|t| self.stored_arrow(t).is_some());
                if !arrow {
                    self.stored.bind(node, &v, &self.weak, false);
                }
                if let Some(ref t) = result {
                    if self.decisions.reference_checks.contains(t)
                        && let Some(contents) = self.local_reference_contents(t)
                    {
                        if !matches!(v, Data::Never(_)) {
                            if let Some((annotation, bases)) = contents {
                                v = v.check_reference_center(
                                    self,
                                    references::Center::FlatTuple(bases),
                                    &body,
                                    &annotation,
                                )?;
                            } else if !v.is_reference() {
                                return Err(mismatch(&body));
                            }
                        }
                    } else if arrow {
                        v = self.bind_checked_arrow(v, t, &body)?;
                        self.stored.bind(node, &v, &self.weak, true);
                    } else {
                        v = self.expect(v, t, &body)?;
                    }
                }
                // An initializer that does not return creates no location.
                // Keep its bottom value in scope while checking the suffix.
                if matches!(v, Data::Never(_)) {
                    return Ok((name, v));
                }
                if alias {
                    if !v.is_reference() {
                        return Err(mismatch(&id));
                    }
                } else if name.starts_with('$')
                    && tokens(&id).any(|t| t.kind() == K::SigilIdentifier)
                {
                    if result.is_none() && self.has_empty_column(&v) {
                        self.plan_linked_cells(
                            env.position,
                            node,
                            &id,
                            matches!(v, Data::Columns(_)),
                        );
                    }
                    v = self.cell(env, &v, &id, &body, result.as_ref())?;
                } else if let Some(ty) = result.as_ref()
                    && self.is_list_annotation(ty)
                    && identifier(ty).as_deref() != Ok("array")
                    && matches!(v, Data::Sequence(_) | Data::Columns(_))
                {
                    // A widening binding must not erase an alias's array
                    // interface. Give this name its own register only.
                    v = self.snapshot(&v, &id)?;
                    self.mark_list_view(&v);
                    self.arrays.annotation(&v, ty, &id, true);
                }
                v
            }
        };
        Ok((name, v))
    }

    // Reading a declaration must not run its initializer. Both lexical
    // scopes and the module scheduler use these exact parameter stages.
    fn declaration(
        &self,
        position: Option<usize>,
        syntax: BindingSyntax<'_>,
        owner: Option<(&str, &[attached::FixedReceiver])>,
    ) -> Check<(String, Rhs)> {
        let node = syntax.node;
        let owner_node = node.parent().and_then(|p| {
            if p.kind() == K::Statement {
                p.parent()
            } else {
                Some(p)
            }
        });
        let module_binding = position.is_some()
            && owner_node.is_some_and(|p| {
                p.kind() == K::Root
                    || (p.kind() == K::IndentedStatementBlock
                        && p.parent().is_some_and(|m| m.kind() == K::ModDeclaration))
            });
        let pattern = &syntax.pattern;
        let mut parts = pattern.children().peekable();
        let mut id = parts.next().ok_or_else(|| unsupported(pattern))?;
        let initializer_aliases = owner.is_none() && !super::super::modules::function(node);
        if initializer_aliases && let Some(shape) = scalar_initializer_alias(pattern) {
            id = shape.head;
        } else {
            // Parentheses allow keyword spellings in a function head, e.g. (mod).
            while id.kind() == K::ParenthesizedPattern && !product::comma(&id) {
                id = single(&one(&id, K::Pattern)?)?;
            }
        }
        if id.kind() != K::IdentifierPattern {
            return Err(unsupported(pattern));
        }
        let alias = references::key(&id);
        let mut name = match (alias.as_ref(), spellings(&id.green()).next()) {
            (Some(name), _) => name.clone(),
            (None, Some((K::SigilIdentifier, text))) if text.starts_with('$') => text.to_owned(),
            _ => identifier(&id)?,
        };
        let receiver = if let Some((owner, inherited)) = owner {
            let field = parts
                .next()
                .filter(|n| n.kind() == K::PatternFieldTail)
                .ok_or_else(|| unsupported(pattern))?;
            let private = tokens(&syntax.head).any(|t| t.kind() == K::MyKw);
            let scope = node
                .ancestors()
                .find(|n| matches!(n.kind(), K::DeclarationCompanion | K::ImplDeclaration));
            Some(Receiver {
                inherited: inherited.into(),
                private: scope.as_ref().filter(|_| private).cloned(),
                // §6.2. The role settles who can select the member that an
                // impl supplies, not the keyword written in the impl.
                access: match &scope {
                    Some(n) if !private && n.kind() == K::DeclarationCompanion => {
                        Access::declared(&syntax.head, &self.attached.bands)
                    }
                    _ => Access::Open,
                },
                owner: owner.into(),
                name: std::mem::replace(&mut name, identifier(&field)?),
            })
        } else {
            None
        };
        let mut params = Vec::new();
        let mut bound = std::collections::HashSet::new();
        let mut stage = std::collections::HashSet::new();
        if let Some(r) = &receiver {
            bound.insert(r.name.clone());
        }
        let mut reads = dependencies::Reads::default();
        reads.exact_words = position.is_none() && self.link.is_some();
        let mut result = None;
        let mut written_kinds = kinds::WrittenKinds::default();
        for part in parts {
            match part.kind() {
                K::PatternCallTail | K::PatternMlApplicationTail => {
                    let mut patterns = part.children().peekable();
                    if part.kind() == K::PatternCallTail && patterns.peek().is_none() {
                        params.push(Param::Unit);
                        continue;
                    }
                    // A written argument group has a single binder path.
                    // Separate stages retain lexical shadowing.
                    for pat in patterns {
                        // On a duplicate, keep the set unchanged and let
                        // the full reader diagnose the original identifier.
                        if let Some(word) = bare_parameter(&pat)
                            && (word == "_" || stage.insert(word.to_owned()))
                        {
                            params.push(Param::bare(pat));
                            continue;
                        }
                        let open = OpenParameter::read(pat.clone());
                        let shape = open.as_ref().and_then(|p| p.shape.as_ref());
                        // Single-pattern groups and annotations contribute
                        // no binders. Start at their already opened head.
                        // Keep every alias on its original binder path.
                        let binder = match shape {
                            Some(shape) if pat.kind() == K::Pattern && shape.aliases.is_empty() => {
                                &shape.head
                            }
                            _ => &pat,
                        };
                        binders::extend_with_defaults(binder, &mut stage, |rhs, earlier| {
                            reads.scan(self.link, rhs, &name, &|key| {
                                bound.contains(key) || earlier.contains(key)
                            });
                        })?;
                        if let Some(shape) = shape
                            && shape.head.kind() == K::IdentifierPattern
                            && let Some(ty) = &shape.annotation
                        {
                            self.check_signature_namespace(position, ty)?;
                            if module_binding && owner.is_none() {
                                self.check_ordinary_signature_name(ty)?;
                                written_kinds.observe(self, ty);
                            }
                        }
                        if module_binding
                            && owner.is_none()
                            && let Some(parameter) = open.as_ref()
                        {
                            for ty in self.positional_type_names(&parameter.node) {
                                self.check_ordinary_signature_name(&ty)?;
                                written_kinds.observe(self, &ty);
                            }
                        }
                        params.push(Param::from_open(open));
                    }
                    // The first stage already owns the complete set.
                    // Keep later stages separate until defaults are read.
                    if bound.is_empty() {
                        std::mem::swap(&mut bound, &mut stage);
                    } else {
                        bound.extend(stage.drain());
                    }
                }
                K::PatternAliasTail if initializer_aliases => (),
                K::PatternTypeAnnotation => {
                    let ty = one(&part, K::TypeExpression)?;
                    self.check_signature_namespace(position, &ty)?;
                    if module_binding
                        && owner.is_none()
                        && params.is_empty()
                        && receiver.is_none()
                        && ty.descendants().any(|n| n.kind() == K::TypeApplyArgument)
                    {
                        self.check_ordinary_signature_name(&ty)?;
                    }
                    result = Some(ty);
                }
                _ => return Err(unsupported(&part)),
            }
        }
        let body = syntax.rhs()?;
        let rhs = if receiver.is_some() || !params.is_empty() {
            if spellings(&id.green()).count() != 1 {
                return Err(unsupported(&id));
            }
            let mut handler = if receiver.is_none() {
                self.effects.catalog.template(
                    &params,
                    &bound,
                    &body,
                    result.as_ref(),
                    &self.types,
                )?
            } else {
                None
            };
            let local_loop = handler.as_mut().and_then(|spec| {
                spec.position = position;
                self.effects.catalog.local_loop(spec)
            });
            if let Some(queue) = local_loop.as_ref().and_then(|h| h.queue.as_ref()) {
                bound.insert(queue.function.clone());
                bound.insert(queue.state.clone());
            }
            let entry = self.library.compiled_symbol(&name, &body);
            reads.case_choices = Some(dependencies::CaseChoices::default());
            if module_binding && owner.is_none() {
                reads.inline_types = Some(Vec::new());
            }
            self.body_reads
                .read(&mut reads, self.link, &body, &name, &|key| {
                    bound.contains(key)
                });
            if reads.qualified {
                self.check_closed_module_references(position, &reads.references)?;
            }
            if let Some(types) = reads.inline_types.take() {
                for ty in types {
                    self.check_inline_annotation_name(position, &ty)?;
                }
            }
            if let Some(choices) = reads.case_choices.take() {
                for pattern in choices.patterns {
                    self.check_ordinary_choice(&pattern)?;
                }
            }
            if module_binding
                && owner.is_none()
                && let Some(result) = &result
            {
                self.check_ordinary_signature_name(result)?;
                written_kinds.observe(self, result);
            }
            written_kinds.check(self)?;
            // Qualified functions need their actual dictionary at specialization.
            // Erasing a fully annotated argument would erase the receiver too.
            let clauses: Vec<_> = body
                .children()
                .take_while(|n| n.kind() == K::WhereClause)
                .collect();
            let mut scalar_duplicate = None;
            let scheme = if receiver.is_none() && handler.is_none() && clauses.is_empty() {
                match poly::Scheme::read(&params, result.as_ref(), &self.types) {
                    Ok(scheme) => scheme.map(Rc::new),
                    Err(e) => {
                        let Cause::Duplicate(name) = &e.cause else {
                            return Err(e);
                        };
                        let linked_declaration = self
                            .link
                            .zip(position)
                            .is_some_and(|(link, i)| !link.flat && link.at(i).is_declaration(node));
                        let root_declaration = || {
                            node.ancestors()
                                .skip(1)
                                .find(|n| {
                                    matches!(
                                        n.kind(),
                                        K::Root
                                            | K::ModDeclaration
                                            | K::BracedStatementBlockExpression
                                            | K::IndentedStatementBlock
                                            | K::YmDoc
                                            | K::DeclarationCompanion
                                    )
                                })
                                .is_some_and(|n| n.kind() == K::Root)
                        };
                        if position.is_none()
                            || reads.recursive
                            || !result.as_ref().is_some_and(primitive_scalar_annotation)
                            // Local declarations can inherit a position,
                            // but are not the linked item at that position.
                            || !(linked_declaration || root_declaration())
                        {
                            return Err(e);
                        }
                        // Concrete scalar signatures have no erased variable.
                        // Let the actual SCC and ordinary result check decide.
                        let mut duplicate_site = None;
                        for param in &params {
                            let Some((pattern, true)) = param.scalar_stage() else {
                                return Err(e);
                            };
                            let Some(site) = pattern.first_child() else {
                                return Err(e);
                            };
                            if error(&site, Cause::Duplicate(name.clone())).range == e.range {
                                duplicate_site = Some(site);
                            }
                        }
                        let Some(site) = duplicate_site else {
                            return Err(e);
                        };
                        scalar_duplicate = Some((site, name.clone()));
                        None
                    }
                }
            } else {
                None
            };
            let definition = Rc::new(Definition {
                local_loop,
                module_binding,
                inferred: Default::default(),
                lifted: Default::default(),
                scheme,
                scalar_duplicate,
                recursive: std::cell::Cell::new(reads.recursive),
                references: reads.references.into(),
                has_qualified_reads: reads.qualified,
                position,
                entry,
                params: params.into(),
                clauses,
                body,
                receiver,
                result,
            });
            Rhs::Function(if let Some(mut spec) = handler {
                spec.definition = Some(definition);
                Data::Handler(Rc::new(spec), None)
            } else {
                Data::Function(definition)
            })
        } else {
            // A direct module lambda is a published function value even
            // though the declaration has no syntactic argument stages.
            if module_binding && let Some(lambda) = direct_lambda(&body) {
                for parameter in lambda::parameters(&lambda) {
                    if let lambda::Parameter::Pattern(pat) = parameter
                        && let Some(node) = parameter_pattern(pat)
                    {
                        if let Ok([_, annotation]) =
                            children(&node, [K::IdentifierPattern, K::PatternTypeAnnotation])
                        {
                            let ty = one(&annotation, K::TypeExpression)?;
                            self.check_ordinary_signature_name(&ty)?;
                            written_kinds.observe(self, &ty);
                        } else {
                            for ty in self.positional_type_names(&node) {
                                self.check_ordinary_signature_name(&ty)?;
                                written_kinds.observe(self, &ty);
                            }
                        }
                    }
                }
                written_kinds.check(self)?;
                reads.case_choices = Some(dependencies::CaseChoices::default());
                if owner.is_none() {
                    reads.inline_types = Some(Vec::new());
                }
                self.body_reads
                    .read(&mut reads, self.link, &lambda, &name, &|_| false);
                if let Some(types) = reads.inline_types.take() {
                    for ty in types {
                        self.check_inline_annotation_name(position, &ty)?;
                    }
                }
                if let Some(choices) = reads.case_choices.take() {
                    for pattern in choices.patterns {
                        self.check_ordinary_choice(&pattern)?;
                    }
                }
            }
            Rhs::Initializer {
                body,
                result,
                id,
                alias: alias.is_some(),
            }
        };
        Ok((name, rhs))
    }

    pub(super) fn call_body(&mut self, local: &mut Env, body: &Node) -> Check<Data> {
        self.with_call(body, |d| d.expr(local, body))
    }

    pub(super) fn with_call(
        &mut self,
        body: &Node,
        run: impl FnOnce(&mut Self) -> Check<Data>,
    ) -> Check<Data> {
        if self.depth >= CALL_LIMIT {
            return Err(unsupported(body));
        }
        self.depth += 1;
        let result = run(self);
        self.depth -= 1;
        result
    }

    pub(super) fn block(&mut self, env: Env, site: &Node) -> Check<Data> {
        let mut start = site.first_child();
        if start.as_ref().is_some_and(|n| n.kind() == K::WhereClause) {
            if !site.parent().and_then(|n| n.parent()).is_some_and(|n| {
                n.kind() == K::BindingStatement && super::super::modules::function(&n)
            }) {
                return Err(unsupported(site));
            }
            start = site.children().find(|n| n.kind() != K::WhereClause);
        }
        self.statements(env, start)
    }

    // A continuation stores the cursor just before the suffix. All
    // invocations share the syntax, and each gets its own lexical frame.
    pub(super) fn statements(&mut self, local: Env, next: Option<Node>) -> Check<Data> {
        let outer = std::mem::take(&mut self.region);
        let result = self.sequence(local, next);
        self.region = outer;
        result
    }

    fn sequence(&mut self, mut local: Env, mut next: Option<Node>) -> Check<Data> {
        let mut value = Data::unit();
        while let Some(stmt) = next {
            next = stmt.next_sibling();
            if stmt.kind() == K::BlockStatementSeparator {
                continue;
            }
            value = match self.local_step(&stmt)? {
                LocalStep::Functions(item) => {
                    let group = self.local_functions(local.position, &item)?;
                    next = group.after.clone();
                    group.install(&mut local);
                    Data::unit()
                }
                LocalStep::Continue(pat, rhs, marker) => {
                    local.install_continuation(marker, pat, stmt);
                    return self.expr(&mut local, &rhs);
                }
                LocalStep::Value(item, ValuePattern::Bind(name), rhs) => {
                    #[cfg(test)]
                    local_block::INITIALIZED.update(|n| n + 1);
                    let v = self.restricted_rhs(&mut local, &rhs, None)?;
                    self.stored.bind(&item, &v, &self.weak, false);
                    if name != "_" {
                        local.names.insert(name, v);
                    }
                    Data::unit()
                }
                LocalStep::Value(item, ValuePattern::Check(pat), rhs) => {
                    self.statement_syntax(&mut local, BindingSyntax::local(&item, pat, rhs)?)?;
                    Data::unit()
                }
                LocalStep::Expr(item) => self.expr(&mut local, &item)?,
            };
        }
        Ok(value)
    }

    fn local_step(&mut self, stmt: &Node) -> Check<LocalStep> {
        if self.depth == 0 {
            return LocalStep::read(stmt);
        }
        if let Some(step) = self.statements.get(stmt) {
            return Ok(step.clone());
        }
        let mut step = LocalStep::read(stmt)?;
        step.prepare(stmt);
        self.statements.insert(stmt.clone(), step.clone());
        Ok(step)
    }

    fn local_functions(&self, position: Option<usize>, item: &Node) -> Check<Rc<Group>> {
        if let Some(group) = self.decisions.local_groups.get(item) {
            return Ok(group.clone());
        }
        let group = Group::read(self, position, item)?;
        // An unsupported enclosing graph has no checked local scheme.
        // Never erase an unchecked preamble.
        if let Some(clause) = group
            .functions
            .iter()
            .find_map(|(_, v)| v.row_definition()?.clauses.first())
        {
            return Err(unsupported(clause));
        }
        Ok(group)
    }
}

impl Env {
    fn install_continuation(&mut self, marker: Node, pat: Node, stmt: Node) {
        let k = Data::Continuation(Rc::new(self.clone()), pat, stmt);
        self.marker = Some((marker, k));
    }
}

// Both callers have already separated out function declarations.
// Keep the ordinary binding available after testing for §3c.7.
pub(super) fn local_binding(item: &Node) -> Check<(Node, Node, Option<Node>)> {
    debug_assert!(!super::super::modules::function(item));
    fn marker(node: Node) -> Option<Node> {
        match node.kind() {
            K::IdentifierExpression if tokens(&node).next().is_some_and(|t| t.text() == "do") => {
                Some(node)
            }
            K::OperatorChain
            | K::ParenthesizedExpression
            | K::CallTail
            | K::MlArgument
            | K::ColonApplicationTail => node.children().find_map(marker),
            _ => None,
        }
    }
    let syntax = BindingSyntax::read(item)?;
    let rhs = syntax.rhs()?;
    let pat = syntax.pattern;
    if !may_contain_marker(&rhs.green()) {
        return Ok((pat, rhs, None));
    }
    let mark = rhs
        .children()
        .filter(|n| {
            matches!(
                n.kind(),
                K::MlArgument | K::CallTail | K::ColonApplicationTail | K::ParenthesizedExpression
            )
        })
        .find_map(marker)
        .or_else(|| list_argument_marker(&rhs));
    if mark.is_some() {
        binders::distinct(&pat)?;
    }
    Ok((pat, rhs, mark))
}

// Both lookups require a literal token "do". Check the immutable
// children once, without opening a cursor for every argument twice.
// Nested bindings have their own RHS. Stop at those boundaries so
// nested blocks do not repeatedly scan each other's statements.
fn may_contain_marker(rhs: &rowan::GreenNodeData) -> bool {
    use rowan::NodeOrToken;
    let mut stack = smallvec::SmallVec::<[rowan::Children<'_>; 8]>::new();
    stack.push(rhs.children());
    while let Some(iter) = stack.last_mut() {
        match iter.next() {
            Some(NodeOrToken::Token(t)) if t.text() == "do" => return true,
            Some(NodeOrToken::Node(n)) if n.kind() != K::BindingStatement.into() => {
                stack.push(n.children());
            }
            Some(_) => {}
            None => {
                stack.pop();
            }
        }
    }
    false
}

// Preserve established call-spine lookup. In ordinary list elements, only a
// complete actual argument can be the marker, and only if there is one such
// site. A list element, call head, or named key is not an actual argument.
fn list_argument_marker(rhs: &Node) -> Option<Node> {
    fn visit(node: Node, in_list: bool, actual: bool, found: &mut Option<Node>) -> bool {
        match node.kind() {
            K::IdentifierExpression if in_list && actual => {
                let is_do = {
                    let mut name = tokens(&node);
                    name.next().is_some_and(|t| t.text() == "do") && name.next().is_none()
                };
                if !is_do {
                    return true;
                }
                if found.is_some() {
                    return false;
                }
                *found = Some(node);
                true
            }
            K::OperatorChain | K::ParenthesizedExpression => {
                // Only a transparent singleton may preserve argument position.
                let grouped =
                    node.kind() == K::OperatorChain || has_tokens(&node, [K::LParen, K::RParen]);
                let mut parts = node.children().peekable();
                let Some(first) = parts.next() else {
                    return true;
                };
                let actual = actual && grouped && parts.peek().is_none();
                visit(first, in_list, actual, found)
                    && parts.all(|part| visit(part, in_list, false, found))
            }
            K::CallTail => node.children().all(|arg| {
                if let Some((_, assign)) = apply::named_parts(&arg) {
                    one(&assign, K::OperatorChain).is_ok_and(|rhs| visit(rhs, in_list, true, found))
                } else {
                    visit(arg, in_list, true, found)
                }
            }),
            K::MlArgument | K::ColonApplicationTail => {
                single(&node).is_ok_and(|arg| visit(arg, in_list, true, found))
            }
            K::ListExpression => node.children().all(|item| visit(item, true, false, found)),
            // Blocks and lambdas have their own scope. Do not descend through
            // them, a field/path, or a list spread while looking for this site.
            _ => true,
        }
    }

    let mut found = None;
    if visit(rhs.clone(), false, false, &mut found) {
        found
    } else {
        None
    }
}
