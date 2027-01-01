//! §§2.1–4. All declarations in a linked stream have immutable keys.
//! Install function headers and simple literal bindings together, so
//! intervening initializers do not split a recursive component. Computed
//! bindings and observations still run in the original evaluation order.
use super::super::{children, expressions::strip, modules};
use super::*;

// A chain with multiple parts survives strip intact and forward rejects
// it, including prefix operators. Only a bare binder can bypass all
// header checks here (no alias diagnostics or mutable layout hint).
fn computed_initializer(item: &Node) -> bool {
    let std::borrow::Cow::Borrowed(green) = item.green() else {
        return false;
    };
    let mut parts = green.children().filter_map(rowan::NodeOrToken::into_node);
    let (Some(header), Some(body), None) = (parts.next(), parts.next(), parts.next()) else {
        return false;
    };
    header.kind() == K::BindingHeader.into()
        && body.kind() == K::BindingBody.into()
        && bindings::single_child(body).is_some_and(|rhs| {
            rhs.kind() == K::OperatorChain.into()
                && rhs
                    .children()
                    .filter_map(rowan::NodeOrToken::into_node)
                    .nth(1)
                    .is_some()
        })
        && bindings::single_child(header)
            .and_then(bindings::bare_pattern)
            .is_some()
}

type Names = smallvec::SmallVec<[String; 1]>;
type Published<'a> = smallvec::SmallVec<[(String, std::borrow::Cow<'a, str>); 1]>;
// A verified insertion only needs an ordinary header for the new
// statement. Retained declarations already have slots in Deferred.
pub(super) struct Headers<'a> {
    start: usize,
    entries: Vec<Option<(Published<'a>, Data)>>,
}

// The closed product's visible members are all value positions. A
// spread/tail needs the record reader; an earlier required field hides
// later occurrences of that field (§4.3).
fn written_product_members(ty: &Node) -> Option<smallvec::SmallVec<[Node; 4]>> {
    if !has_tokens(ty, []) {
        return None;
    }
    if let Ok(group) = one(ty, K::ParenthesizedTypeGroup) {
        return Some(
            group
                .children()
                .filter(|n| n.kind() == K::TypeExpression)
                .collect(),
        );
    }
    let record = one(ty, K::NamedRecordType).ok()?;
    let mut members = smallvec::SmallVec::new();
    if record
        .children()
        .any(|n| n.kind() == K::RecordTypeSpreadItem)
    {
        return Some(members);
    }
    let mut required = rustc_hash::FxHashSet::default();
    for field in record.children().filter(|n| n.kind() == K::TypeRecordField) {
        let Ok((name, optional)) = product::field_name(&field) else {
            continue;
        };
        if required.contains(&name) {
            continue;
        }
        if !optional {
            required.insert(name);
        }
        if let Ok(member) = one(&field, K::TypeExpression) {
            members.push(member);
        }
    }
    Some(members)
}

impl<'a> Headers<'a> {
    pub(super) fn take(&mut self, i: usize) -> Option<(Published<'a>, Data)> {
        self.entries.get_mut(i.checked_sub(self.start)?)?.take()
    }

    pub(super) fn definitions(&self) -> impl Iterator<Item = &Rc<bindings::Definition>> {
        self.entries
            .iter()
            .flatten()
            .filter_map(|(_, value)| value.row_definition())
    }
}

// Expression and operation patterns use distinct path-tail nodes.
// Split both at the final member, preserving the full companion path.
pub(super) fn member(
    mut owner: String,
    mut leaf: Node,
    tails: impl Iterator<Item = Node>,
) -> Check<(String, Node)> {
    for tail in tails {
        owner.push_str("::");
        owner.push_str(&identifier(&leaf)?);
        leaf = tail;
    }
    // The standard enum companions have one identity under both their
    // original definition path and the prelude re-export (§8.5).
    match owner.as_str() {
        "std::data::opt::opt" => owner = "opt".into(),
        "std::data::result::result" => owner = "result".into(),
        _ => (),
    }
    Ok((owner, leaf))
}

// Inspect the written path without allocating owned identifiers or
// creating a cursor for each part. Only the path itself is compared
// here when a caller will process the type arguments separately.
pub(super) fn standard_type_path<const N: usize>(
    lib: &Prelude,
    link: Option<&modules::Link>,
    ty: &Node,
    path: [&str; N],
    applied: bool,
) -> bool {
    let green = ty.green();
    if !lib.standard_entry
        || identifier_token(&green, ty.kind()) != Some("std")
        || link.is_some_and(|l| l.shadows_standard_type(ty))
    {
        return false;
    }
    let mut parts = green
        .children()
        .filter_map(rowan::NodeOrToken::into_node)
        .peekable();
    parts.next_if(|part| part.kind() == K::BracketRow.into());
    path.into_iter().all(|word| {
        parts.next().is_some_and(|part| {
            part.kind() == K::TypePathTail.into()
                && identifier_token(part, K::TypePathTail) == Some(word)
        })
    }) && parts
        .next()
        .is_none_or(|part| applied && part.kind() != K::TypePathTail.into())
}

impl<'link> Driver<'link> {
    pub(super) fn closed_enum_annotation(&self, ty: &Node) -> Option<usize> {
        if ty.children().any(|tail| tail.kind() != K::TypePathTail) {
            return None;
        }
        let (owner, _) = self.annotated_enum(ty)?;
        (self.types.layout(owner).0 == 0).then_some(owner)
    }

    // The enum that the head of a written type names, and the number of
    // nodes that its path takes.
    pub(super) fn annotated_enum(&self, ty: &Node) -> Option<(usize, usize)> {
        let mut name = identifier_text(ty).ok()?;
        let mut length = 0;
        for tail in ty.children().filter(|n| n.kind() == K::TypePathTail) {
            let path = name.to_mut();
            path.push_str("::");
            path.push_str(&identifier_text(&tail).ok()?);
            length += 1;
        }
        if let Some(owner) = self.types_at(ty).owner(&name) {
            Some((owner, length))
        } else if length != 0 {
            self.qualified_result_annotation(ty)
        } else {
            None
        }
    }

    // The ordinary unary enum's value parameter is a named header
    // binder. Resolve its declaration before connecting the payload.
    // Product variants and prelude error/option families have separate
    // annotation contracts.
    pub(super) fn open_enum_parameter(&self, ty: &Node) -> Option<(usize, String)> {
        let (owner, length) = self.annotated_enum(ty)?;
        if self.lib.exports.enums().contains(&owner)
            || self.types.product_patterns(owner)
            || self.types.layout(owner).0 != 1
        {
            return None;
        }
        let mut parts = ty.children().peekable();
        parts.next_if(|part| part.kind() == K::BracketRow);
        for _ in 0..length {
            if parts.next()?.kind() != K::TypePathTail {
                return None;
            }
        }
        let arg = parts.next()?;
        if arg.kind() != K::TypeApplyArgument || parts.next().is_some() {
            return None;
        }
        let item = one(&arg, K::TypeExpression).ok()?;
        // Parentheses around the binder are transparent; a tuple or a
        // computation row is not a named value parameter.
        let item = product::transparent_type_group(&item, false).unwrap_or(item);
        Some((owner, product::parameter_variable(&item)?))
    }

    // Runtime validation of an already checked ordinary function header.
    // Keep the original inner syntax node (and hence its lexical scope).
    // Only a transparent, row-free group naming the same direct enum may
    // take this route; aliases, products and tuple groups keep their own.
    pub(super) fn checked_enum_header_type(&self, ty: &Node) -> Option<Node> {
        if self.open_enum_parameter(ty).is_some() {
            return Some(ty.clone());
        }
        let inner = product::transparent_type_group(ty, false)?;
        let (owner, _) = self.open_enum_parameter(&inner)?;
        (kinds::direct_enum_owner(self, &inner) == Some(owner)).then_some(inner)
    }

    // The prelude re-exports std::io's net module. An explicit local
    // declaration takes precedence over this short namespace.
    pub(super) fn qualified(&self, path: &str, name: &str, site: &Node) -> Option<&Data> {
        let catalog = &self.effects.catalog;
        let owner = if path == "net"
            && self.types_at(site).owner(path).is_none()
            && catalog
                .family(path, site)
                .is_some_and(|id| Some(id) == catalog.family("std::io::net::net", site))
        {
            "std::io::net"
        } else {
            path
        };
        self.bundled.qualified(owner, name)
    }

    pub(super) fn implicit_namespace(&self, name: &str, site: &Node) -> bool {
        self.effects.catalog.family(name, site).is_some()
            || self.types_at(site).declared_type(name)
            || self.attached.results.has_owner(name)
    }

    // §4.6. A transparent type name supplies no value namespace.
    // Only ask at failed regular member lookup; an independent module,
    // role, constructor, host namespace or prelude act can share its name.
    pub(super) fn alias_only_qualifier(&self, owner: &str, site: &Node) -> Option<Diagnostic> {
        if owner.contains("::")
            || matches!(owner, "builtin" | "std" | "result" | "net")
            || self.implicit_namespace(owner, site)
            || self.attached.names_role(owner)
            || self.lib.exports.acts.contains_key(owner)
            || !self.types_at(site).aliases.contains_at(site, owner)
        {
            return None;
        }
        Some(error(site, Cause::Unknown(owner.to_owned())))
    }

    // A module may shadow an implicit path. Otherwise let constructors,
    // host operations and effects keep their ordinary path resolution.
    pub(super) fn module_path(
        &self,
        position: Option<usize>,
        name: &str,
        site: &Node,
    ) -> Option<modules::PathScope<'_>> {
        let link = self.link?;
        if link.flat {
            return None;
        }
        let at = link.path_scope(position, site)?;
        if name == "builtin" {
            return None;
        }
        if !at.has_module(name) {
            if name == "std" {
                return at.has_program(site).then_some(at);
            }
            if self.implicit_namespace(name, site) {
                return None;
            }
        }
        Some(at)
    }

    // A module merges with the companion of the declaration of its name.
    // A path can end in a constructor or an operation of a declaration
    // that a module exports.
    fn companion_member(&self, name: &str, head: &Node, tails: &[Node]) -> Check<bool> {
        let Some((first, rest)) = tails.split_first() else {
            return Ok(false);
        };
        let (owner, _) = member(name.to_owned(), first.clone(), rest.iter().cloned())?;
        Ok(self.types_at(head).family(&owner, head)?.is_some()
            || self.effects.catalog.names_effect(&owner, head))
    }

    pub(super) fn linked_path_key(
        &self,
        position: Option<usize>,
        name: &str,
        head: &Node,
        tails: &[Node],
    ) -> Check<Option<String>> {
        if let Some(at) = self.module_path(position, name, head) {
            let key = at.path(head, tails);
            if key.is_err() && self.companion_member(name, head, tails)? {
                return Ok(None);
            }
            return key.map(Some);
        }
        match self.link {
            Some(link) if position.is_none() => link.header_reference_key(head, name, tails),
            _ => Ok(None),
        }
    }

    // Optional inference can leave a known type form untranslated;
    // it cannot make a missing lexical name valid in a signature.
    pub(super) fn check_signature_namespace(
        &self,
        position: Option<usize>,
        ty: &Node,
    ) -> Check<()> {
        let Some(at) = self.link.zip(position).map(|(link, i)| link.at(i)) else {
            return Ok(());
        };
        self.check_type_paths(Some(at), ty)
    }

    // A struct in a flat file has no statement position and no lexical
    // modules. Its qualified types must still resolve their namespace.
    pub(super) fn check_type_paths(&self, at: Option<modules::At<'_>>, ty: &Node) -> Check<()> {
        self.check_type_paths_outside(at, ty, false, |k| k == K::BracketRow)
    }

    // A family can take a literal row as an argument. Its effect
    // names do not designate types, even if their syntax is qualified.
    pub(super) fn check_family_argument_names(
        &self,
        at: Option<modules::At<'_>>,
        ty: &Node,
    ) -> Check<()> {
        self.check_type_paths_outside(at, ty, true, |k| {
            matches!(k, K::BracketRow | K::EffectRowType)
        })?;
        self.check_parameterized_field_names(ty)
    }

    fn check_type_paths_outside(
        &self,
        at: Option<modules::At<'_>>,
        ty: &Node,
        check_origin: bool,
        skip_row: impl Fn(K) -> bool,
    ) -> Check<()> {
        let mut walk = ty.preorder();
        while let Some(event) = walk.next() {
            let rowan::WalkEvent::Enter(ty) = event else {
                continue;
            };
            if skip_row(ty.kind()) {
                // Effect names have their own resolver, even when the
                // grammar represents a row entry as a type expression.
                walk.skip_subtree();
                continue;
            }
            if ty.kind() != K::TypeExpression {
                continue;
            }
            self.check_signature_path_head(|name| at.is_some_and(|at| at.has_module(name)), &ty)?;
            if check_origin && let Some(at) = at {
                at.check_written_type_origin(&ty)?;
            }
        }
        Ok(())
    }

    // §2.1, §4.2. A written type names a declaration, whether or not the
    // program ever uses the parameter, field or constructor that holds it.
    // Resolve the namespace of a path from the module of the written site.
    // The names of an effect row have their own resolver.
    pub(super) fn check_written_type_names(&self, sites: &[Node]) -> Check<()> {
        let Some(link) = self.link else {
            return Ok(());
        };
        // All queued sites have the same file root. Keep the actual
        // lexical lookup on each path, including in inline modules.
        if sites
            .first()
            .is_none_or(|site| link.source_of(site).is_none())
        {
            return Ok(());
        }
        for tail in sites {
            // Only member types were queued. Ordinary functions check
            // their bare names with their own signatures.
            if tail.kind() == K::TypeExpression {
                self.check_signature_head_name(tail, true)
                    .map_err(|e| self.locate(tail, e))?;
                continue;
            }
            let Some(ty) = tail.parent().filter(|n| n.kind() == K::TypeExpression) else {
                continue;
            };
            if tail
                .prev_sibling()
                .is_some_and(|n| n.kind() == K::TypePathTail)
                || ty.parent().is_some_and(|n| n.kind() == K::EffectRowType)
            {
                continue;
            }
            let Some(has_module) = link.visible_modules_at(&ty) else {
                continue;
            };
            self.check_signature_path_head(has_module, &ty)
                .map_err(|e| self.locate(&ty, e))?;
        }
        Ok(())
    }

    // Reuse the existing namespace and complete-export checks at just
    // one written type head, without entering arbitrary arguments.
    fn check_signature_path_head(&self, has_module: impl Fn(&str) -> bool, ty: &Node) -> Check<()> {
        let mut children = ty.children().peekable();
        children.next_if(|node| node.kind() == K::BracketRow);
        if !children
            .peek()
            .is_some_and(|node| node.kind() == K::TypePathTail)
        {
            return Ok(());
        }
        let name = identifier(ty)?;
        if name == "std" && !has_module(&name) {
            let path: Vec<_> = children
                .take_while(|node| node.kind() == K::TypePathTail)
                .collect();
            if let Some((leaf, modules)) = path.split_last()
                && let Ok(leaf_name) = identifier(leaf)
                && let Ok(modules) = modules
                    .iter()
                    .map(identifier)
                    .collect::<Result<Vec<_>, _>>()
            {
                let owner = format!("std::{}", modules.join("::"));
                let exported = if owner == "std::control::var" {
                    self.lib.control_var_export(&leaf_name)
                } else {
                    self.lib.direct_module_type_export(&owner, &leaf_name)
                };
                if exported == Some(false) {
                    return Err(error(leaf, Cause::Unknown(leaf_name)));
                }
                if self.lib.standard_entry {
                    let path = if modules.is_empty() {
                        format!("std::{leaf_name}")
                    } else {
                        owner
                    };
                    if !super::super::Prelude::names_library_module(&path) {
                        return Err(error(ty, Cause::Unknown(path)));
                    }
                }
            }
        }
        if !matches!(name.as_str(), "std" | "builtin")
            && !has_module(&name)
            && !self.implicit_namespace(&name, ty)
        {
            return Err(error(ty, Cause::Unknown(name)));
        }
        Ok(())
    }

    // §4.2. Inline ascriptions resolve the written name even if inference
    // never demands the enclosing body. Do not infer new applications,
    // rows, or conversions; leave them to their existing elaborators.
    pub(super) fn check_inline_annotation_name(
        &self,
        position: Option<usize>,
        ty: &Node,
    ) -> Check<()> {
        self.check_inline_value_names(position, ty, true)
    }

    fn check_inline_value_names(
        &self,
        position: Option<usize>,
        ty: &Node,
        existing_arity: bool,
    ) -> Check<()> {
        let mut item = product::transparent_type_group(ty, false).unwrap_or_else(|| ty.clone());
        loop {
            // A directly written product can have written value names
            // even when the body is never demanded. Keep source order and
            // do not turn a grouped type or a record tail into a field.
            if let Some(members) = written_product_members(&item) {
                for member in members {
                    self.check_inline_value_names(position, &member, false)?;
                }
                return Ok(());
            }
            // This preflight only enters unambiguous value applications.
            // Rows, arrows, aliases, arbitrary constructor arguments and
            // call-tail syntax keep their existing elaboration paths.
            if item
                .children()
                .any(|part| !matches!(part.kind(), K::TypePathTail | K::TypeApplyArgument))
            {
                return Ok(());
            }
            let applied = item
                .children()
                .any(|part| part.kind() == K::TypeApplyArgument);
            if applied || !existing_arity {
                // Check the written qualified head without entering arbitrary
                // arguments. Visible product leaves also require name resolution.
                if let Some(at) = self.link.zip(position).map(|(link, i)| link.at(i)) {
                    self.check_signature_path_head(|name| at.has_module(name), &item)
                        .map_err(|e| self.locate(&item, e))?;
                }
            } else {
                // Preserve the ordinary unapplied root namespace diagnostic.
                self.check_signature_namespace(position, &item)
                    .map_err(|e| self.locate(&item, e))?;
            }
            self.check_signature_head_name(&item, true)
                .map_err(|e| self.locate(&item, e))?;
            let list = kinds::standard_list_head(self, &item);
            let scalar = applied
                && !item.children().any(|part| part.kind() == K::TypePathTail)
                && identifier(&item).is_ok_and(|name| {
                    let scope = self.types_at(&item);
                    !scope.declared_type(&name)
                        && self.declared_structure(&item).is_none()
                        && scope
                            .aliases
                            .scalar_endpoint_at(&item, &name)
                            .is_ok_and(|resolved| resolved.is_some())
                })
                && matches!(
                    kinds::Constructor::at(self, &item),
                    Some(kinds::Constructor::Scalar(_))
                );
            if existing_arity && (list || scalar) {
                kinds::check_value_arity(self, &item).map_err(|e| self.locate(&item, e))?;
            }
            if !list || !applied {
                if applied {
                    self.check_direct_value_names(
                        &item,
                        self.link.zip(position).map(|(link, i)| link.at(i)),
                    )?;
                }
                return Ok(());
            }
            let Ok(argument) = self.annotation_list_argument(&item) else {
                return Ok(());
            };
            let Ok(element) = one(&argument, K::TypeExpression) else {
                return Ok(());
            };
            item = product::transparent_type_group(&element, false).unwrap_or(element);
        }
    }

    // §4.1: list and array arguments are ordinary type expressions.
    // Walk the same applications as element inference, retaining the
    // written node (and its lexical scope) even through parentheses.
    pub(super) fn check_ordinary_signature_name(&self, ty: &Node) -> Check<()> {
        self.check_ordinary_signature_names(std::iter::once(ty), true)?;
        kinds::check_application(self, ty)
    }

    // Generic declarations already own their parameter kinds. Reuse the
    // written-name walk at the field's original lexical site, but leave
    // kind and arity diagnostics to the declaration's existing checker.
    pub(super) fn check_parameterized_field_names(&self, ty: &Node) -> Check<()> {
        self.walk_ordinary_signature_name(ty, &mut None, true, true, false)
    }

    // Check the written names across an entire payload before issuing a
    // new arity diagnostic. Keep the first arity site, but preserve an
    // existing name-resolution error even in a later product component.
    pub(super) fn check_ordinary_signature_names<'a>(
        &self,
        types: impl IntoIterator<Item = &'a Node>,
        root_is_value: bool,
    ) -> Check<()> {
        let mut arity = None;
        for ty in types {
            self.walk_ordinary_signature_name(ty, &mut arity, root_is_value, true, false)
                .map_err(|e| self.locate(ty, e))?;
        }
        arity.map_or(Ok(()), Err)
    }

    fn walk_ordinary_signature_name(
        &self,
        ty: &Node,
        arity: &mut Option<Diagnostic>,
        mut value_site: bool,
        applied_visible: bool,
        argument_scope: bool,
    ) -> Check<()> {
        let mut item = product::transparent_type_group(ty, false).unwrap_or_else(|| ty.clone());
        loop {
            // Test only unambiguous value positions: a signature, an
            // arrow endpoint, a product field, or the element of a list.
            // The argument of an arbitrary constructor may itself be a
            // constructor prefix and is not a value site here.
            if value_site
                && arity.is_none()
                && let Err(e) = kinds::check_value_arity(self, &item)
            {
                *arity = Some(self.locate(&item, e));
            }
            // A declared nominal layout can shadow the spelling list.
            // Check its direct witnesses before the older list walk
            // descends past this application.
            if value_site && applied_visible {
                self.check_direct_value_names(&item, None)?;
            }
            if !lists::list_head(self.lib, self.link, &item, true) {
                break;
            }
            let Ok(argument) = self.annotation_list_argument(&item) else {
                break;
            };
            let Ok(element) = one(&argument, K::TypeExpression) else {
                return Ok(());
            };
            value_site = kinds::standard_list_head(self, &item);
            item = product::transparent_type_group(&element, false).unwrap_or(element);
        }
        self.check_signature_head_name(&item, applied_visible && (value_site || argument_scope))?;
        // A constructor argument can itself be a constructor. Resolve its
        // names without imposing the kind Type on its root.
        if applied_visible {
            for arg in kinds::arguments(&item) {
                self.walk_ordinary_signature_name(&arg, &mut None, false, true, true)?;
            }
        }
        if let Some(tags) = symbols::annotation(&item) {
            for tag in tags.children() {
                if let Some(payload) = symbols::payload(&tag)? {
                    self.walk_ordinary_signature_name(
                        &payload,
                        arity,
                        true,
                        applied_visible,
                        argument_scope,
                    )?;
                    // An uncalled body can fall outside graph extraction.
                    // Resolve a tagged callback's written family names at
                    // the declaration, just like its value endpoints.
                    if let Some(arrow) = payload
                        .last_child()
                        .filter(|n| n.kind() == K::TypeArrowTail)
                        && let Some(row) = rows::annotation(&one(&arrow, K::TypeExpression)?)
                        && !effects::Catalog::row_parameter(&row)
                    {
                        self.effects.catalog.permission(&row)?;
                    }
                }
            }
            return Ok(());
        }
        let arrow = item.last_child().filter(|n| n.kind() == K::TypeArrowTail);
        if item.first_child().is_some() {
            // An arrow's input occupies its original node with the arrow
            // tail attached. A compound endpoint may be unsupported by
            // inference, but its written value names must still exist.
            // Check product components even outside an arrow: a tag in
            // a record must not hide an unknown payload type.
            // Do not enter effect rows or labels.
            let mut parts = item.children().peekable();
            parts.next_if(|n| n.kind() == K::BracketRow);
            if arrow.is_some() && self.is_list_annotation(&item) {
                // As with annotation_list_argument, require exactly one
                // element; here the input also has a final arrow tail.
                while parts.next_if(|n| n.kind() == K::TypePathTail).is_some() {}
                if let Some(arg) = parts.next().filter(|n| n.kind() == K::TypeApplyArgument)
                    && parts.next() == arrow
                    && parts.next().is_none()
                    && let Ok(element) = one(&arg, K::TypeExpression)
                {
                    self.walk_ordinary_signature_name(
                        &element,
                        arity,
                        kinds::standard_list_head(self, &item),
                        applied_visible,
                        argument_scope,
                    )?;
                }
            } else if tokens(&item).next().is_none()
                && let Some(shape) = parts.next()
                && parts.next() == arrow
                && parts.next().is_none()
            {
                match shape.kind() {
                    K::ParenthesizedTypeGroup => {
                        for ty in shape.children().filter(|n| n.kind() == K::TypeExpression) {
                            self.walk_ordinary_signature_name(
                                &ty,
                                arity,
                                true,
                                applied_visible,
                                argument_scope,
                            )?;
                        }
                    }
                    K::NamedRecordType => {
                        let mut required = rustc_hash::FxHashSet::default();
                        for field in shape.children().filter(|n| n.kind() == K::TypeRecordField) {
                            if let Ok(ty) = one(&field, K::TypeExpression) {
                                // §4.3: a later hidden field does not constrain the
                                // visible record. Keep its existing name check
                                // but do not introduce a new arity or applied-head
                                // name error anywhere in that hidden subtree.
                                let hidden =
                                    product::field_name(&field).is_ok_and(|(name, optional)| {
                                        let hidden = required.contains(&name);
                                        if !optional {
                                            required.insert(name);
                                        }
                                        hidden
                                    });
                                if hidden {
                                    if !argument_scope {
                                        self.walk_ordinary_signature_name(
                                            &ty, &mut None, true, false, false,
                                        )?;
                                    }
                                } else {
                                    self.walk_ordinary_signature_name(
                                        &ty,
                                        arity,
                                        true,
                                        applied_visible,
                                        argument_scope,
                                    )?;
                                }
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
        if let Some(arrow) = arrow {
            self.walk_ordinary_signature_name(
                &one(&arrow, K::TypeExpression)?,
                arity,
                true,
                applied_visible,
                argument_scope,
            )?;
        }
        Ok(())
    }

    // Ordinary nested binders and lambdas may not have had the
    // namespace preflight of a direct parameter. Follow only positions
    // known to hold a value type, resolving names at their written sites.
    fn check_direct_value_names(&self, ty: &Node, at: Option<modules::At<'_>>) -> Check<()> {
        let mut pending: smallvec::SmallVec<[Node; 4]> =
            kinds::direct_value_arguments(self, ty).collect();
        pending.reverse();
        while let Some(actual) = pending.pop() {
            let actual = product::transparent_type_group(&actual, false).unwrap_or(actual);
            if let Some(members) = written_product_members(&actual) {
                pending.extend(members.into_iter().rev());
                continue;
            }
            if !has_tokens(&actual, [K::Identifier])
                || actual
                    .children()
                    .any(|n| !matches!(n.kind(), K::TypePathTail | K::TypeApplyArgument))
            {
                continue;
            }
            if actual.children().any(|n| n.kind() == K::TypePathTail) {
                let path = if let Some(at) = at {
                    self.check_signature_path_head(|name| at.has_module(name), &actual)
                } else if let Some(link) = self.link {
                    match link.source_path_scope(&actual) {
                        Some(scope) => {
                            self.check_signature_path_head(|name| scope.has_module(name), &actual)
                        }
                        None => Ok(()),
                    }
                } else {
                    // No linked module exists in a flat script.
                    self.check_signature_path_head(|_| false, &actual)
                };
                path.map_err(|issue| self.locate(&actual, issue))?;
            }
            self.check_signature_head_name(&actual, true)
                .map_err(|issue| self.locate(&actual, issue))?;
            // A standard sequence has exactly one value argument. A
            // nominal application supplies evidence per declared slot;
            // an unknown or higher-kinded slot supplies no such evidence.
            if kinds::standard_list_head(self, &actual) {
                if let Ok(arg) = self.annotation_list_argument(&actual)
                    && let Ok(element) = one(&arg, K::TypeExpression)
                {
                    pending.push(element);
                }
            } else {
                let start = pending.len();
                pending.extend(kinds::direct_value_arguments(self, &actual));
                pending[start..].reverse();
            }
        }
        Ok(())
    }

    // §§2.1, 4.2. A bare type name in an ordinary signature cannot
    // become an inference variable just because the function is unused.
    // At a value site this also resolves the head of a plain written
    // application. Its arguments, row contents, qualified applications
    // and constructor prefixes retain their own elaboration paths.
    fn check_signature_head_name(&self, ty: &Node, value_site: bool) -> Check<()> {
        let mut words = tokens(ty);
        let Some(name) = words.next().filter(|t| t.kind() == K::Identifier) else {
            return Ok(());
        };
        // The node of an arrow also holds the name of its input, and the
        // node of its result the row.
        if words.next().is_some()
            || ty.children().any(|n| {
                !matches!(n.kind(), K::TypeArrowTail | K::BracketRow)
                    && !(value_site && n.kind() == K::TypeApplyArgument)
            })
        {
            return Ok(());
        }
        let applied = value_site && ty.children().any(|n| n.kind() == K::TypeApplyArgument);
        let spelling = name.text();
        let types = self.types_at(ty);
        if matches!(spelling, "_" | "any" | "never" | "unit" | "list" | "array")
            || types.aliases.scalar_endpoint_at(ty, spelling).is_ok()
            || types.declared_type(spelling)
            || self.link.is_some_and(|link| {
                link.endpoint_structure(ty).is_some() || link.reference_annotation(ty)
            })
            || self.attached.layouts.contains_key(spelling)
            || applied
                && (spelling == "ref"
                    || self.attached.aliases.applied_at(ty).is_some()
                    || kinds::Constructor::at(self, ty).is_some()
                    // The standard dense heads have their own elaboration.
                    || self.lib.standard_entry && matches!(spelling, "vec" | "mat"))
        {
            return Ok(());
        }
        let catalog = &self.effects.catalog;
        let bundled = self.annotated_layout(ty, spelling);
        if (bundled != spelling && self.attached.layouts.contains_key(bundled))
            || self.bundled.may_export_annotation(spelling)
            || catalog.error_family(spelling, ty).is_some()
        {
            return Ok(());
        }
        let mut issue = catalog.unknown_family(spelling.into(), ty);
        if super::super::yumark::command_site(ty).is_none() {
            issue.range = name.text_range().into();
        }
        Err(issue)
    }

    // The key of the structure that an unapplied written name denotes. It
    // belongs to the module of the annotation: another module can declare
    // the same spelling.
    pub(super) fn annotated_layout<'a>(&'a self, ty: &Node, name: &'a str) -> &'a str {
        self.link
            .and_then(|link| link.endpoint_structure(ty))
            .unwrap_or_else(|| {
                self.attached
                    .standard_name(self.bundled.annotation(name, ty))
            })
    }

    /// The structure that a type without arguments names.
    pub(super) fn declared_structure(&self, ty: &Node) -> Option<String> {
        let name = identifier_text(ty).ok()?;
        let owner = self.annotated_layout(ty, &name);
        self.attached
            .layouts
            .contains_key(owner)
            .then(|| owner.to_owned())
    }

    // An unapplied alias and the direct spelling select the same
    // structure. Resolve its name in the scope of the declaration.
    pub(super) fn closed_record_owner(&self, ty: &Node) -> Option<String> {
        if !super::super::aliases::atomic(ty) {
            return None;
        }
        let declared = self.types_at(ty).aliases.plain_at(ty);
        let ty = declared.as_ref().unwrap_or(ty);
        if !super::super::aliases::atomic(ty) {
            return None;
        }
        self.declared_structure(ty)
            .filter(|name| self.attached.layouts[name].arity == 0)
    }

    // Both public spellings denote the installed declaration. Return its key
    // and the number of path tails before the type argument.
    pub(super) fn qualified_opt_annotation(&self, ty: &Node) -> Option<(usize, usize)> {
        let length = if self.standard_type_path(ty, ["data", "opt", "opt"], true) {
            3
        } else if self.standard_type_path(ty, ["prelude", "opt"], true)
            && !self
                .link
                .is_some_and(|link| link.shadows_bundled_std(None, ty))
        {
            2
        } else {
            return None;
        };
        Some((self.lib.exports.owner("opt")?, length))
    }

    // The declaration exported at either result path owns both payload slots.
    // A local std module never borrows a missing descendant from the library.
    pub(super) fn qualified_result_annotation(&self, ty: &Node) -> Option<(usize, usize)> {
        let length = if self.standard_type_path(ty, ["data", "result", "result"], true) {
            3
        } else if self.standard_type_path(ty, ["prelude", "result"], true) {
            2
        } else {
            return None;
        };
        if self
            .link
            .is_some_and(|link| link.shadows_bundled_std(None, ty))
        {
            return None;
        }
        Some((self.lib.exports.owner("result")?, length))
    }

    pub(super) fn qualified_standard_enum(&self, ty: &Node) -> Option<(usize, usize)> {
        self.qualified_opt_annotation(ty)
            .or_else(|| self.qualified_result_annotation(ty))
    }

    pub(super) fn standard_type_path<const N: usize>(
        &self,
        ty: &Node,
        path: [&str; N],
        applied: bool,
    ) -> bool {
        standard_type_path(self.lib, self.link, ty, path, applied)
    }

    fn open_methods(&self) -> impl Iterator<Item = &Rc<bindings::Definition>> {
        self.methods
            .iter()
            .filter(|((owner, _), f)| {
                (owner.is_empty() && f.inferred.get().is_none())
                    || (self.shapes.contains_key(*owner) && !self.bundled.has_structure(owner))
            })
            .map(|(_, f)| f)
    }

    pub(super) fn linked_headers<'old: 'link>(
        &mut self,
        link: &'link modules::Link,
        linked_waits: Option<&mut rows::LinkedWaits>,
        items: &modules::Statements,
        mut revision: Option<(&mut rows::Revision<'old>, &Node)>,
        mut pass: rows::HeaderPass<'_>,
        programs: Option<&mut rows::ProgramPass>,
        #[cfg(not(target_family = "wasm"))] imported: Option<&mut cache::Functions>,
    ) -> Check<(Headers<'link>, bool)> {
        let predict = matches!(pass, rows::HeaderPass::Record(_));
        let mut editor = match &mut pass {
            rows::HeaderPass::Editor(editor) => Some(&mut **editor),
            _ => None,
        };
        let mut entry_literals = Vec::new();
        let mut has_initializers = false;
        let positions = if let Some((rev, _)) = &revision
            && editor.is_none()
            && let Some((i, slots)) = rev.deferred(self, items)
            && self.open_methods().next().is_none()
        {
            self.deferred = Some(slots);
            i..i + 1
        } else {
            // The ordinary solver reads the complete stream. Open it
            // linearly instead of looking up every range separately.
            0..items.all().len()
        };
        let mut entry_loop = false;
        let mut entry_cell = false;
        let start = positions.start;
        let mut headers = Vec::with_capacity(positions.len());
        let hint = if self.deferred.is_some() {
            1
        } else {
            revision.as_ref().map_or(0, |(rev, _)| {
                rev.previous_components().min(link.file_binding_count())
            })
        };
        self.globals.names.reserve(hint);
        let mut open = Vec::with_capacity(hint);
        for i in positions {
            let item = &items[i];
            if let Some(name) = super::super::yumark::anchor_name(item) {
                let at = link.at(i);
                let key = at.declaration_key(&name);
                let label = at.public_name(&name).map(|label| (label, key.clone()));
                let fields =
                    Fields::from([("name".into(), Data::literal(Value::Text(name.into())))]);
                let value = self.construct(
                    "reference".into(),
                    Data::Record(None, Rc::new(fields)),
                    item,
                )?;
                self.globals.insert(key.into_owned(), value.clone());
                headers.push(Some((label.into_iter().collect(), value)));
                continue;
            }
            if item.kind() != K::BindingStatement {
                if predict
                    && item.kind() == K::ForStatement
                    && matches!(link.source_of(item), Some(None))
                {
                    entry_loop = true;
                }
                headers.push(None);
                continue;
            }
            let at = link.at(i);
            let (names, value, public) = if modules::function(item) {
                let public = exports::public(item);
                let (name, value) = match (editor.as_deref_mut(), revision.as_mut()) {
                    (Some(pass), _) => pass.binding(self, i, item),
                    (_, Some((rev, _))) => rev.binding(self, i, item, public),
                    _ => self.binding(&mut Env::at(Some(i)), item, None),
                }
                .map_err(|e| link.locate(item, e))?;
                (smallvec::smallvec![name], value, public)
            } else if let Some((names, value)) = self
                .linked_literal(item, (predict && !entry_cell).then_some(&mut entry_cell))
                .map_err(|e| link.locate(item, e))?
            {
                self.check_root(item, Some(i))
                    .map_err(|e| link.locate(item, e))?;
                if editor.is_some() && matches!(link.source_of(item), Some(None)) {
                    entry_literals.push((i, item.clone()));
                }
                (names, value, exports::public(item))
            } else {
                has_initializers = true;
                headers.push(None);
                continue;
            };
            let mut published = Published::new();
            if let Some(f) = value.row_definition() {
                open.push(f.clone());
            }
            for name in names {
                let key = at.declaration_key(&name);
                if let Some(label) = exports::public_name(public, name, at) {
                    published.push((label, key.clone()));
                }
                self.globals.insert(key.into_owned(), value.clone());
            }
            headers.push(Some((published, value)));
        }
        // Local methods can call these functions and vice versa. The
        // receiver decides the method edge during the ordinary SCC solve.
        let mut methods: Vec<_> = self.open_methods().cloned().collect();
        // Offsets are relative to one source. Methods in different
        // modules can have exactly the same offset. Break those ties
        // by the declaring slot, never by the method table's hash seed:
        // saved wait edges use the order of this entire group.
        methods.sort_by_key(|f| (f.body.text_range().start(), f.position));
        open.extend(methods);
        self.infer_impl_premises()?;
        let linked_waits = linked_waits.filter(|_| has_initializers);
        // A nested layout query reads the whole surface using this
        // entry, but has no part in either view of the running script.
        let run = self
            .entry
            .and_then(|e| e.run)
            .filter(|_| !matches!(pass, rows::HeaderPass::Collect(_)));
        if let Some((rev, _)) = revision.as_mut()
            && self.deferred.is_some()
        {
            rev.infer_added(self, &open)?;
        } else if let Some(run) = run
            && run.checking.get()
            && (run.restore_providers(self, &open) || run.resume(self, &open))
        {
            // The same header table includes all pending bodies. Only
            // install checked schemes, then finish the entire group.
            self.infer_linked_rows(&open, linked_waits)?;
        } else if let Some(run) = run
            && !run.checking.get()
            && run.sharing()
            && link.flat
            && open.iter().all(|f| f.receiver.is_none())
        {
            run.solve_providers(self, &open, linked_waits)?;
        } else if let Some(run) = run
            && !run.checking.get()
            && link.flat
            && !self.stored.active()
            && self.casts.is_empty()
            // These implementations have their own checker, which can
            // read a method without going through the header schedule.
            && self.attached.bodies.is_empty()
            && self.attached.fold_bodies.is_empty()
            && self.attached.equalities.is_empty()
            && self.attached.results.instances().next().is_none()
            && open.iter().any(|f| f.receiver.is_some())
        {
            run.start(self, &open)?;
        } else if let Some((rev, root)) = revision
            && rev.prepare(self, root, items.all(), &open)
        {
            self.infer_revision(&open, rev)?;
        } else {
            // Predict only the cost of saving. A missed prediction
            // still runs the isolated layout collector on demand.
            if predict && !(entry_cell && entry_loop) {
                pass = rows::HeaderPass::Fresh;
            }
            #[cfg(not(target_family = "wasm"))]
            if matches!(pass, rows::HeaderPass::Fresh)
                && let Some(batch) = imported
            {
                self.check_imported(&open, linked_waits, batch)?;
                return Ok((
                    Headers {
                        start,
                        entries: headers,
                    },
                    has_initializers,
                ));
            }
            if let (rows::HeaderPass::Fresh, Some(programs)) = (&pass, programs) {
                programs.check(self, &open, linked_waits)?;
            } else {
                pass.check(self, &open, entry_literals, linked_waits)?;
            }
        }
        Ok((
            Headers {
                start,
                entries: headers,
            },
            has_initializers,
        ))
    }

    // Use the same scalar literal classification as the ordered path.
    // Keep annotated and nontrivial bindings on the ordinary checker.
    fn linked_literal(
        &self,
        item: &Node,
        layout_hint: Option<&mut bool>,
    ) -> Check<Option<(Names, Data)>> {
        if computed_initializer(item) {
            return Ok(None);
        }
        let [head, body] = children(item, [K::BindingHeader, K::BindingBody])?;
        let pattern = one(&head, K::Pattern)?;
        // Reuse the binding pattern already opened here. A scalar
        // accumulator in a loop needs no copy of the declaration plans.
        if let Some(hint) = layout_hint
            && let Some(name) = pattern.first_child()
            && references::cell_identifier(&name)
            && let Some(ann) = name.next_sibling()
            && ann.kind() == K::PatternTypeAnnotation
            && matches!(self.link.and_then(|l| l.source_of(item)), Some(None))
            && let Ok(ty) = one(&ann, K::TypeExpression)
        {
            *hint = self.top_list_annotation(&ty);
        }
        let mut names = if let Ok(binder) = single(&pattern)
            && binder.kind() == K::IdentifierPattern
            && spellings(&binder.green()).count() == 1
            && let Ok(name) = identifier(&binder)
        {
            smallvec::smallvec![name]
        } else {
            let Some(shape) = super::scalar_alias_shape(&pattern) else {
                return Ok(None);
            };
            if shape.annotation.is_some() || !has_tokens(&shape.head, [K::Identifier]) {
                return Ok(None);
            }
            super::super::binders::distinct(&pattern)?;
            let name = self.binding_name(&shape.head)?;
            let mut names = Names::with_capacity(1 + shape.aliases.len());
            if name != "_" {
                names.push(name);
            }
            names.extend(shape.aliases.into_iter().map(|(name, _)| name));
            names
        };
        let Ok(rhs) = strip(&single(&body)?) else {
            return Ok(None);
        };
        // A reference expression is not a name-shaped literal. Leave
        // its lookup and any read effect or snapshot to the ordered path.
        if let Ok(reference) = one(&rhs, K::IdentifierExpression) {
            let mut spelling = tokens(&reference);
            if let (Some(token), None) = (spelling.next(), spelling.next())
                && token.kind() == K::SigilIdentifier
                && (token.text().starts_with('$') || references::key(&reference).is_some())
            {
                return Ok(None);
            }
        }
        names.sort_unstable();
        Ok(self.lib.forward(&rhs)?.map(|v| (names, Data::literal(v))))
    }
}

#[test]
fn only_plain_computed_initializers_skip_the_literal_reader() {
    let lib = Prelude::standard().unwrap();
    for (source, skip) in [
        ("my x = keep (0+1)", true),
        ("my 名 = f 2", true),
        ("my x = 1", false),
        ("my x = (1)", false),
        ("my x:int = f 1", false),
        ("my x as y = f 1", false),
        ("my $x = f 1", false),
        ("my f x = g x", false),
    ] {
        let root = lib.parse(source.into()).unwrap();
        let item = root
            .descendants()
            .find(|n| n.kind() == K::BindingStatement)
            .unwrap();
        assert_eq!(computed_initializer(&item), skip, "{source}");
        assert!(!computed_initializer(&item.clone_for_update()));
    }
}
