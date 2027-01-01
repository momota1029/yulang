//! §2.1, §3.4, §3b.1, §3b.5, §4.2, §4.6. A written argument type fixes the public domain,
//! even when a function is unused or is later passed at a smaller domain.
use super::super::branch::decision::pattern::{Atom, Pattern};
use super::*;

mod inhabited;
mod presence;

// check_binding_forms has no work for a lambda without direct pattern
// children or an immutable binding that only defines an ordinary name.
// Nested annotations are independent visits, including under skipped heads.
fn needs_form_check(kind: K, node: &rowan::GreenNodeData) -> bool {
    let mut children = node.children().filter_map(rowan::NodeOrToken::into_node);
    match kind {
        K::LambdaExpression => children.any(|n| n.kind() == K::Pattern.into()),
        K::BindingHeader => {
            let Some(pat) = children.next().filter(|n| n.kind() == K::Pattern.into()) else {
                return false;
            };
            let mut parts = pat.children().filter_map(rowan::NodeOrToken::into_node);
            let Some(head) = parts
                .next()
                .filter(|n| n.kind() == K::IdentifierPattern.into())
            else {
                return true;
            };
            !parts.all(|n| n.kind() == K::PatternTypeAnnotation.into())
                || matches!(bindings::single_name(head), None | Some("true" | "false"))
        }
        _ => true,
    }
}

fn ordinary_formals(
    kind: K,
    node: &rowan::GreenNodeData,
    types: &super::super::declarations::Scope,
) -> bool {
    let ordinary = |pat: &rowan::GreenNodeData| {
        pat.kind() != K::Pattern.into()
            || bindings::bare_pattern(pat).is_some_and(|name| types.open_candidate(name).is_none())
    };
    let mut children = node.children().filter_map(rowan::NodeOrToken::into_node);
    if kind == K::LambdaExpression {
        return children.all(ordinary);
    }
    let Some(pat) = children.next().filter(|n| n.kind() == K::Pattern.into()) else {
        return false;
    };
    let mut function = false;
    for part in pat.children().filter_map(rowan::NodeOrToken::into_node) {
        if part.kind() == K::PatternCallTail.into()
            || part.kind() == K::PatternMlApplicationTail.into()
        {
            function = true;
            if !part
                .children()
                .filter_map(rowan::NodeOrToken::into_node)
                .all(ordinary)
            {
                return false;
            }
        }
    }
    function
}

#[test]
fn plain_definitions_skip_only_the_header() {
    let lib = Prelude::standard().unwrap();
    let surface = lib
        .surface("my a = 1\nmy b: int = a\nmy f(x) = x".into())
        .unwrap();
    for linked in [false, true] {
        let mut selected = Vec::new();
        super::super::surface::visit_written_sites(&surface.root, linked, needs_form_check, |n| {
            selected.push(n.kind());
            Ok(())
        })
        .unwrap();
        assert_eq!(selected, [K::PatternTypeAnnotation, K::BindingHeader]);
    }
}

// Grouping is transparent, but a tuple component, record field, or
// alternative is not a whole parameter. An uninhabited sibling could
// make even a literal in a product vacuously total.
fn containing_formal(mut pat: Node) -> Option<(Node, bool)> {
    let mut whole = true;
    loop {
        let parent = pat.parent()?;
        match parent.kind() {
            K::ParenthesizedPattern => {
                whole &= !product::comma(&parent);
                pat = parent.parent().filter(|n| n.kind() == K::Pattern)?;
            }
            K::RecordPatternField => {
                whole = false;
                pat = parent
                    .parent()
                    .filter(|n| n.kind() == K::RecordPattern)?
                    .parent()
                    .filter(|n| n.kind() == K::Pattern)?;
            }
            K::LambdaExpression => return Some((pat, whole)),
            K::PatternCallTail | K::PatternMlApplicationTail => {
                let name = parent.parent().filter(|n| n.kind() == K::Pattern)?;
                let header = name.parent().filter(|n| n.kind() == K::BindingHeader)?;
                if header
                    .parent()
                    .is_some_and(|n| n.kind() == K::BindingStatement)
                {
                    return Some((pat, whole));
                }
                return None;
            }
            _ => return None,
        }
    }
}

// A type annotation inside one alternative is not the domain of the
// complete formal. Walk only the transparent grouping path above it;
// aliases bind the whole subject and do not change this domain.
fn annotates_whole_formal(mut pat: Node, formal: &Node) -> bool {
    while &pat != formal {
        let Some(group) = pat
            .parent()
            .filter(|n| n.kind() == K::ParenthesizedPattern && !product::comma(n))
        else {
            return false;
        };
        let Some(outer) = group.parent().filter(|n| n.kind() == K::Pattern) else {
            return false;
        };
        if !outer
            .children()
            .skip(1)
            .all(|tail| tail.kind() == K::PatternAliasTail)
        {
            return false;
        }
        pat = outer;
    }
    true
}

/// A closed scalar input with a total set of pure alternatives. Every
/// binder in every branch denotes this same input, not a projection.
#[derive(Clone)]
pub(super) struct ScalarBinding {
    pub ty: Node,
    pub names: Vec<String>,
}

// Only an entire value binding is a strict scalar input here. Never
// turn an annotated product field or a branch-local annotation into
// the domain of the whole binding.
fn containing_value_binding(mut pat: Node) -> Option<Node> {
    loop {
        let parent = pat.parent()?;
        match parent.kind() {
            K::ParenthesizedPattern if !product::comma(&parent) => {
                let outer = parent.parent().filter(|n| n.kind() == K::Pattern)?;
                // An alias outside an inner value annotation sees the
                // original subject, before a possible user conversion.
                // The scalar certificate binds only the checked input.
                if outer
                    .children()
                    .skip(1)
                    .any(|tail| tail.kind() == K::PatternAliasTail)
                {
                    return None;
                }
                pat = outer;
            }
            K::BindingHeader => {
                let item = parent
                    .parent()
                    .filter(|n| n.kind() == K::BindingStatement)?;
                return (!super::super::modules::function(&item)).then_some(pat);
            }
            _ => return None,
        }
    }
}

impl Driver<'_> {
    // The domain is either a canonical scalar, or the sole empty
    // product (None). An unresolved name, a compound type, and never
    // do not provide the inhabited-domain witness needed here.
    fn written_formal_domain(&self, ty: Node) -> Option<(Node, Option<Base>)> {
        let ty = if super::super::aliases::atomic(&ty) {
            ty
        } else {
            // Unit is the sole empty product, not a scalar register.
            // Strip grouping only for this extension.
            let ty = super::super::aliases::ungroup_source(ty);
            if !self.types_at(&ty).aliases.unit(&ty) {
                return None;
            }
            ty
        };
        let types = self.types_at(&ty);
        if let Some(name) = plain_identifier(&ty) {
            if types.declared_type(name)
                || self.attached.layouts.contains_key(name)
                || self
                    .link
                    .is_some_and(|l| l.structure_annotation(&ty).is_some())
            {
                return None;
            }
            let target = types.aliases.canonical_at(&ty, name);
            if target == name && types.aliases.contains_at(&ty, name) {
                return None;
            }
            let base = Base::from_name(target);
            if base.is_none() && !(target == "unit" && types.aliases.unit(&ty)) {
                return None;
            }
            Some((ty, base))
        } else if types.aliases.unit(&ty) && super::super::aliases::written_name(&ty).is_none() {
            // Only the literal empty tuple type has no type name.
            // Leave qualified names to their own resolution.
            Some((ty, None))
        } else {
            None
        }
    }

    // The tests below cover neither all values of a scalar nor the sole
    // inhabitant of unit. The unit pattern itself is not among them.
    fn literal_test(&self, head: &Node) -> bool {
        match head.kind() {
            K::IntegerPattern => true,
            K::RangePattern => matches!(
                Atom::read(self.types_at(head), head),
                Ok(Atom::Int { lo: Some(_), .. } | Atom::Int { hi: Some(_), .. })
            ),
            K::StringLiteral => super::super::plain_string(head).is_ok(),
            K::IdentifierPattern => plain_identifier(head).is_some_and(|word| {
                let scope = self.types_at(head);
                matches!(word, "true" | "false")
                    && !scope.opens_constructor(word)
                    && !self.lib.exports.opens_constructor(word)
            }),
            _ => false,
        }
    }

    // §3b.4–§3b.7. Validate an annotated scalar disjunction before
    // specializing a body. Fresh.IntegerCoverage.exact_coverage gives
    // the integer sweep's completeness; Boolean coverage is both bits.
    // This also provides the lowering certificate for Int and Bool.
    // General disjunctions (including projections) remain separate.
    fn scalar_choice_binding(
        &self,
        formal: &Node,
        local: Node,
        annotation: &Node,
    ) -> Check<Option<ScalarBinding>> {
        if !annotates_whole_formal(local, formal) {
            return Ok(None);
        }
        let Ok(ty) = one(annotation, K::TypeExpression) else {
            return Ok(None);
        };
        let Some((_, domain)) = self.written_formal_domain(ty.clone()) else {
            return Ok(None);
        };
        let types = self.types_at(formal);
        let choices = match Pattern::read_formal_domain(types, formal, annotation) {
            Ok(choices) => choices,
            // A product pattern, nominal constructor, or branch-local
            // annotation has its own matching and inference obligations.
            Err(e) if matches!(e.cause, Cause::Unsupported(_)) => return Ok(None),
            Err(e) => return Err(self.locate(formal, e)),
        };
        if choices.choices.len() < 2 {
            return Ok(None);
        }
        // Atom::read recognises the Boolean spelling first. It must
        // not be mistaken for a builtin bit in a scope opening a
        // constructor of the same name.
        if choices.choices.iter().any(|atom| {
            if let Atom::Bit(bit) = atom {
                let name = if *bit { "true" } else { "false" };
                types.opens_constructor(name) || self.lib.exports.opens_constructor(name)
            } else {
                false
            }
        }) {
            return Ok(None);
        }
        let wrong_domain = choices.choices.iter().any(|atom| match atom {
            Atom::Bind(_) => false,
            Atom::Int { .. } => domain != Some(Base::Int),
            Atom::Bit(_) => domain != Some(Base::Bool),
        });
        if wrong_domain {
            return Err(self.locate(formal, error(formal, Cause::InconsistentTypes)));
        }
        if !choices.covers_alternatives(formal) {
            return Err(self.locate(formal, error(formal, Cause::RefutableParameter)));
        }
        // On these inhabited domains all alternatives are pure scalar
        // tests. Pattern::read_formal_domain checks equal binder sets;
        // each such name reads the whole subject on every matching arm.
        Ok(
            matches!(domain, Some(Base::Int | Base::Bool)).then_some(ScalarBinding {
                ty,
                names: choices.binders,
            }),
        )
    }

    // A written type leaves room for a value unless it is never, or an
    // alias whose body this check does not open.
    fn admits_a_value(&self, ty: &Node) -> bool {
        self.written_formal_domain(ty.clone()).is_some()
            || ty
                .descendants()
                .filter(|n| n.kind() == K::TypeExpression)
                .all(|n| {
                    plain_identifier(&n).is_none_or(|name| {
                        let aliases = &self.types_at(&n).aliases;
                        let target = aliases.canonical_at(&n, name);
                        target != "never" && !(target == name && aliases.contains_at(&n, name))
                    })
                })
    }

    // §3.4, §3b.5. A binding and a formal take only patterns that cannot
    // miss. The form decides: a literal, a finite range, a list of some
    // length and one constructor of several each leave values out,
    // whether or not the body runs or its input type is written.
    // Err stops at an input that may have no value at all, where a test
    // has nothing to miss. An alternative may cover the rest, so it is
    // left to the coverage check of its own domain.
    fn first_refutation(&self, pat: &Node) -> Result<Option<Node>, ()> {
        let mut parts = pat.children();
        let Some(head) = parts.next() else {
            return Ok(None);
        };
        let mut annotation = None;
        for tail in parts {
            match tail.kind() {
                K::PatternAlternationTail => return Ok(None),
                K::PatternTypeAnnotation => annotation = one(&tail, K::TypeExpression).ok(),
                _ => (),
            }
        }
        if let Some(ty) = &annotation
            && !self.admits_a_value(ty)
        {
            return Err(());
        }
        let parts = |node: &Node| -> Result<Option<Node>, ()> {
            let mut first = None;
            for part in node.children().filter(|n| n.kind() == K::Pattern) {
                first = first.or(self.first_refutation(&part)?);
            }
            Ok(first)
        };
        match head.kind() {
            K::ParenthesizedPattern => parts(&head),
            K::RecordPattern => {
                let mut first = None;
                for field in head.children() {
                    first = first.or(parts(&field)?);
                }
                Ok(first)
            }
            // The empty pattern misses nonempty lists. Any fixed
            // element misses the empty list. [..xs] binds every list.
            K::ListPattern => Ok((head.first_child().is_none()
                || head.children().any(|item| item.kind() == K::Pattern))
            .then(|| pat.clone())),
            K::IdentifierPattern if !self.literal_test(&head) => {
                // A name that resolves to no constructor binds its input.
                let Ok(Some(patterns::Constructor {
                    tag: Tag::Enum(key),
                    payload,
                    ..
                })) = self.nominal_payload_constructor(pat)
                else {
                    return Ok(None);
                };
                let bare = plain_identifier(&head)
                    .filter(|_| !pat.children().any(|tail| tail.kind() == K::PatternPathTail));
                // No value of a written scalar type is a constructor. An
                // opened constructor with the name of a Boolean leaves a
                // type error, which stays with the annotation.
                let scalar = annotation.is_some_and(|ty| self.written_formal_domain(ty).is_some());
                if scalar && matches!(bare, Some("true" | "false")) {
                    return Ok(None);
                }
                if scalar || self.types_at(&head).count(key.owner) > 1 {
                    let bare = bare.is_some() && payload.is_empty();
                    return Ok(Some(if bare { head } else { pat.clone() }));
                }
                let mut first = None;
                for part in &payload {
                    first = first.or(self.first_refutation(part)?);
                }
                Ok(first)
            }
            // A literal of another written type is a type error. Keep
            // that diagnosis with the annotation.
            _ if annotation.is_some_and(|ty| self.written_formal_domain(ty).is_none()) => Ok(None),
            _ => Ok(self.literal_test(&head).then_some(head)),
        }
    }

    fn check_total_form(&self, pat: &Node) -> Check<()> {
        let miss = match self.first_refutation(pat) {
            Ok(result) => result,
            // The ordinary syntactic check cannot see inside a record
            // alias and treats a nested never conservatively. A written
            // product sometimes supplies an explicit counterexample.
            Err(()) => self.inhabited_product_refutation(pat),
        };
        match miss {
            Some(at) => Err(self.locate(&at, error(&at, Cause::RefutableParameter))),
            None => Ok(()),
        }
    }

    // The binding head, or every formal of a function head. An outer
    // application defines a function even when its name is also an
    // opened constructor.
    fn check_binding_forms(&self, site: &Node) -> Check<()> {
        // A header and its direct parameter patterns are in one type
        // scope. Nested defaults and annotations have independent visits.
        // Keep the original order and sites if any formal needs a test.
        if let std::borrow::Cow::Borrowed(green) = site.green()
            && ordinary_formals(site.kind(), green, self.types_at(site))
        {
            return Ok(());
        }
        if site.kind() == K::LambdaExpression {
            for pat in site.children().filter(|n| n.kind() == K::Pattern) {
                self.check_total_form(&pat)?;
            }
            return Ok(());
        }
        let Some(pat) = site.first_child().filter(|n| n.kind() == K::Pattern) else {
            return Ok(());
        };
        if site
            .parent()
            .is_none_or(|item| item.kind() != K::BindingStatement)
        {
            return Ok(());
        }
        if !super::super::modules::function(&site.parent().unwrap()) {
            // A bare name at the head is what the binding defines, also
            // when an opened constructor has the same name.
            let defines = pat
                .first_child()
                .is_some_and(|head| plain_identifier(&head).is_some() && !self.literal_test(&head))
                && pat
                    .children()
                    .skip(1)
                    .all(|tail| tail.kind() == K::PatternTypeAnnotation);
            return if defines {
                Ok(())
            } else {
                self.check_total_form(&pat)
            };
        }
        for tail in pat.children() {
            if matches!(
                tail.kind(),
                K::PatternCallTail | K::PatternMlApplicationTail
            ) {
                for formal in tail.children().filter(|n| n.kind() == K::Pattern) {
                    self.check_total_form(&formal)?;
                }
            }
        }
        Ok(())
    }

    // A name that the program opens can stand for one constructor of
    // several wherever a formal is written.
    pub(super) fn opens_constructors(&self) -> bool {
        self.types.opens_constructors() || self.bundled.opens_linked_constructors()
    }

    pub(super) fn check_written_sites(&mut self, item: &Node) -> Check<()> {
        // On editable trees plain_identifier can decline to borrow.
        let editable = matches!(item.green(), std::borrow::Cow::Owned(_));
        let types = super::super::surface::visit_written_sites(
            item,
            self.link.is_some(),
            |kind, node| editable || needs_form_check(kind, node),
            |node| self.check_binding_pattern(&node),
        )?;
        self.check_written_type_names(&types)
    }

    fn check_binding_pattern(&mut self, annotation: &Node) -> Check<()> {
        if annotation.kind() != K::PatternTypeAnnotation {
            return self.check_binding_forms(annotation);
        }
        let Some(local) = annotation.parent().filter(|n| n.kind() == K::Pattern) else {
            return Ok(());
        };
        // This visit checks record defaults and scalar alternatives.
        // A direct annotated identifier can have neither. Keep nested
        // patterns on the ordinary path to inspect the outer formal.
        if let std::borrow::Cow::Borrowed(pattern) = local.green()
            && let Some((name, Some(_))) = bindings::identifier_binding(pattern)
            && !matches!(name, "true" | "false")
            && local.parent().is_some_and(|parent| {
                matches!(
                    parent.kind(),
                    K::BindingHeader
                        | K::LambdaExpression
                        | K::PatternCallTail
                        | K::PatternMlApplicationTail
                )
            })
        {
            return Ok(());
        }
        let Some((formal, whole)) = containing_formal(local.clone()) else {
            if let Some(pat) = containing_value_binding(local.clone())
                && bindings::BindingShape::read_parameter(&pat).is_err()
                && let Some(plan) = self.scalar_choice_binding(&pat, local, annotation)?
            {
                self.checked_scalar_bindings.insert(pat, plan);
            }
            return Ok(());
        };
        let pat = if whole { &formal } else { &local };
        let Ok(bindings::BindingShape {
            head,
            annotation: Some(ty),
            aliases: _,
        }) = bindings::BindingShape::read_parameter(pat)
        else {
            if whole
                && let Some(plan) = self.scalar_choice_binding(&formal, local, annotation)?
                && let Some(pat) = bindings::parameter_pattern(formal)
            {
                self.checked_scalar_bindings.insert(pat, plan);
            }
            return Ok(());
        };
        self.check_record_formal_defaults(&head, &ty)
    }
}

#[test]
fn only_unresolved_bare_formals_skip_the_refutation_walk() {
    let lib = Prelude::standard().unwrap();
    let types = super::super::declarations::Scope::child(lib.exports.clone());
    for (source, ordinary) in [
        ("my f 名 x = x", true),
        ("my f(x,_,y) = y", true),
        ("my f(nil) = 1", false),
        ("my f(x,true) = x", false),
        ("my f(x:int) = x", false),
        ("my f((x,y)) = y", false),
        ("my f(x as y) = y", false),
        ("my x = 1", false),
    ] {
        let root = lib.parse(source.into()).unwrap();
        let header = root
            .descendants()
            .find(|n| n.kind() == K::BindingHeader)
            .unwrap();
        assert_eq!(
            ordinary_formals(header.kind(), &header.green(), &types),
            ordinary,
            "{source}"
        );
    }
}
