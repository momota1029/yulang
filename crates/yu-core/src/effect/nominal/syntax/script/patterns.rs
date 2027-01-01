//! Case arms that need the caller's lexical frame. A failing test
//! skips the guard, and a failing guard skips the entire body.
use super::*;

use super::super::branch::decision::pattern::{
    Atom, Pattern, alternatives, binding_alternatives, case_annotation, operation_annotation,
    ungroup,
};
use lists::pattern::{Coverage, Plan};
use std::collections::{BTreeMap, BTreeSet};
mod constructor;
pub(super) use constructor::Constructor;
mod coverage;
pub(super) use coverage::{Candidates, Prepared, list_matrix};

#[derive(Clone, Copy, PartialEq)]
pub(super) enum ProjectedLeaf {
    Ordinary,
    Unit,
    Binding,
}

#[derive(Clone, Copy, PartialEq)]
pub(super) enum Missing {
    // An open path is mandatory exactly when every arm reads it
    // without a default. Explicit declarations take precedence.
    Inferred,
    Possible,
    Certain,
}

pub(super) type Optional = Vec<(u32, Missing)>;

/// One flat positional alternative. Its scalar tests and aliases refer
/// to the original subject, never to a re-evaluated initializer.
pub(super) struct TupleBindingBranch {
    pub fields: Vec<Pattern>,
    pub aliases: Vec<String>,
}

pub(super) struct TupleBinding {
    pub branches: Vec<TupleBindingBranch>,
}

impl Driver<'_> {
    /// §3b.5–6. The resolved flat tuple fragment has one branch made
    /// entirely of binders. Every branch must have the same lexical
    /// interface, including a branch that can never execute.
    ///
    /// More general joint coverage (e.g. two refutable complementary
    /// tuple rows), nested patterns, and written annotations are not
    /// decided by this restricted reader.
    pub(super) fn tuple_binding(&self, pat: &Node) -> Check<Option<TupleBinding>> {
        // Both ungroup and the first tuple alternative require this head.
        if !pat
            .green()
            .children()
            .find_map(rowan::NodeOrToken::into_node)
            .is_some_and(|n| n.kind() == K::ParenthesizedPattern.into())
        {
            return Ok(None);
        }
        let pat = ungroup(pat);
        // Fast path for ordinary identifiers and tuple bindings: only
        // inspect a chain of grouping/alias nodes around a disjunction.
        let mut root = pat.clone();
        loop {
            let Some(head) = root
                .first_child()
                .filter(|n| n.kind() == K::ParenthesizedPattern)
            else {
                return Ok(None);
            };
            if root
                .children()
                .any(|n| n.kind() == K::PatternAlternationTail)
            {
                break;
            }
            if product::comma(&head) {
                return Ok(None);
            }
            let Ok(inner) = one(&head, K::Pattern) else {
                return Ok(None);
            };
            root = inner;
        }
        let Ok(choices) = alternatives(&pat) else {
            return Ok(None);
        };
        if choices.len() < 2 {
            return Ok(None);
        }
        let arity = choices[0].0.children().count();
        if !choices
            .iter()
            .all(|(head, _)| head.kind() == K::ParenthesizedPattern && product::comma(head))
        {
            return Ok(None);
        }
        if let Some((head, _)) = choices
            .iter()
            .find(|(head, _)| head.children().count() != arity)
        {
            // The flat binding expects a single fixed tuple layout.
            // Do not postpone the mismatched layout to a future call.
            return Err(error(head, Cause::Arity));
        }
        let mut total = false;
        let mut branches = Vec::with_capacity(choices.len());
        let mut expected = None;
        for (head, aliases) in choices {
            let mut names = BTreeSet::new();
            let mut fields = Vec::with_capacity(arity);
            let mut branch_total = true;
            for child in head.children() {
                // Read the same test in the lexical declaration scope
                // and in the environments used by ordinary matching.
                // A visible constructor is not a binder.
                let parts = match Pattern::read(self.types_at(&child), &child) {
                    Ok(parts) => parts,
                    Err(e)
                        if matches!(e.cause, Cause::Duplicate(_) | Cause::AlternativeBindings) =>
                    {
                        return Err(e);
                    }
                    Err(_) => return Ok(None),
                };
                if parts.choices.len() != 1
                    || Pattern::read(&self.types, &child).is_err()
                    || Pattern::read(&self.lib.exports, &child).is_err()
                {
                    return Ok(None);
                }
                if let Atom::Bit(bit) = &parts.choices[0] {
                    let word = if *bit { "true" } else { "false" };
                    if self.types_at(&child).opens_constructor(word)
                        || self.types.opens_constructor(word)
                        || self.lib.exports.opens_constructor(word)
                    {
                        // A nominal Boolean-name constructor requires
                        // the ordinary constructor matching path.
                        return Ok(None);
                    }
                }
                branch_total &= matches!(&parts.choices[0], Atom::Bind(_));
                for name in &parts.binders {
                    if !names.insert(name.clone()) {
                        return Err(error(&child, Cause::Duplicate(name.clone())));
                    }
                }
                fields.push(parts);
            }
            for name in &aliases {
                if !names.insert(name.clone()) {
                    return Err(error(&head, Cause::Duplicate(name.clone())));
                }
            }
            if expected.as_ref().is_some_and(|expected| expected != &names) {
                return Err(error(&head, Cause::AlternativeBindings));
            }
            expected = Some(names);
            total |= branch_total;
            branches.push(TupleBindingBranch { fields, aliases });
        }
        if total {
            return Ok(Some(TupleBinding { branches }));
        }
        // A non-total column of tests supplies one value avoiding
        // *all* its tests at once. If each row tests at least one
        // such column, choosing those values simultaneously gives
        // a counterexample to irrefutability. Complementary rows
        // without this witness are not rejected as refutable here.
        use super::super::branch::decision::pattern::cover;
        let gaps: Vec<_> = (0..arity)
            .map(|i| {
                let tests = branches.iter().filter_map(|branch| {
                    let field = &branch.fields[i];
                    (!matches!(field.choices[0], Atom::Bind(_))).then_some((field, false))
                });
                matches!(cover(&pat, tests), Err(e) if e.cause == Cause::NonExhaustiveCase)
            })
            .collect();
        if branches.iter().all(|branch| {
            branch
                .fields
                .iter()
                .zip(&gaps)
                .any(|(field, gap)| *gap && !matches!(field.choices[0], Atom::Bind(_)))
        }) {
            return Err(error(&pat, Cause::RefutableParameter));
        }
        Ok(None)
    }
}

pub(super) struct Match {
    pub test: Data,
    pub bindings: BTreeMap<String, Data>,
    pub total: bool,
    pub optional: Optional,
    refuted: Option<Refuted>,
}

// Neither case supplies bindings for this specialization. A length
// mismatch still contributes its tests to the general list matrix.
#[derive(Clone, Copy)]
enum Refuted {
    Unavailable,
    Length,
}

fn bit(b: bool) -> Data {
    Data::literal(Value::Bit(b))
}

impl Match {
    pub(super) fn impossible(&self) -> bool {
        self.refuted.is_some()
    }

    fn bind(&mut self, id: String, value: Data, site: &Node) -> Check<()> {
        if self.bindings.insert(id.clone(), value).is_some() {
            return Err(error(site, Cause::Duplicate(id)));
        }
        Ok(())
    }
}

#[derive(Default)]
struct ChoiceNames {
    names: BTreeSet<String>,
    // Retain the individual binder location when a tagged payload is
    // assembled from nested products. Ordinary patterns keep their existing spans.
    sites: BTreeMap<String, Node>,
    issue: Option<Diagnostic>,
}

impl ChoiceNames {
    fn bind(&mut self, name: String, site: &Node, precise: bool) {
        if name == "_" || name.is_empty() {
            return;
        }
        if self.names.insert(name.clone()) {
            if precise {
                self.sites.insert(name, site.clone());
            }
        } else {
            self.note(error(site, Cause::Duplicate(name)), precise);
        }
    }

    fn note(&mut self, issue: Diagnostic, precise: bool) {
        if self
            .issue
            .as_ref()
            .is_none_or(|old| precise && issue.range.start < old.range.start)
        {
            self.issue = Some(issue);
        }
    }

    fn include(&mut self, other: Self, site: &Node) {
        if let Some(issue) = other.issue {
            self.note(issue, !other.sites.is_empty());
        }
        for name in other.names {
            let exact = other.sites.get(&name);
            self.bind(name, exact.unwrap_or(site), exact.is_some());
        }
    }
}

struct RecordField {
    name: String,
    pattern: Option<Node>,
    default: Option<Node>,
}

impl RecordField {
    fn read(field: &Node) -> Check<Self> {
        if field.kind() != K::RecordPatternField {
            return Err(unsupported(field));
        }
        let name = identifier(field)?;
        let mut parts = field.children().peekable();
        let pattern = parts.next_if(|n| n.kind() == K::Pattern);
        let default = parts.next_if(|n| n.kind() == K::OperatorChain);
        if parts.next().is_some() {
            return Err(unsupported(field));
        }
        Ok(Self {
            name,
            pattern,
            default,
        })
    }
}

// Return the enclosing ordinary arm only along pattern edges. Source text in
// defaults, guards, lambda bodies or DSL fields is not part of this pattern.
pub(super) fn choice_pattern_of(site: &Node) -> Option<Node> {
    let tagged = site.kind() == K::SymbolPattern;
    let mut pattern = None;
    for node in site.ancestors().skip(1).take(128) {
        match node.kind() {
            K::Pattern => pattern = Some(node),
            K::PatternAlternationTail
            | K::ParenthesizedPattern
            | K::RecordPattern
            | K::RecordPatternField
            | K::ListPattern
            | K::ListPatternSpreadItem => (),
            K::PatternMlApplicationTail | K::PatternCallTail
                if tagged
                    && node
                        .parent()
                        .and_then(|p| p.first_child())
                        .is_some_and(|h| h.kind() == K::SymbolPattern) =>
            {
                ()
            }
            K::CaseArm => {
                if tagged && node.parent()?.parent()?.first_child()?.kind() == K::CaseLabel {
                    return None;
                }
                return pattern.filter(|p| node.first_child().as_ref() == Some(p));
            }
            _ => return None,
        }
    }
    None
}

// A constructor's argument is a pattern edge too. Keep this selector
// separate from the structural choice/annotation routes: applications
// are only candidates here; the checker resolves the actual constructor.
pub(super) fn nominal_payload_choice_of(site: &Node) -> Option<Node> {
    let mut pattern = None;
    let mut nominal = false;
    for node in site.ancestors().skip(1).take(CHOICE_CHECK_DEPTH) {
        match node.kind() {
            K::Pattern => pattern = Some(node),
            K::PatternAlternationTail
            | K::ParenthesizedPattern
            | K::RecordPattern
            | K::RecordPatternField
            | K::RecordPatternSpreadItem
            | K::ListPattern
            | K::ListPatternSpreadItem => (),
            K::PatternMlApplicationTail | K::PatternCallTail => {
                match node.parent()?.first_child()?.kind() {
                    K::IdentifierPattern => nominal = true,
                    K::SymbolPattern => (),
                    _ => return None,
                }
            }
            K::CaseArm => {
                if !nominal || node.parent()?.parent()?.first_child()?.kind() == K::CaseLabel {
                    return None;
                }
                return pattern.filter(|p| node.first_child().as_ref() == Some(p));
            }
            _ => return None,
        }
    }
    None
}

pub(super) fn has_nominal_payload_choice(pat: &Node) -> bool {
    pat.descendants().any(|n| {
        matches!(n.kind(), K::PatternAlternationTail | K::PatternAliasTail)
            && nominal_payload_choice_of(&n).as_ref() == Some(pat)
    })
}

pub(super) const CHOICE_CHECK_DEPTH: usize = 128;

struct RequiredRecordArm {
    head: Node,
    aliases: Vec<String>,
}

// All five consumers (names, coverage, completion, graph, runtime) can
// revisit the same root, including after another case inside a field or
// guard. Cache its immutable syntactic shape, including a negative result,
// by source occurrence in this Driver. The number of entries is bounded by
// source arms, not specializations or runtime values. Type environments
// and scalar resolutions are deliberately not cached here.
#[derive(Default)]
pub(super) struct RecordArms(
    std::cell::RefCell<rustc_hash::FxHashMap<Node, Option<Rc<RequiredRecordArm>>>>,
);

impl RecordArms {
    fn required(&self, pat: &Node) -> Option<Rc<RequiredRecordArm>> {
        self.0
            .borrow_mut()
            .entry(pat.clone())
            .or_insert_with(|| Self::read(pat).map(Rc::new))
            .clone()
    }

    // A single ordinary record arm may annotate a direct required field.
    // Defaults/spreads and nested or constructor patterns retain their
    // separate lowerers, as do labeled cases and handler packets.
    fn read(pat: &Node) -> Option<RequiredRecordArm> {
        let [(head, aliases)] = alternatives(pat).ok()?.try_into().ok()?;
        if head.kind() != K::RecordPattern
            || !head
                .children()
                .all(|field| RecordField::read(&field).is_ok_and(|parts| parts.default.is_none()))
        {
            return None;
        }
        Some(RequiredRecordArm { head, aliases })
    }
}

// The tagged source shape is cached once per case block. Field resolution
// is still performed in the scope of the individual annotation.
#[derive(Default)]
pub(super) struct TaggedProductAnnotations(
    std::cell::RefCell<rustc_hash::FxHashMap<Node, Option<Rc<rustc_hash::FxHashSet<Node>>>>>,
);

impl TaggedProductAnnotations {
    fn contains(&self, site: &Node) -> bool {
        // Only pattern edges lead to an ordinary case. A field in a guard,
        // default, operation or nested expression has a different path.
        let Some(arm) = site
            .ancestors()
            .skip(1)
            .take(128)
            .find(|node| {
                !matches!(
                    node.kind(),
                    K::Pattern
                        | K::ParenthesizedPattern
                        | K::RecordPattern
                        | K::RecordPatternField
                        | K::PatternMlApplicationTail
                        | K::PatternCallTail
                )
            })
            .filter(|n| n.kind() == K::CaseArm)
        else {
            return false;
        };
        let Some(block) = arm.parent() else {
            return false;
        };
        let fields = self
            .0
            .borrow_mut()
            .entry(block.clone())
            .or_insert_with(|| {
                let case = super::super::branch::decision::Case::read(&block.parent()?).ok()?;
                if case.label.is_some() {
                    return None;
                }
                control::tagged_case::annotated_fields(&case.subject, &block).map(Rc::new)
            })
            .clone();
        fields.is_some_and(|fields| fields.contains(site))
    }
}

// Beyond the original direct component, allow a single path through
// positional tuples and transparent grouping. No choice, constructor,
// record or list edge is admitted; the outer tuple may have an alias.
fn nested_tuple_path(tuple: &Node, root: &Node) -> bool {
    let mut at = tuple.clone();
    let mut nested = false;
    for _ in 0..128 {
        if at == *root {
            return nested;
        }
        let Some(parent) = at.parent() else {
            return false;
        };
        match parent.kind() {
            K::Pattern => {
                if parent.first_child().as_ref() != Some(&at)
                    || !parent
                        .children()
                        .skip(1)
                        .all(|tail| parent == *root && tail.kind() == K::PatternAliasTail)
                {
                    return false;
                }
            }
            K::ParenthesizedPattern if at.kind() == K::Pattern => {
                if product::comma(&parent) {
                    nested = true;
                } else if !one(&parent, K::Pattern).is_ok_and(|child| child == at) {
                    return false;
                }
            }
            _ => return false,
        }
        at = parent;
    }
    false
}

impl Driver<'_> {
    // A scalar annotation view binds a field of an ordinary positional
    // case. It is not a type test or an operation pattern.
    pub(super) fn tuple_case_annotation(&self, pat: &Node) -> Check<Option<(Pattern, Base, Node)>> {
        let Some(tuple) = pat
            .parent()
            .filter(|head| head.kind() == K::ParenthesizedPattern && product::comma(head))
        else {
            return Ok(None);
        };
        if !ungroup(pat)
            .children()
            .any(|n| n.kind() == K::PatternTypeAnnotation)
        {
            return Ok(None);
        }
        let Some(root) = choice_pattern_of(pat) else {
            return if self.tagged_product_annotations.contains(pat) {
                case_annotation(self.types_at(pat), pat)
            } else {
                Ok(None)
            };
        };
        if root
            .parent()
            .and_then(|arm| arm.parent())
            .and_then(|block| block.parent())
            .and_then(|case| case.first_child())
            .is_some_and(|first| first.kind() == K::CaseLabel)
        {
            return Ok(None);
        }
        if !matches!(alternatives(&root), Ok(choices) if choices.len() == 1 && choices[0].0 == tuple)
            && !nested_tuple_path(&tuple, &root)
        {
            return Ok(None);
        }
        case_annotation(self.types_at(pat), pat)
    }

    // The rest of an ordinary list case binds a list, not its
    // element center. Only a direct named rest projection is admitted.
    pub(super) fn list_rest_annotation(&self, pat: &Node) -> Check<Option<(String, Base, Node)>> {
        if !self.ordinary_list_rest(pat) {
            return Ok(None);
        }
        let inner = ungroup(pat);
        let Some(ty) = bindings::named_value_annotation(&inner) else {
            return Ok(None);
        };
        let head = inner.first_child().ok_or_else(|| unsupported(&inner))?;
        let Atom::Bind(name) = Atom::read(self.types_at(&head), &head)? else {
            return Err(unsupported(&head));
        };
        // Restrict to the standard list form, not array or another
        // nominal annotation. The remaining value is an invariant list.
        let leaf = super::super::aliases::ungroup_source(ty.clone());
        let spelled = identifier(&leaf)?;
        if !self.is_list_annotation(&leaf)
            || !matches!(spelled.as_str(), "list" | "std")
            || spelled == "list"
                && (self.types_at(&leaf).aliases.contains_at(&leaf, "list")
                    || self.types_at(&leaf).declared_type("list")
                    || self.declared_structure(&leaf).is_some()
                    || self
                        .link
                        .is_some_and(|link| link.applied_structure_annotation(&leaf).is_some()))
        {
            return Err(unsupported(&ty));
        }
        let arg = self.annotation_list_argument(&leaf)?;
        let item = lists::ungroup_element(one(&arg, K::TypeExpression)?)?;
        if let Ok(spelled) = identifier(&item)
            && !self.standard_str_annotation(&item)
            && (self.types_at(&item).declared_type(&spelled)
                || self.declared_structure(&item).is_some())
        {
            return Err(unsupported(&item));
        }
        let base = self.annotation_scalar_element(&leaf)?;
        if !matches!(base, Base::Int | Base::Float | Base::Str) {
            return Err(unsupported(&ty));
        }
        Ok(Some((name, base, ty)))
    }

    fn ordinary_list_rest(&self, pat: &Node) -> bool {
        let Some(mut at) = pat
            .parent()
            .filter(|head| head.kind() == K::ListPatternSpreadItem)
            .and_then(|head| head.parent())
            .filter(|head| head.kind() == K::ListPattern)
        else {
            return false;
        };
        if !ungroup(pat)
            .children()
            .any(|n| n.kind() == K::PatternTypeAnnotation)
        {
            return false;
        }
        let Some(root) = choice_pattern_of(pat) else {
            return false;
        };
        if root
            .parent()
            .and_then(|arm| arm.parent())
            .and_then(|block| block.parent())
            .and_then(|case| case.first_child())
            .is_some_and(|first| first.kind() == K::CaseLabel)
        {
            return false;
        }
        // The list may occur under transparent grouping, an alias or as one
        // disjunct, but not inside another list, a product or a payload.
        while at != root {
            let Some(parent) = at.parent() else {
                return false;
            };
            if !(parent.kind() == K::Pattern
                || parent.kind() == K::PatternAlternationTail
                || parent.kind() == K::ParenthesizedPattern && !product::comma(&parent))
            {
                return false;
            }
            at = parent;
        }
        true
    }

    pub(super) fn record_case_annotation(
        &self,
        pat: &Node,
    ) -> Check<Option<(Pattern, Base, Node)>> {
        let Some(record) = pat
            .parent()
            .filter(|field| field.kind() == K::RecordPatternField)
            .and_then(|field| field.parent())
            .filter(|head| head.kind() == K::RecordPattern)
        else {
            return Ok(None);
        };
        if !ungroup(pat)
            .children()
            .any(|n| n.kind() == K::PatternTypeAnnotation)
        {
            return Ok(None);
        }
        let Some(root) = choice_pattern_of(pat) else {
            return if self.tagged_product_annotations.contains(pat) {
                case_annotation(self.types_at(pat), pat)
            } else {
                Ok(None)
            };
        };
        if root
            .parent()
            .and_then(|arm| arm.parent())
            .and_then(|block| block.parent())
            .and_then(|case| case.first_child())
            .is_some_and(|first| first.kind() == K::CaseLabel)
        {
            return Ok(None);
        }
        // Reject nested record fields before looking up the root shape.
        // Transparent grouping or a whole-pattern alias is the only
        // intervening pattern path admitted by this direct projection.
        let mut at = record.clone();
        while at != root {
            let Some(parent) = at.parent() else {
                return Ok(None);
            };
            if parent.first_child().as_ref() != Some(&at)
                || !(parent.kind() == K::Pattern
                    || parent.kind() == K::ParenthesizedPattern && !product::comma(&parent))
            {
                return Ok(None);
            }
            at = parent;
        }
        if !matches!(self.record_arms.required(&root), Some(arm) if arm.head == record) {
            return Ok(None);
        }
        case_annotation(self.types_at(pat), pat)
    }

    // A whole-record alias reads the original input, not its annotated
    // field views. Admit this path only for the annotated record fragment.
    pub(super) fn annotated_record_alias(&self, pat: &Node) -> Option<(Node, Vec<String>)> {
        let arm_root = if pat
            .parent()
            .is_some_and(|arm| arm.kind() == K::CaseArm && arm.first_child().as_ref() == Some(pat))
        {
            pat.clone()
        } else {
            choice_pattern_of(pat)?
        };
        let root = ungroup(&arm_root);
        if root != ungroup(pat)
            || !root
                .children()
                .skip(1)
                .any(|part| part.kind() == K::PatternAliasTail)
        {
            return None;
        }
        // Do not populate the record table for a scalar/tuple alias.
        // Peel only transparent grouping around the head itself.
        let mut head = root.first_child()?;
        while head.kind() == K::ParenthesizedPattern && !product::comma(&head) {
            head = one(&head, K::Pattern).ok()?.first_child()?;
        }
        if head.kind() != K::RecordPattern {
            return None;
        }
        let arm = self.record_arms.required(&arm_root)?;
        if arm.aliases.is_empty()
            || !arm.head.children().any(|field| {
                RecordField::read(&field)
                    .ok()
                    .and_then(|field| field.pattern)
                    .is_some_and(|child| {
                        self.record_case_annotation(&child)
                            .is_ok_and(|x| x.is_some())
                    })
            })
        {
            return None;
        }
        Some((arm.head.clone(), arm.aliases.clone()))
    }

    // §3b.6. A guard and its body have one lexical interface, even
    // when a particular subject can never match an alternative.
    pub(super) fn check_ordinary_choice(&self, pat: &Node) -> Check<()> {
        if pat
            .parent()
            .and_then(|arm| arm.parent())
            .and_then(|block| block.parent())
            .and_then(|case| case.first_child())
            .is_some_and(|head| head.kind() != K::CaseLabel)
        {
            self.check_nominal_payload_names(pat)?;
        }
        let names = if lists::pattern::root_list(pat).is_some() {
            let Ok(plans) = Plan::choices(self, pat) else {
                return Ok(());
            };
            return self.check_list_choices(pat, &plans);
        } else {
            self.ordinary_choice_names(pat, CHOICE_CHECK_DEPTH, false)
        };
        names.and_then(|names| names.issue).map_or(Ok(()), Err)
    }

    // Payload names do not depend on which constructor actually matches
    // the subject. Check them at the written constructor before graph
    // specialization. Do not descend through expressions in defaults.
    fn check_nominal_payload_names(&self, pat: &Node) -> Check<()> {
        let mut todo = vec![(pat.clone(), CHOICE_CHECK_DEPTH)];
        while let Some((site, depth)) = todo.pop() {
            let Some(depth) = depth.checked_sub(1) else {
                continue;
            };
            match site.kind() {
                K::Pattern => {
                    if site
                        .first_child()
                        .is_some_and(|h| h.kind() == K::IdentifierPattern)
                        && site.children().any(|n| {
                            matches!(n.kind(), K::PatternMlApplicationTail | K::PatternCallTail)
                        })
                        && let Ok(Some(c)) = self.nominal_payload_constructor(&site)
                    {
                        let mut names = ChoiceNames::default();
                        for child in &c.payload {
                            let part = if c.payload.len() == 1
                                && let Some(name) = self.payload_binder(child)
                            {
                                let mut part = ChoiceNames::default();
                                part.bind(name, child, true);
                                Some(part)
                            } else {
                                self.ordinary_choice_names(child, depth, true)
                            };
                            // Do not guess binders for an unresolved child;
                            // its own nested constructors are visited below.
                            if let Some(part) = part {
                                names.include(part, child);
                            }
                        }
                        if let Some(issue) = names.issue {
                            return Err(issue);
                        }
                    }
                }
                K::PatternAlternationTail
                | K::ParenthesizedPattern
                | K::RecordPattern
                | K::RecordPatternField
                | K::RecordPatternSpreadItem
                | K::ListPattern
                | K::ListPatternSpreadItem
                | K::PatternMlApplicationTail
                | K::PatternCallTail => (),
                _ => continue,
            }
            todo.extend(site.children().map(|n| (n, depth)));
        }
        Ok(())
    }

    // Share projection order and the caller's remaining depth budget
    // with lists nested inside another list, record or tuple.
    fn ordinary_list_names(&self, plan: &Plan, depth: usize, in_tag: bool) -> Option<ChoiceNames> {
        let mut names = ChoiceNames::default();
        for (_, part) in &plan.parts {
            names.include(self.ordinary_choice_names(part, depth, in_tag)?, part);
        }
        for (alias, site) in &plan.aliases {
            names.bind(alias.clone(), site, false);
        }
        Some(names)
    }

    fn check_list_choices(&self, pat: &Node, plans: &[Plan]) -> Check<()> {
        let mut first = None;
        for plan in plans {
            let Some(names) = self.ordinary_list_names(plan, CHOICE_CHECK_DEPTH - 1, false) else {
                return Ok(());
            };
            if let Some(issue) = names.issue {
                return Err(issue);
            }
            if first.as_ref().is_some_and(|start| start != &names.names) {
                return Err(error(pat, Cause::AlternativeBindings));
            }
            first.get_or_insert(names.names);
        }
        Ok(())
    }

    // None leaves the entire pattern to its existing checker. In
    // particular this path does not guess bindings for constructors,
    // parser captures or record spreads outside structural tag payloads.
    // A record default expression does not bind names in the arm.
    fn ordinary_choice_names(&self, pat: &Node, depth: usize, in_tag: bool) -> Option<ChoiceNames> {
        let at_arm_root = depth == CHOICE_CHECK_DEPTH;
        let depth = depth.checked_sub(1)?;
        if let Some((pattern, _, _)) = self
            .tuple_case_annotation(pat)
            .ok()?
            .or(self.record_case_annotation(pat).ok()?)
        {
            let mut names = ChoiceNames::default();
            for name in pattern.binders {
                names.bind(name, pat, in_tag);
            }
            return Some(names);
        }
        if let Some((name, _, _)) = self.list_rest_annotation(pat).ok()? {
            let mut names = ChoiceNames::default();
            names.bind(name, pat, in_tag);
            return Some(names);
        }
        let mut first: Option<ChoiceNames> = None;
        for (head, payload, aliases) in binding_alternatives(pat).ok()? {
            let mut current = if head.kind() == K::SymbolPattern {
                // An alias/or tail in a labeled case may have reached this
                // checker through declaration prechecking. Do not opt it in.
                choice_pattern_of(&head)?;
                // A tag introduces no name. The binding paths are precisely
                // its payload's paths; an omitted Unit binds nothing.
                match payload {
                    Some(child) => self.ordinary_choice_names(&child, depth, true)?,
                    None => ChoiceNames::default(),
                }
            } else {
                self.ordinary_head_names(&head, depth, in_tag)?
            };
            // Grouping can expose inner aliases after outer ones.
            let mut aliases = aliases;
            let tagged_alias = in_tag || head.kind() == K::SymbolPattern;
            if tagged_alias {
                aliases.sort_by_key(|(_, site)| site.text_range().start());
            }
            for (alias, site) in aliases {
                current.bind(
                    alias,
                    if tagged_alias { &site } else { &head },
                    tagged_alias,
                );
            }
            if let Some(first) = &mut first {
                if first.issue.is_none() {
                    first.issue = current.issue.or_else(|| {
                        (first.names != current.names).then(|| {
                            // Preserve the arm-level span. Inside a product,
                            // diagnose the inner choice as runtime matching does.
                            let site = if at_arm_root {
                                pat.clone()
                            } else {
                                ungroup(pat)
                            };
                            error(&site, Cause::AlternativeBindings)
                        })
                    });
                }
            } else {
                first = Some(current);
            }
        }
        first
    }

    fn ordinary_head_names(&self, head: &Node, depth: usize, in_tag: bool) -> Option<ChoiceNames> {
        let mut names = ChoiceNames::default();
        match head.kind() {
            K::StringLiteral
                if in_tag && !head.children().any(|n| n.kind() == K::StringInterpolation) =>
            {
                ()
            }
            K::ListPattern => {
                let plan = Plan::from_list(head, Vec::new()).ok()?;
                return self.ordinary_list_names(&plan, depth, in_tag);
            }
            K::ParenthesizedPattern => {
                for part in head.children() {
                    if part.kind() != K::Pattern {
                        return None;
                    }
                    names.include(self.ordinary_choice_names(&part, depth, in_tag)?, &part);
                }
            }
            K::RecordPattern => {
                for field in head.children() {
                    if in_tag && field.kind() == K::RecordPatternSpreadItem {
                        // The spread matches its child against the whole record.
                        // Its bindings share the path of the named fields.
                        let part = one(&field, K::Pattern).ok()?;
                        names.include(self.ordinary_choice_names(&part, depth, in_tag)?, &part);
                        continue;
                    }
                    let field_parts = RecordField::read(&field).ok()?;
                    if let Some(part) = field_parts.pattern {
                        names.include(self.ordinary_choice_names(&part, depth, in_tag)?, &part);
                    } else {
                        names.bind(field_parts.name, &field, in_tag);
                    }
                }
            }
            _ => {
                // The runtime scalar matcher uses the prelude after
                // declaration lookup. Only accept a common meaning.
                let atom = Atom::read(self.types_at(head), head).ok()?;
                match (atom, Atom::read(&self.lib.exports, head).ok()?) {
                    (Atom::Bind(name), Atom::Bind(other)) if name == other => {
                        names.bind(name, head, in_tag)
                    }
                    (Atom::Bit(_), Atom::Bit(_)) | (Atom::Int { .. }, Atom::Int { .. }) => (),
                    _ => return None,
                }
            }
        }
        Some(names)
    }
}

impl Driver<'_> {
    // A bare unary name in payload position can shadow the constructor
    // (as in `result::err err`). A bare nullary name is still a test.
    pub(super) fn payload_binder(&self, pat: &Node) -> Option<String> {
        let head = one(pat, K::IdentifierPattern).ok()?;
        let types = self.types_at(&head);
        let key = types.resolve(&head, None).ok()??;
        types.unary(key).then(|| identifier(&head).ok()).flatten()
    }

    // §3b.7, §5.2. A scalar operation's declared payload fixes the
    // source of a whole annotated binder, even in an unused handler.
    // The annotation is a view of that value, not a test that can miss.
    pub(super) fn operation_scalar_annotation(
        &self,
        pat: &Node,
        input: Base,
    ) -> Check<Option<(String, Base, Node)>> {
        let written = ungroup(pat);
        if !written
            .children()
            .any(|node| node.kind() == K::PatternTypeAnnotation)
        {
            return Ok(None);
        }
        let Some((mut pattern, target, ty)) =
            operation_annotation(self.types_at(&written), &written)?
        else {
            return Ok(None);
        };
        if !input.below(target) {
            // A source-defined conversion remains outside this scalar
            // view. Do not turn a potentially valid §6.5 boundary into
            // a fixed-domain mismatch merely because it is not widening.
            if self
                .casts
                .connects(self.casts.module(&ty), input.name(), target.name())
            {
                return Ok(None);
            }
            let mut issue = mismatch(&ty);
            issue.shape = Some(Box::new(ShapeMismatch {
                actual: input.name().into(),
                required: target.name().into(),
                related: None,
            }));
            return Err(issue);
        }
        Ok(Some((pattern.binders.remove(0), target, ty)))
    }

    pub(super) fn match_operation_scalar(
        &mut self,
        env: &Env,
        subject: &Data,
        pat: &Node,
        input: Base,
    ) -> Check<Match> {
        let Some((name, base, ty)) = self.operation_scalar_annotation(pat, input)? else {
            return self.match_pattern(env, subject, pat);
        };
        let value = self.case_binding(subject.clone(), base, &ty)?;
        Ok(Match {
            test: bit(true),
            bindings: BTreeMap::from([(name, value)]),
            total: true,
            optional: vec![],
            refuted: None,
        })
    }

    // An ordinary case can put a scalar view on a unary type-parameter
    // payload. Solver and coverage consult the same annotation decoder.
    pub(super) fn case_payload_annotation(
        &self,
        tag: &Tag,
        pat: &Node,
    ) -> Option<(Pattern, Base, Node)> {
        let Tag::Enum(key) = tag else {
            return None;
        };
        let types = self.types_at(pat);
        let (_, layout) = types.layout(key.owner);
        if layout[key.tag].is_none() || self.attached.variants.contains_key(tag) {
            return None;
        }
        case_annotation(types, pat).ok().flatten()
    }

    // Verify the complete matrix before specializing to the tag selected
    // by the caller. A record field or positional component may refute.
    pub(super) fn product_case(
        &mut self,
        env: &Env,
        tag: Tag,
        payload: Option<Rc<Data>>,
        block: &Node,
        site: &Node,
    ) -> Check<Data> {
        let mut candidates = Candidates::default();
        for arm in block.children().filter(|a| a.kind() == K::CaseArm) {
            let (pat, guard, _) = control::case_arm(&arm)?;
            if let Some(other) = self.nested_constructor(&ungroup(&pat))? {
                self.same_constructor(&other.tag, &tag, &pat)?;
            }
            candidates.add(&pat, vec![], guard.is_some());
        }
        candidates.check(self, site)?;
        self.caller_case(env, Data::Symbol(tag, payload), block, true)
    }

    fn same_constructor(&self, tag: &Tag, actual: &Tag, pat: &Node) -> Check<bool> {
        Ok(match (tag, actual) {
            (Tag::Enum(key), Tag::Enum(actual)) if key.owner == actual.owner => key == actual,
            (Tag::Enum(key), Tag::Ok(_) | Tag::Err)
                if self.lib.exports.owner("result") == Some(key.owner) =>
            {
                self.tag_name(tag, pat)?.1 == self.tag_name(actual, pat)?.1
            }
            (Tag::Error(id), Tag::Error(found))
                if self.effects.catalog.error_owner(*id)
                    == self.effects.catalog.error_owner(*found) =>
            {
                id == found
            }
            _ => return Err(error(pat, Cause::WrongEnum)),
        })
    }

    pub(super) fn caller_case(
        &mut self,
        env: &Env,
        subject: Data,
        block: &Node,
        covered: bool,
    ) -> Check<Data> {
        // Unpack a dynamic tuple field only when its tag is inspected.
        // Keep the existing variant origin and the arm's lexical frame.
        if let Data::Tuple(xs) = &subject {
            for arm in block.children().filter(|n| n.kind() == K::CaseArm) {
                let Some(tuple) = arm
                    .first_child()
                    .and_then(|p| ungroup(&p).first_child())
                    .filter(|p| p.kind() == K::ParenthesizedPattern && product::comma(p))
                else {
                    continue;
                };
                for (i, (item, part)) in xs.iter().zip(tuple.children()).enumerate() {
                    // An outer tag may be known while its argument is
                    // dynamic, for example err (if c: x else: y).
                    let mut parents: Vec<&Tag> = Vec::new();
                    let mut value = item;
                    let mut pattern = ungroup(&part);
                    loop {
                        let Some(Constructor {
                            tag,
                            payload: nested,
                            ..
                        }) = self.nested_constructor(&pattern)?
                        else {
                            break;
                        };
                        match value {
                            Data::Variant(slot, origin) => {
                                return self.dispatch_variant(
                                    *slot,
                                    origin.clone(),
                                    &pattern,
                                    |d, v| {
                                        let mut fields = xs.to_vec();
                                        fields[i] = parents
                                            .iter()
                                            .rev()
                                            .fold(v, |arg, &t| t.clone().build(arg));
                                        d.caller_case(
                                            env,
                                            Data::Tuple(fields.into()),
                                            block,
                                            covered,
                                        )
                                    },
                                );
                            }
                            Data::Symbol(actual, Some(arg))
                                if self.same_constructor(&tag, actual, &pattern)? =>
                            {
                                let [child] = nested.as_slice() else {
                                    break;
                                };
                                if self.payload_binder(child).is_some() {
                                    break;
                                }
                                parents.push(actual);
                                pattern = ungroup(child);
                                value = arg;
                            }
                            _ => break,
                        }
                    }
                }
            }
        }
        let arms = block
            .children()
            .filter(|n| n.kind() == K::CaseArm)
            .map(|arm| control::case_arm(&arm));
        self.caller_rows(env, subject, block, covered, arms)
    }

    // The known-tag path supplies projected patterns. Keep the ordinary
    // tests, guard order, coverage and result joins in the same routine.
    pub(super) fn caller_rows(
        &mut self,
        env: &Env,
        subject: Data,
        block: &Node,
        covered: bool,
        arms: impl Iterator<Item = Check<(Node, Option<Node>, Node)>>,
    ) -> Check<Data> {
        self.projected_rows(
            env,
            subject,
            block,
            covered,
            arms,
            None,
            ProjectedLeaf::Ordinary,
        )
    }

    pub(super) fn projected_rows(
        &mut self,
        env: &Env,
        subject: Data,
        block: &Node,
        mut covered: bool,
        arms: impl Iterator<Item = Check<(Node, Option<Node>, Node)>>,
        residual: Option<(String, Data)>,
        leaf: ProjectedLeaf,
    ) -> Check<Data> {
        let binding_leaf = leaf == ProjectedLeaf::Binding;
        let mut rows = Vec::new();
        let mut fallback = Data::Never(None);
        let mut coverage = Coverage::default();
        let view = if !binding_leaf && let Data::ListView(xs) = &subject {
            Some(xs.as_ref())
        } else {
            None
        };
        let is_list = !binding_leaf && lists::pattern::uses_list(block);
        let mut candidates = Candidates::caller_case(matches!(subject, Data::Tuple(_)));
        let boolean_fallback = matches!(subject, Data::Scalar(Base::Bool, _))
            && control::guarded_boolean_fallback(
                block
                    .children()
                    .filter(|n| n.kind() == K::CaseArm)
                    .map(|arm| {
                        control::case_arm(&arm).map_or((None, false), |(pat, guard, _)| {
                            (control::plain_boolean_pattern(&pat), guard.is_some())
                        })
                    }),
            );
        let mut arms = arms.peekable();
        while let Some(arm) = arms.next() {
            let (pat, guard, body) = arm?;
            let mut local = env.clone();
            if let Some((name, value)) = &residual
                && arms.peek().is_none()
            {
                // The runtime must not introduce a dead alternative
                // carrying a tag already discharged by this column.
                if !covered && let Err(error) = std::mem::take(&mut candidates).check(self, block) {
                    if error.cause != Cause::NonExhaustiveCase {
                        return Err(error);
                    }
                    local.insert(name.clone(), value.clone());
                    fallback = self.expr(&mut local, &body)?;
                }
                covered = true;
                break;
            }
            let annotation = match &subject {
                Data::Scalar(..) | Data::Inferred(..) | Data::Never(_) => {
                    case_annotation(self.types_at(&pat), &pat)?
                }
                _ => None,
            };
            let mut whole_list = false;
            // Only a closed tag projection can expose the raw omitted
            // payload from a symbol pattern. It is a Unit test, not a
            // whole-subject wildcard or a different constructor.
            let found = if binding_leaf {
                let head = one(&ungroup(&pat), K::IdentifierPattern)?;
                let Atom::Bind(name) = Atom::read(&self.lib.exports, &head)? else {
                    return Err(mismatch(&pat));
                };
                let bindings = if name.is_empty() {
                    BTreeMap::new()
                } else {
                    BTreeMap::from([(name, subject.clone())])
                };
                Match {
                    test: bit(true),
                    bindings,
                    total: true,
                    optional: vec![],
                    refuted: None,
                }
            } else if leaf == ProjectedLeaf::Unit && pat.kind() == K::SymbolPattern {
                if !matches!(&subject, Data::Tuple(items) if items.is_empty()) {
                    return Err(mismatch(&pat));
                }
                Match {
                    test: bit(true),
                    bindings: BTreeMap::new(),
                    total: true,
                    optional: vec![],
                    refuted: None,
                }
            } else if let Some((mut p, base, ty)) = annotation {
                let value = self.case_binding(subject.clone(), base, &ty)?;
                Match {
                    test: bit(true),
                    bindings: BTreeMap::from([(p.binders.remove(0), value)]),
                    total: true,
                    optional: vec![],
                    refuted: None,
                }
            } else if is_list || view.is_some() {
                let plans = if view.is_some() {
                    vec![Plan::view(self, &pat)?]
                } else {
                    Plan::choices(self, &pat)?
                };
                if plans.len() > 1 {
                    self.check_list_choices(&pat, &plans)?;
                }
                whole_list = view.is_none()
                    && arms.peek().is_none()
                    && guard.is_none()
                    && subject.is_sequence()
                    && matches!(plans.as_slice(), [plan] if plan.whole_binder(self));
                if whole_list {
                    self.match_pattern(env, &subject, &pat)?
                } else {
                    let (mut found, _) = self.first_choice(&pat, plans, true, |d, plan, _| {
                        d.list_choice(env, &subject, plan, &pat, guard.is_none(), &mut coverage)
                            .map(|m| (m, pat.clone()))
                    })?;
                    found.total = coverage.lengths.full();
                    covered |= found.total && guard.is_none();
                    found
                }
            } else {
                self.match_pattern(env, &subject, &pat)?
            };
            if let Some(reason) = found.refuted {
                if matches!(reason, Refuted::Length) && !covered && !is_list && guard.is_none() {
                    candidates.skipped_length(&pat, &subject, found.optional);
                }
                continue;
            }
            if !covered && (!found.total || guard.is_some()) {
                candidates.add(&pat, found.optional, guard.is_some());
            }
            let Match {
                mut test,
                bindings,
                total,
                ..
            } = found;
            for (id, value) in bindings {
                local.insert(id, value);
            }
            // product_case has already checked the matrix. A known
            // constructor with a successful unguarded pattern commits
            // here. Boxing a dead fallback would retain its closures.
            if covered
                && !binding_leaf
                && matches!(subject, Data::Symbol(..))
                && guard.is_none()
                && matches!(test, Data::Scalar(_, Expr::Literal(Value::Bit(true))))
            {
                fallback = self.expr(&mut local, &body)?;
                break;
            }
            covered |= total && guard.is_none();
            if boolean_fallback && arms.peek().is_none() {
                // The opposite bit had an unguarded arm; on this path only
                // the final bit can remain. No guard or binding is skipped.
                covered = true;
                fallback = self.expr(&mut local, &body)?;
                break;
            }
            if arms.peek().is_none()
                && total
                && guard.is_none()
                && (binding_leaf
                    || whole_list
                    || matches!(subject, Data::Scalar(..) | Data::Inferred(..))
                    || (matches!(subject, Data::Tuple(_))
                        || matches!(subject, Data::Record(None, _))
                            && one(&ungroup(&pat), K::IdentifierPattern).is_ok())
                        && Pattern::read(self.types_at(&pat), &pat)
                            .is_ok_and(|p| matches!(p.choices.as_slice(), [Atom::Bind(_)])))
                && matches!(test, Data::Scalar(_, Expr::Literal(Value::Bit(true))))
            {
                // The caller has a real fallback. Do not emit a false
                // edge past it; earlier misses enter the fallback body.
                fallback = self.expr(&mut local, &body)?;
                break;
            }
            if let Some(condition) = guard {
                let matched = self.unless(test, &pat)?;
                let gate = self.condition_expr(&mut local, &condition)?;
                self.patch(matched);
                test = self.merge(matched, gate, Data::literal(Value::Bit(false)), &condition)?;
            }
            let branch = self.unless(test, &pat)?;
            let value = self.expr(&mut local, &body)?;
            let skip = self.steps.len();
            self.steps.push(Step::Jump(usize::MAX));
            self.patch(branch);
            rows.push((branch, skip, value));
        }
        if !covered && is_list && view.is_none() {
            covered = coverage.full(self, block);
        }
        if !covered {
            // Projecting a tagged value also produces a one-column
            // matrix. Split its bits or integer intervals just as in
            // a tuple field. Guarded tests never cover a column.
            if !matches!(
                subject,
                Data::Record(..) | Data::Tuple(_) | Data::Scalar(Base::Bool | Base::Int, _)
            ) {
                return Err(error(block, Cause::NonExhaustiveCase));
            }
            candidates.check(self, block)?;
        }
        let mut result = fallback;
        for (test, skip, value) in rows.into_iter().rev() {
            self.patch(skip);
            result = self.merge(test, value, result, block)?;
        }
        Ok(result)
    }

    // Fresh.PatternChoice.commits. The success edge skips all remaining
    // tests. Only the chosen path can supply the values read by the guard.
    pub(super) fn match_pattern(&mut self, env: &Env, subject: &Data, pat: &Node) -> Check<Match> {
        let pat = &ungroup(pat);
        if lists::pattern::projected_list(pat) {
            let plans = Plan::choices(self, pat)?;
            if let [plan] = &plans[..] {
                let mut found = self.match_list(env, subject, plan, pat)?;
                // An outer list accounts for its own length separately.
                found.total &= plan.width() == (0, true);
                return Ok(found);
            }
            self.check_list_choices(pat, &plans)?;
            let mut coverage = Coverage::default();
            let (mut found, _) = self.first_choice(pat, plans, true, |d, plan, _| {
                d.list_choice(env, subject, plan, pat, true, &mut coverage)
                    .map(|m| (m, pat.clone()))
            })?;
            found.total = coverage.full(self, pat);
            return Ok(found);
        }
        if let Data::Choice(slot) = subject
            && self.nested_constructor(pat)?.is_some()
            && let Some(v) = self.stored_variant(*slot, pat)?
        {
            return self.match_pattern(env, &v, pat);
        }
        if let Data::Range(r) = subject
            && self.nested_constructor(pat)?.is_some()
        {
            return self.match_pattern(env, &self.range_value(r, pat)?, pat);
        }
        if matches!(subject, Data::Symbol(..) | Data::Variant(..))
            && !matches!(subject, Data::Symbol(Tag::Symbol(_), _))
            && let Some(constructor) = self.nested_constructor(pat)?
        {
            let mut found =
                self.match_constructor(env, subject, pat, &constructor.tag, &constructor.payload)?;
            if !found.impossible() {
                for (name, site) in constructor.aliases {
                    found.bind(name, subject.clone(), &site)?;
                }
            }
            return Ok(found);
        }
        let (mut result, disjunction) = self.first_choice(
            pat,
            alternatives(pat)?,
            false,
            |d, (head, aliases), more| {
                let mut found = d.match_head(env, subject, &head)?;
                if !found.impossible() || !more {
                    for name in aliases {
                        found.bind(name, subject.clone(), &head)?;
                    }
                }
                Ok((found, head))
            },
        )?;
        // Keep the tests for binding and control flow. Coverage of
        // this single arm also controls forwarding at the handler.
        if disjunction
            && !result.total
            && !result.impossible()
            && let Ok(p) = Pattern::read(&self.lib.exports, pat)
        {
            result.total = p.covers_alternatives(pat);
        }
        Ok(result)
    }

    // Recognize the plain scalar-tuple fragment without changing the
    // graph. Defaults, nested products, and nominal tags need their own
    // choice-sensitive obligations and stay on the existing path.
    pub(super) fn scalar_tuple_choices(&self, pat: &Node) -> Option<Vec<(Node, Vec<String>)>> {
        let pattern = ungroup(pat);
        if pattern.first_child()?.kind() != K::ParenthesizedPattern {
            return None;
        }
        let choices = alternatives(&pattern).ok()?;
        if choices.len() < 2 {
            return None;
        }
        let arity = choices[0].0.children().count();
        choices
            .iter()
            .all(|(head, _)| {
                head.kind() == K::ParenthesizedPattern
                    && product::comma(head)
                    && head.children().count() == arity
                    && head.children().all(|child| {
                        let types = self.types_at(&child);
                        // A visible constructor is not a binder. Agree
                        // with both of the existing scalar readers before
                        // choosing this path.
                        Pattern::read(types, &child).is_ok()
                            && (std::ptr::eq(types, &self.types)
                                || Pattern::read(&self.types, &child).is_ok())
                            && (std::ptr::eq(types, self.lib.exports.as_ref())
                                || Pattern::read(&self.lib.exports, &child).is_ok())
                    })
            })
            .then_some(choices)
    }

    // Guard and body are outside the selection. After a choice succeeds
    // even a false guard must not revisit later choices in this arm.
    fn first_choice<T>(
        &mut self,
        pat: &Node,
        choices: impl IntoIterator<Item = T>,
        guard_bindings: bool,
        mut visit: impl FnMut(&mut Self, T, bool) -> Check<(Match, Node)>,
    ) -> Check<(Match, bool)> {
        let mut pending = Vec::new();
        let mut choices = choices.into_iter().peekable();
        let mut result = loop {
            let choice = choices.next().ok_or_else(|| unsupported(pat))?;
            let more = choices.peek().is_some();
            let (found, head) = visit(self, choice, more)?;
            if !more {
                break found;
            }
            if found.impossible() {
                continue;
            }
            let test = self.unless(found.test, &head)?;
            let skip = self.steps.len();
            self.steps.push(Step::Jump(usize::MAX));
            self.patch(test);
            pending.push((test, skip, found.bindings, found.total, found.optional));
        };
        let disjunction = !pending.is_empty();
        for (test, skip, bindings, total, optional) in pending.into_iter().rev() {
            self.patch(skip);
            if result.impossible() {
                let Step::Unless { test: slot, .. } = self.steps[test] else {
                    unreachable!()
                };
                result = Match {
                    test: Data::Scalar(Base::Bool, Expr::Read(slot + 1)),
                    bindings,
                    total,
                    optional,
                    refuted: None,
                };
                continue;
            }
            if !bindings.keys().eq(result.bindings.keys()) {
                return Err(error(pat, Cause::AlternativeBindings));
            }
            // List projections are only initialized when their length
            // gates succeed. If every alternative misses, no choice
            // binding may be read, even while forming the joined value.
            let gate = if guard_bindings && !bindings.is_empty() {
                result.test = self.merge(test, bit(true), result.test, pat)?;
                Some(self.unless(result.test.clone(), pat)?)
            } else {
                None
            };
            for ((_, left), right) in bindings.into_iter().zip(result.bindings.values_mut()) {
                *right = self.merge(test, left, right.clone(), pat)?;
            }
            if let Some(gate) = gate {
                self.patch(gate);
            } else {
                result.test = self.merge(test, bit(true), result.test, pat)?;
            }
            result.total |= total;
            result.optional.extend(optional);
        }
        Ok((result, disjunction))
    }

    fn list_choice(
        &mut self,
        env: &Env,
        subject: &Data,
        plan: Plan,
        site: &Node,
        unguarded: bool,
        coverage: &mut Coverage,
    ) -> Check<Match> {
        let found = self.match_list(env, subject, &plan, site)?;
        if unguarded {
            // A known length mismatch has no projections. Plain
            // binders still cover their own widths (also for views).
            let total = found.total
                || found.impossible()
                    && plan.parts.iter().all(|(_, item)| {
                        self.list_rest_annotation(item)
                            .is_ok_and(|annotation| annotation.is_some())
                            || one(item, K::IdentifierPattern).is_ok_and(|head| {
                                identifier(&head)
                                    .is_ok_and(|s| !matches!(s.as_str(), "true" | "false"))
                                    && matches!(self.nested_constructor(item), Ok(None))
                            })
                    });
            coverage.add(
                plan,
                total,
                (!found.impossible()).then_some(&found.optional),
            );
        }
        Ok(found)
    }

    // ScriptFieldMatch.run. Each failed test skips the remaining
    // fields, including any effectful defaults. Read the saved tests
    // in the same order, so uninitialized later slots are never forced.
    fn match_product(
        &mut self,
        env: &Env,
        subject: &Data,
        tuple: Option<&[Data]>,
        fields: impl Iterator<Item = Node>,
    ) -> Check<Match> {
        let mut result = Match {
            test: bit(true),
            bindings: BTreeMap::new(),
            total: true,
            optional: Vec::new(),
            refuted: None,
        };
        let mut local = env.clone();
        let mut gates = Vec::new();
        for (i, field) in fields.enumerate() {
            let part = if let Some(xs) = tuple {
                if let Some((mut pattern, base, ty)) = self.tuple_case_annotation(&field)? {
                    let value = self.case_binding(xs[i].clone(), base, &ty)?;
                    Match {
                        test: bit(true),
                        bindings: BTreeMap::from([(pattern.binders.remove(0), value)]),
                        total: true,
                        optional: vec![],
                        refuted: None,
                    }
                } else {
                    self.match_pattern(&local, &xs[i], &field)?
                }
            } else if field.kind() == K::RecordPatternSpreadItem {
                self.match_pattern(&local, subject, &one(&field, K::Pattern)?)?
            } else {
                let RecordField {
                    name,
                    pattern: child,
                    default: rhs,
                } = RecordField::read(&field)?;
                let Data::Record(_, fields) = subject else {
                    unreachable!()
                };
                let source = fields.get(&name);
                let Some(item) = self.field_or(&mut local, source, rhs.as_ref(), &field)? else {
                    result.test = bit(false);
                    result.refuted = Some(Refuted::Unavailable);
                    result.total = false;
                    break;
                };
                let site = field.text_range().start().into();
                match source {
                    None => result.optional.push((site, Missing::Certain)),
                    Some(Data::Optional(_)) => result.optional.push((site, Missing::Possible)),
                    _ => {}
                }
                let item = if let Data::Optional(pair) = item {
                    result.total = false;
                    gates.push(self.unless(pair.0.clone(), &field)?);
                    pair.1.clone()
                } else {
                    item
                };
                if let Some(child) = child {
                    if let Some((mut pattern, base, ty)) = self.record_case_annotation(&child)? {
                        let value = self.case_binding(item, base, &ty)?;
                        Match {
                            test: bit(true),
                            bindings: BTreeMap::from([(pattern.binders.remove(0), value)]),
                            total: true,
                            optional: vec![],
                            refuted: None,
                        }
                    } else {
                        self.match_pattern(&local, &item, &child)?
                    }
                } else {
                    if name != "_" {
                        local.insert(name.clone(), item.clone());
                        result.bind(name, item, &field)?;
                    }
                    continue;
                }
            };
            if part.impossible() {
                result.test = bit(false);
                result.refuted = part.refuted;
                result.optional.extend(part.optional);
                result.total = false;
                break;
            }
            for (id, value) in part.bindings {
                local.insert(id.clone(), value.clone());
                result.bind(id, value, &field)?;
            }
            result.total &= part.total;
            result.optional.extend(part.optional);
            if !matches!(part.test, Data::Scalar(_, Expr::Literal(Value::Bit(true)))) {
                gates.push(self.unless(part.test, &field)?);
            }
        }
        self.finish_pattern(gates, result)
    }

    fn finish_pattern(&mut self, gates: Vec<usize>, mut result: Match) -> Check<Match> {
        let mut tests = Vec::with_capacity(gates.len());
        for gate in gates {
            self.patch(gate);
            let Step::Unless { test, .. } = self.steps[gate] else {
                unreachable!()
            };
            let fail = Expr::Branch(
                Box::new(Expr::Read(test + 1)),
                Box::new(Expr::Literal(Value::Bit(false))),
                Box::new(Expr::Literal(Value::Bit(true))),
            );
            tests.push((fail, Expr::Literal(Value::Bit(false))));
        }
        if !result.impossible() && !tests.is_empty() {
            result.test = Data::Scalar(
                Base::Bool,
                Expr::Select(tests, Box::new(Expr::Literal(Value::Bit(true)))),
            );
        }
        Ok(result)
    }

    // The first gate checks length before indexing. A failed item skips
    // the following projections, any guard, and the body.
    fn match_list(
        &mut self,
        env: &Env,
        subject: &Data,
        plan: &lists::pattern::Plan,
        pat: &Node,
    ) -> Check<Match> {
        let mut result = Match {
            test: bit(true),
            bindings: BTreeMap::new(),
            total: true,
            optional: Vec::new(),
            refuted: None,
        };
        let mut gates = Vec::new();
        let whole = subject;
        let subject = match subject {
            Data::ListView(xs) => xs.as_ref(),
            _ => subject,
        };
        // A known width can refute an arm without even constructing
        // the projections. A polymorphic [] has no payload layout.
        let known = match subject {
            Data::List(xs) => Some(xs.len()),
            Data::Sequence(i) if self.known_empty(*i) => Some(0),
            Data::Columns(xs) if self.known_empty(xs[0]) => Some(0),
            _ => None,
        };
        if known.is_some_and(|n| !plan.fits(n)) {
            result.test = bit(false);
            result.refuted = Some(Refuted::Length);
            result.total = false;
            return Ok(result);
        }
        let size = plan.length(self, subject, pat)?;
        if !matches!(subject, Data::List(_)) {
            gates.push(self.unless(plan.test(size.clone()), pat)?);
        }
        let mut local = env.clone();
        for (projection, node) in &plan.parts {
            let annotated_rest = self.list_rest_annotation(node)?;
            let value = if let Some((_, base, ty)) = &annotated_rest {
                // Resolve the shared center at the original construction
                // boundary. The slice itself retains the original handle.
                let Data::Sequence(i) = subject else {
                    return Err(mismatch(ty));
                };
                let input = Data::Sequence(self.pin_list(*i, *base, ty)?);
                plan.select(self, &input, projection, &size, node)?
            } else if matches!(projection, lists::pattern::Projection::Whole) {
                whole.clone()
            } else {
                plan.select(self, subject, projection, &size, node)?
            };
            let part = if let Some((name, _, _)) = annotated_rest {
                Match {
                    test: bit(true),
                    bindings: BTreeMap::from([(name, value)]),
                    total: true,
                    optional: vec![],
                    refuted: None,
                }
            } else {
                self.match_pattern(&local, &value, node)?
            };
            if part.impossible() {
                result.refuted = part.refuted;
                result.optional.extend(part.optional);
                result.total = false;
                break;
            }
            for (name, v) in part.bindings {
                local.insert(name.clone(), v.clone());
                result.bind(name, v, node)?;
            }
            result.total &= part.total;
            result.optional.extend(part.optional);
            if !matches!(part.test, Data::Scalar(_, Expr::Literal(Value::Bit(true)))) {
                gates.push(self.unless(part.test, node)?);
            }
        }
        if !result.impossible() {
            for (alias, site) in &plan.aliases {
                result.bind(alias.clone(), whole.clone(), site)?;
            }
        }
        self.finish_pattern(gates, result)
    }

    fn match_head(&mut self, env: &Env, subject: &Data, head: &Node) -> Check<Match> {
        let mut result = Match {
            test: bit(true),
            bindings: BTreeMap::new(),
            total: true,
            optional: Vec::new(),
            refuted: None,
        };
        match head.kind() {
            K::ParenthesizedPattern | K::RecordPattern => {
                let tuple = match (head.kind(), subject) {
                    (K::ParenthesizedPattern, Data::Tuple(items)) => {
                        if items.len() != head.children().count() {
                            return Err(error(head, Cause::Arity));
                        }
                        Some(items.as_ref())
                    }
                    (K::RecordPattern, Data::Record(None, _)) => None,
                    _ => return Err(mismatch(head)),
                };
                return self.match_product(env, subject, tuple, head.children());
            }
            K::RuleLiteral | K::RuleExpression | K::StringLiteral => {
                let subject = self.scalar_input(subject.clone(), head);
                let input = self.slot(subject.require(Base::Str, head)?);
                let rule = self.rule(env, head)?;
                if let Some(capture) = &mut self.cps {
                    capture.rule(head, &rule);
                }
                let (test, captures) = self.match_rule(env, input, rule, head)?;
                // A parser that only raises parse::expected has no
                // success payload to bind in this specialization.
                result.refuted = matches!(test, Data::Scalar(_, Expr::Literal(Value::Bit(false))))
                    .then_some(Refuted::Unavailable);
                result.test = test;
                result.total = false;
                result.bindings.extend(captures);
            }
            _ => match Atom::read(&self.lib.exports, head)? {
                Atom::Bind(id) => {
                    if !id.is_empty() {
                        result.bind(id, subject.clone(), head)?;
                    }
                }
                atom => {
                    let ty = if matches!(atom, Atom::Bit(_)) {
                        Base::Bool
                    } else {
                        Base::Int
                    };
                    let input = self.scalar_input(subject.clone(), head).require(ty, head)?;
                    result.test = Data::Scalar(Base::Bool, atom.test(|| input.clone()));
                    result.total = false;
                }
            },
        }
        Ok(result)
    }
}

// The argument of a successful tag still has its own tests and
// choices. Check their coverage and bindings together (§3b.4–6).
pub(super) fn tested_payload(arms: &Node) -> bool {
    arms.children()
        .filter(|arm| arm.kind() == K::CaseArm)
        .filter_map(|arm| arm.first_child())
        .any(|pat| {
            pat.descendants().any(|n| {
                (matches!(
                    n.kind(),
                    K::RuleLiteral
                        | K::RuleExpression
                        | K::StringLiteral
                        | K::IntegerPattern
                        | K::RangePattern
                        | K::PatternAlternationTail
                ) || n.kind() == K::IdentifierPattern
                    && matches!(plain_identifier(&n), Some("true" | "false")))
                    && n.parent().is_some_and(|parent| parent.kind() == K::Pattern)
            })
        })
}

pub(super) fn nested_arms(driver: &Driver<'_>, arms: &Node) -> bool {
    arms.children()
        .filter(|n| n.kind() == K::CaseArm)
        .filter_map(|n| n.first_child())
        .any(|pat| {
            ungroup(&pat).children().any(|p| {
                matches!(p.kind(), K::PatternMlApplicationTail | K::PatternCallTail)
                    // Skip the argument tail of the outer constructor.
                    // A selected import can remove the inner path, but
                    // it cannot turn a constructor test into a binding.
                    && p.descendants().skip(1).any(|n| match n.kind() {
                        K::PatternPathTail | K::PatternMlApplicationTail | K::PatternCallTail
                        | K::ListPattern => true,
                        K::IdentifierPattern => {
                            let types = driver.types_at(&n);
                            matches!(types.resolve(&n, None), Ok(Some(k)) if !types.unary(k))
                        }
                        _ => false,
                    })
            })
        })
}

#[cfg(test)]
mod operation_annotations {
    use super::*;

    // This checks the new entry's admission domain, rather than claiming
    // that the old lowerer can execute every non-scalar type annotation.
    #[test]
    fn operation_annotation_does_not_claim_other_pattern_shapes_or_cast_routes() {
        let prelude = Prelude::standard().unwrap();
        let mut driver = prelude.driver().unwrap();
        let arm = |root: &Node| {
            root.descendants()
                .find(|n| n.kind() == K::CaseArm)
                .and_then(|n| n.first_child())
                .unwrap()
        };
        for source in [
            "case 1: n:any -> 1",
            "case 1: n:(int,int) -> 1",
            "case 1: n:(list int) -> 1",
            "case 1: (n:(bool -> int)) -> 1",
            "case 1: _:float -> 1",
        ] {
            let root = prelude.surface(source.into()).unwrap().root;
            let pat = arm(&root);
            assert!(
                driver
                    .operation_scalar_annotation(&pat, Base::Int)
                    .unwrap()
                    .is_none(),
                "{source}"
            );
        }

        let root = prelude
            .surface("struct reading {raw:int}\ncase 1: n:reading -> 1".into())
            .unwrap()
            .root;
        let declaration = root
            .children()
            .find(|n| n.kind() == K::StructDeclaration)
            .unwrap();
        driver.declare(&declaration).unwrap();
        assert!(
            driver
                .operation_scalar_annotation(&arm(&root), Base::Int)
                .unwrap()
                .is_none()
        );

        let root = prelude
            .surface("cast(x:int): bool = false\ncase 1: n:bool -> 1".into())
            .unwrap()
            .root;
        let declaration = root
            .children()
            .find(|n| n.kind() == K::CastDeclaration)
            .unwrap();
        let pat = arm(&root);
        let mismatch = driver
            .operation_scalar_annotation(&pat, Base::Int)
            .err()
            .expect("no source-defined conversion is installed");
        assert_eq!(mismatch.cause, Cause::InconsistentTypes);
        driver.declare_casts(vec![(0, declaration)], None).unwrap();
        assert!(
            driver
                .operation_scalar_annotation(&pat, Base::Int)
                .unwrap()
                .is_none(),
            "a known source-defined conversion must remain on the existing path"
        );
    }
}
