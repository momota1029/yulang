//! Case arms that need the caller's lexical frame. A failing test
//! skips the guard, and a failing guard skips the entire body.
use super::*;

use super::super::branch::decision::pattern::{
    Atom, Pattern, alternatives, binding_alternatives, case_annotation, ungroup,
};
use lists::pattern::{Coverage, Plan};
use std::collections::{BTreeMap, BTreeSet};
mod coverage;
pub(super) use coverage::Candidates;

#[derive(Clone, Copy, PartialEq)]
pub(super) enum Missing {
    // An open path is mandatory exactly when every arm reads it
    // without a default. Explicit declarations take precedence.
    Inferred,
    Possible,
    Certain,
}

pub(super) type Optional = Vec<(u32, Missing)>;

pub(super) struct Match {
    pub test: Data,
    pub bindings: BTreeMap<String, Data>,
    pub total: bool,
    pub optional: Optional,
    // A missing key has no value to bind on this producer. A literal
    // test that happens to be false still participates in coverage.
    missing: bool,
}

fn bit(b: bool) -> Data {
    Data::literal(Value::Bit(b))
}

impl Match {
    pub(super) fn impossible(&self) -> bool {
        self.missing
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

const CHOICE_CHECK_DEPTH: usize = 128;

impl Driver<'_> {
    // §3b.6. A guard and its body have one lexical interface, even
    // when a particular subject can never match an alternative.
    pub(super) fn check_ordinary_choice(&self, pat: &Node) -> Check<()> {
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

    // A list arm is recognized only at the root by the ordinary case
    // dispatcher. Use the same front, rest, and back subpatterns as the
    // runtime, without pretending that a list nested in a product works.
    fn ordinary_list_names(&self, plan: &Plan) -> Option<ChoiceNames> {
        let mut names = ChoiceNames::default();
        for (_, part) in &plan.parts {
            names.include(
                self.ordinary_choice_names(part, CHOICE_CHECK_DEPTH - 1, false)?,
                part,
            );
        }
        for (alias, site) in &plan.aliases {
            names.bind(alias.clone(), site, false);
        }
        Some(names)
    }

    fn check_list_choices(&self, pat: &Node, plans: &[Plan]) -> Check<()> {
        let mut first = None;
        for plan in plans {
            let Some(names) = self.ordinary_list_names(plan) else {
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
    // parser captures or spread patterns. The expression supplying a record
    // default is not part of the containing arm’s binder interface.
    fn ordinary_choice_names(&self, pat: &Node, depth: usize, in_tag: bool) -> Option<ChoiceNames> {
        let at_arm_root = depth == CHOICE_CHECK_DEPTH;
        let depth = depth.checked_sub(1)?;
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

    // A constructor inside a product uses the same declaration identity
    // as a top-level nominal pattern, including imported short names.
    pub(super) fn nested_constructor(&self, pat: &Node) -> Check<Option<(Tag, Vec<Node>)>> {
        let mut parts = pat.children().peekable();
        let Some(head) = parts.next_if(|n| n.kind() == K::IdentifierPattern) else {
            return Ok(None);
        };
        let path = parts
            .next_if(|n| n.kind() == K::PatternPathTail)
            .map(|tail| {
                linked::member(
                    identifier(&head)?,
                    tail,
                    std::iter::from_fn(|| parts.next_if(|n| n.kind() == K::PatternPathTail)),
                )
            })
            .transpose()?;
        let mut payload = Vec::new();
        if let Some(call) = parts.next_if(|p| p.kind() == K::PatternCallTail) {
            for arg in call.children() {
                if arg.kind() != K::Pattern {
                    return Err(unsupported(&arg));
                }
                payload.push(arg);
            }
            if payload.is_empty() {
                return Err(error(pat, Cause::Arity));
            }
        } else {
            while let Some(arg) = parts.next_if(|p| p.kind() == K::PatternMlApplicationTail) {
                payload.push(one(&arg, K::Pattern)?);
            }
        }
        if parts.next().is_some()
            || (payload.is_empty()
                && path.is_none()
                && !tokens(&head).any(|t| t.kind() == K::Identifier))
        {
            return Ok(None);
        }
        let types = self.types_at(&head);
        let tag = if let Some((owner, leaf)) = path {
            let variant = identifier(&leaf)?;
            if let Some(id) = types.owner(&owner) {
                Tag::Enum(
                    types
                        .constructor(id, &variant)
                        .ok_or_else(|| error(&leaf, Cause::Unknown(variant)))?,
                )
            } else {
                let catalog = &self.effects.catalog;
                let id = catalog
                    .operation(&owner, &variant, &head)?
                    .filter(|&id| catalog.is_error_variant(id))
                    .ok_or_else(|| error(&head, Cause::Unknown(owner)))?;
                Tag::Error(id)
            }
        } else {
            match types.resolve(&head, None)? {
                Some(key) => Tag::Enum(key),
                None if payload.is_empty() => return Ok(None),
                None => return Err(error(&head, Cause::Unknown(identifier(&head)?))),
            }
        };
        let arity = match &tag {
            Tag::Enum(key) if types.view_branch(*key) => 2,
            Tag::Enum(key) => self
                .attached
                .variants
                .get(&tag)
                .map(|name| &self.shapes[name])
                .filter(|shape| shape.positional)
                .map_or_else(
                    || usize::from(types.unary(*key)),
                    |shape| shape.ordered.len(),
                ),
            Tag::Error(id) => usize::from(!self.effects.catalog.nullary(*id)),
            _ => unreachable!(),
        };
        if arity != payload.len() {
            return Err(error(pat, Cause::Arity));
        }
        Ok(Some((tag, payload)))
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
            if let Some((other, _)) = self.nested_constructor(&pat)? {
                self.same_constructor(&tag, &other, &pat)?;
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
        mut covered: bool,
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
                        let Some((tag, nested)) = self.nested_constructor(&pattern)? else {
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
        let mut rows = Vec::new();
        let mut fallback = Data::Never(None);
        let mut coverage = Coverage::default();
        let view = if let Data::ListView(xs) = &subject {
            Some(xs.as_ref())
        } else {
            None
        };
        let is_list = lists::pattern::uses_list(block);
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
        let mut arms = block
            .children()
            .filter(|n| n.kind() == K::CaseArm)
            .peekable();
        while let Some(arm) = arms.next() {
            let (pat, guard, body) = control::case_arm(&arm)?;
            let mut local = env.clone();
            let annotation = match &subject {
                Data::Scalar(..) | Data::Inferred(..) | Data::Never(_) => {
                    case_annotation(self.types_at(&pat), &pat)?
                }
                _ => None,
            };
            let mut whole_list = false;
            let found = if let Some((mut p, base, ty)) = annotation {
                let value = self.case_binding(subject.clone(), base, &ty)?;
                Match {
                    test: bit(true),
                    bindings: BTreeMap::from([(p.binders.remove(0), value)]),
                    total: true,
                    optional: vec![],
                    missing: false,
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
                    && matches!(
                        subject,
                        Data::List(_) | Data::Packed(_) | Data::Sequence(_) | Data::Columns(_)
                    )
                    && matches!(plans.as_slice(), [plan] if plan.whole_binder(self));
                if whole_list {
                    self.match_pattern(env, &subject, &pat)?
                } else {
                    if view.is_none() && guard.is_none() {
                        for plan in &plans {
                            coverage.add_bit(self, plan);
                        }
                    }
                    let (mut found, _) = self.first_choice(&pat, plans, |d, plan, _| {
                        d.list_choice(
                            env,
                            &subject,
                            &plan,
                            &pat,
                            guard.is_none(),
                            &mut coverage.lengths,
                        )
                        .map(|m| (m, pat.clone()))
                    })?;
                    found.total = coverage.lengths.full();
                    covered |= found.total && guard.is_none();
                    found
                }
            } else {
                self.match_pattern(env, &subject, &pat)?
            };
            if found.impossible() {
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
                && (whole_list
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
            covered = coverage.full();
        }
        if !covered {
            if !matches!(subject, Data::Record(..) | Data::Tuple(_)) {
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
        if let Data::Range(r) = subject
            && self.nested_constructor(pat)?.is_some()
        {
            return self.match_pattern(env, &self.range_value(r, pat)?, pat);
        }
        if let Data::Symbol(actual, value) = subject
            && !matches!(actual, Tag::Symbol(_))
            && let Some((tag, pattern)) = self.nested_constructor(pat)?
        {
            let matched = self.same_constructor(&tag, actual, pat)?;
            if matched && let Some(payload) = value {
                let [arg] = pattern.as_slice() else {
                    let Data::Tuple(items) = payload.as_ref() else {
                        return Err(mismatch(pat));
                    };
                    if items.len() != pattern.len() {
                        return Err(error(pat, Cause::Arity));
                    }
                    return self.match_product(env, payload, Some(items), pattern.into_iter());
                };
                if let Some(name) = self.payload_binder(arg) {
                    return Ok(Match {
                        test: bit(true),
                        bindings: BTreeMap::from([(name, payload.as_ref().clone())]),
                        total: true,
                        optional: vec![],
                        missing: false,
                    });
                }
                return self.match_pattern(env, payload, arg);
            }
            return Ok(Match {
                test: bit(matched),
                bindings: BTreeMap::new(),
                total: matched,
                optional: vec![],
                missing: !matched,
            });
        }
        let (mut result, disjunction) =
            self.first_choice(pat, alternatives(pat)?, |d, (head, aliases), more| {
                let mut found = d.match_head(env, subject, &head)?;
                if !found.impossible() || !more {
                    for name in aliases {
                        found.bind(name, subject.clone(), &head)?;
                    }
                }
                Ok((found, head))
            })?;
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
                    missing: false,
                };
                continue;
            }
            if !bindings.keys().eq(result.bindings.keys()) {
                return Err(error(pat, Cause::AlternativeBindings));
            }
            for ((_, left), right) in bindings.into_iter().zip(result.bindings.values_mut()) {
                *right = self.merge(test, left, right.clone(), pat)?;
            }
            result.test = self.merge(test, bit(true), result.test, pat)?;
            result.total |= total;
            result.optional.extend(optional);
        }
        Ok((result, disjunction))
    }

    fn list_choice(
        &mut self,
        env: &Env,
        subject: &Data,
        plan: &Plan,
        site: &Node,
        unguarded: bool,
        lengths: &mut lists::pattern::LengthSet,
    ) -> Check<Match> {
        let inspected = if let Data::ListView(xs) = subject {
            xs.as_ref()
        } else {
            subject
        };
        if let Data::List(xs) = inspected
            && !plan.fits(xs.len())
        {
            // A concrete failure must not emit payload reads. An
            // unguarded irrefutable choice still covers its own length.
            if unguarded
                && plan.parts.iter().all(|(_, item)| {
                    one(item, K::IdentifierPattern).is_ok_and(|head| {
                        identifier(&head).is_ok_and(|s| !matches!(s.as_str(), "true" | "false"))
                            && matches!(self.nested_constructor(item), Ok(None))
                    })
                })
            {
                lengths.add(plan);
            }
            return Ok(Match {
                test: bit(false),
                bindings: BTreeMap::new(),
                total: false,
                optional: Vec::new(),
                missing: true,
            });
        }
        let found = self.match_list(env, subject, plan, site)?;
        if found.total && unguarded {
            lengths.add(plan);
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
            missing: false,
        };
        let mut local = env.clone();
        let mut gates = Vec::new();
        for (i, field) in fields.enumerate() {
            let part = if let Some(xs) = tuple {
                self.match_pattern(&local, &xs[i], &field)?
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
                    result.missing = true;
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
                    self.match_pattern(&local, &item, &child)?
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
                result.missing = true;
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
            missing: false,
        };
        let mut gates = Vec::new();
        let whole = subject;
        let subject = match subject {
            Data::ListView(xs) => xs.as_ref(),
            _ => subject,
        };
        let size = plan.length(self, subject, pat)?;
        if !matches!(subject, Data::List(_)) {
            gates.push(self.unless(plan.test(size.clone()), pat)?);
        }
        let mut local = env.clone();
        for (projection, node) in &plan.parts {
            let value = if matches!(projection, lists::pattern::Projection::Whole) {
                whole.clone()
            } else {
                plan.select(self, subject, projection, &size, node)?
            };
            let part = self.match_pattern(&local, &value, node)?;
            if part.impossible() {
                result.missing = true;
                result.total = false;
                break;
            }
            for (name, v) in part.bindings {
                local.insert(name.clone(), v.clone());
                result.bind(name, v, node)?;
            }
            result.total &= part.total;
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
            missing: false,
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
                result.missing = matches!(test, Data::Scalar(_, Expr::Literal(Value::Bit(false))));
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

pub(super) fn nested_arms(arms: &Node) -> bool {
    arms.children()
        .filter(|n| n.kind() == K::CaseArm)
        .filter_map(|n| n.first_child())
        .any(|pat| {
            pat.children().any(|p| {
                matches!(p.kind(), K::PatternMlApplicationTail | K::PatternCallTail)
                    && p.descendants().any(|n| n.kind() == K::PatternPathTail)
            })
        })
}
