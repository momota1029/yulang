//! A directly constructed structural tag exposes a known payload.
//! Project the rows, not their tests or bindings, into the ordinary case matrix.
use super::super::super::branch::decision::pattern::{self, Atom, Pattern};
use super::*;

pub(in super::super) enum Route {
    Tuple,
    Record,
    Binding {
        coverage: Check<()>,
    },
    Unit {
        implicit: bool,
        coverage: Check<()>,
    },
    Scalar {
        // Only literal tests constrain this domain. An annotation
        // creates a separate view of the original payload in its arm.
        base: Option<Base>,
        annotated: bool,
        coverage: Check<()>,
    },
}

pub(in super::super) struct Case {
    labels: Vec<String>,
    pub(in super::super) argument: Node,
    pub(in super::super) arms: Vec<(Node, Option<Node>, Node)>,
    pub(in super::super) route: Route,
}

// Recognize only syntactically constructed tags. An omitted payload
// remains distinct in the constructor; only the elimination plan
// interprets it as Unit.
fn written_tag(subject: &Node) -> Option<(String, Option<Node>)> {
    let mut expr = subject.clone();
    loop {
        match expr.kind() {
            K::SymbolExpression => return Some((identifier(&expr).ok()?, None)),
            K::ParenthesizedExpression if !product::comma(&expr) => {}
            K::OperatorChain => {
                let mut parts = expr.children();
                let head = parts.next()?;
                if head.kind() == K::SymbolExpression
                    && let Some(tail) = parts.next()
                {
                    if parts.next().is_some() || !matches!(tail.kind(), K::MlArgument | K::CallTail)
                    {
                        return None;
                    }
                    let argument = if tail.kind() == K::CallTail && tail.first_child().is_none() {
                        None
                    } else {
                        Some(single(&tail).ok()?)
                    };
                    return Some((identifier(&head).ok()?, argument));
                }
            }
            _ => return None,
        }
        expr = single(&expr).ok()?;
    }
}

fn tagged_argument(subject: &Node) -> Option<(String, Node)> {
    let (label, argument) = written_tag(subject)?;
    Some((label, argument?))
}

fn written_tuple(argument: &Node) -> Option<Node> {
    let mut tuple = argument.clone();
    loop {
        match tuple.kind() {
            K::ParenthesizedExpression if product::comma(&tuple) => {
                return tuple.first_child().is_some().then_some(tuple);
            }
            K::ParenthesizedExpression | K::OperatorChain => tuple = single(&tuple).ok()?,
            _ => return None,
        }
    }
}

// Follow only tuple nodes that the pattern opens. A binder still names
// the original subtree, not a reconstructed or flattened tuple.
fn tuple_leaves(head: &Node, tuple: &Node) -> Option<Vec<Node>> {
    fn children(head: &Node, tuple: &Node) -> Option<Vec<(Node, Node)>> {
        if head.children().count() != tuple.children().count() {
            return None;
        }
        Some(head.children().zip(tuple.children()).collect())
    }
    let mut pending = children(head, tuple)?;
    pending.reverse();
    let mut leaves = Vec::new();
    while let Some((pat, value)) = pending.pop() {
        if annotated_field_head(&pat).is_none() {
            let inner = single(&pattern::ungroup(&pat)).ok()?;
            if inner.kind() == K::ParenthesizedPattern && product::comma(&inner) {
                pending.extend(children(&inner, &written_tuple(&value)?)?.into_iter().rev());
                continue;
            }
        }
        leaves.push(pat);
    }
    Some(leaves)
}

// The record route uses only a literal with fixed, explicitly named
// fields. A spread, duplicate or computed shape retains the old path.
fn record_keys(argument: &Node) -> Option<rustc_hash::FxHashSet<String>> {
    let mut record = argument.clone();
    loop {
        match record.kind() {
            K::BracedStatementBlockExpression if product::record_literal(&record) => break,
            K::ParenthesizedExpression if !product::comma(&record) => {}
            K::OperatorChain => {}
            _ => return None,
        }
        record = single(&record).ok()?;
    }
    let mut keys = rustc_hash::FxHashSet::default();
    for stmt in super::super::super::acts::statements(&record) {
        let (key, _) = product::entry(&stmt).ok()?;
        if !keys.insert(key?) {
            return None;
        }
    }
    (!keys.is_empty()).then_some(keys)
}

// Only required fields known to be present can use the projected record
// matrix. Shorthand fields bind their name; explicit fields have the same
// leaf patterns as ordinary scalar matching.
fn record_parts(head: &Node, keys: &rustc_hash::FxHashSet<String>) -> Option<Vec<Node>> {
    let mut seen = rustc_hash::FxHashSet::default();
    let mut parts = Vec::new();
    for field in head.children() {
        if field.kind() != K::RecordPatternField {
            return None;
        }
        let name = identifier(&field).ok()?;
        if !keys.contains(&name) || !seen.insert(name) {
            return None;
        }
        let mut children = field.children();
        if let Some(pat) = children.next() {
            if pat.kind() != K::Pattern || children.next().is_some() {
                return None;
            }
            parts.push(pat);
        }
    }
    Some(parts)
}

// Only the immutable syntax is shared by all consumers of an annotated
// field. Resolution and inferred values are deliberately not cached.
type Row = (Node, Option<Node>, Node);

fn project_rows(label: &str, block: &Node) -> Option<Vec<Row>> {
    project(
        label,
        block
            .children()
            .filter(|n| n.kind() == K::CaseArm)
            .map(|row| case_arm(&row).ok())
            .collect::<Option<Vec<_>>>()?,
        false,
    )
}

// Project a known shell only if each row opens this exact tag, or is
// an anonymous wildcard at the current depth. A binding or alias of
// an intermediate tagged value cannot be replaced with its leaf.
fn project(label: &str, rows: Vec<Row>, unit: bool) -> Option<Vec<Row>> {
    let mut projected = Vec::with_capacity(rows.len());
    for (pat, guard, body) in rows {
        let pat = pattern::ungroup(&pat);
        let payload = if one(&pat, K::IdentifierPattern)
            .is_ok_and(|h| identifier(&h).as_deref() == Ok("_"))
        {
            pat
        } else {
            let mut nodes = pat.children();
            let head = nodes.next()?;
            if head.kind() != K::SymbolPattern || identifier(&head).ok()? != label {
                return None;
            }
            match nodes.next() {
                None if unit => head,
                Some(tail)
                    if nodes.next().is_none()
                        && matches!(
                            tail.kind(),
                            K::PatternCallTail | K::PatternMlApplicationTail
                        ) =>
                {
                    one(&tail, K::Pattern).ok()?
                }
                _ => return None,
            }
        };
        projected.push((payload, guard, body));
    }
    Some(projected)
}

fn nested_test(rows: &[Row]) -> bool {
    rows.iter().any(|(pat, _, _)| {
        pattern::ungroup(pat)
            .first_child()
            .is_some_and(|head| head.kind() == K::SymbolPattern)
    })
}

fn unit_pattern(pat: &Node) -> bool {
    pat.kind() == K::SymbolPattern
        || one(&pattern::ungroup(pat), K::ParenthesizedPattern)
            .is_ok_and(|head| head.first_child().is_none() && !product::comma(&head))
}

// The admission probe is syntactic. In particular a named annotation
// that fails to resolve is still checked rather than dropping its arm.
fn annotated_field_head(pat: &Node) -> Option<Node> {
    let pat = pattern::ungroup(pat);
    let mut parts = pat.children();
    let head = parts.next().filter(|n| n.kind() == K::IdentifierPattern)?;
    let ann = parts
        .next()
        .filter(|n| n.kind() == K::PatternTypeAnnotation)?;
    let ty = super::super::super::aliases::ungroup_source(one(&ann, K::TypeExpression).ok()?);
    (parts.next().is_none() && ty.first_child().is_none()).then_some(head)
}

pub(in super::super) fn annotated_fields(
    subject: &Node,
    block: &Node,
) -> Option<rustc_hash::FxHashSet<Node>> {
    let (label, argument) = tagged_argument(subject)?;
    let tuple = written_tuple(&argument);
    let keys = record_keys(&argument);
    let mut annotated = rustc_hash::FxHashSet::default();
    for (pat, _, _) in project_rows(&label, block)? {
        let head = single(&pattern::ungroup(&pat)).ok()?;
        let fields = if head.kind() == K::ParenthesizedPattern && product::comma(&head) {
            tuple_leaves(&head, tuple.as_ref()?)?
        } else if head.kind() == K::RecordPattern {
            record_parts(&head, keys.as_ref()?)?
        } else if head.kind() == K::IdentifierPattern
            && !matches!(identifier(&head).ok()?.as_str(), "true" | "false")
        {
            continue;
        } else {
            return None;
        };
        for field in fields {
            if annotated_field_head(&field).is_some() {
                annotated.insert(field);
            } else {
                let leaf = single(&pattern::ungroup(&field)).ok()?;
                if !matches!(
                    leaf.kind(),
                    K::IdentifierPattern | K::IntegerPattern | K::RangePattern
                ) {
                    return None;
                }
            }
        }
    }
    (!annotated.is_empty()).then_some(annotated)
}

impl Case {
    // Every row must use the known tag or an anonymous whole-subject
    // wildcard. No other tag's binders enter the payload matrix.
    pub(in super::super) fn read(d: &Driver<'_>, subject: &Node, block: &Node) -> Option<Self> {
        let (label, mut argument) = tagged_argument(subject)?;
        let mut rows = project_rows(&label, block)?;
        let mut labels = vec![label];
        // The recursive projection is admitted only for an explicitly
        // constructed closed chain. No possible tag is inferred from a
        // pattern, and no intermediate binding is redirected to a leaf.
        let mut unit = None;
        while nested_test(&rows) {
            if labels.len() >= patterns::CHOICE_CHECK_DEPTH {
                return None;
            }
            let (label, child) = written_tag(&argument)?;
            let implicit = child.is_none();
            let terminal_unit =
                implicit || child.as_ref().is_some_and(|node| unit_result(node.clone()));
            rows = project(&label, rows, terminal_unit)?;
            labels.push(label);
            if terminal_unit {
                if let Some(child) = child {
                    argument = child;
                }
                unit = Some(implicit);
                break;
            }
            argument = child?;
        }
        let nested = labels.len() > 1;
        let atom = |head: &Node| {
            let a = Atom::read(d.types_at(head), head).ok()?;
            let b = Atom::read(&d.lib.exports, head).ok()?;
            (std::mem::discriminant(&a) == std::mem::discriminant(&b)).then_some(a)
        };
        if let Some(implicit) = unit {
            for (pat, _, _) in &rows {
                if !unit_pattern(pat) {
                    let head = single(&pattern::ungroup(pat)).ok()?;
                    if !matches!(atom(&head)?, Atom::Bind(_))
                        || !matches!(Atom::read(&d.types, &head).ok()?, Atom::Bind(_))
                    {
                        return None;
                    }
                }
            }
            let coverage = if rows.iter().any(|(_, guard, _)| guard.is_none()) {
                Ok(())
            } else {
                Err(error(block, Cause::NonExhaustiveCase))
            };
            return Some(Self {
                labels,
                argument,
                arms: rows,
                route: Route::Unit { implicit, coverage },
            });
        }
        let tuple = written_tuple(&argument);
        let record_keys = record_keys(&argument);
        let mut destructures_tuple = false;
        let mut destructures_record = false;
        let mut scalar_base = None;
        let mut annotated = false;
        let mut annotation_error = None;
        let mut scalar_patterns = Vec::new();
        let mut arms = Vec::new();
        for (projected, guard, body) in rows {
            if annotated_field_head(&projected).is_some() {
                if nested {
                    return None;
                }
                annotated = true;
                // §3b.7. This is an irrefutable scalar binder, not
                // a test of the declared type. Retain a malformed
                // annotation diagnostic even on a dormant arm.
                match pattern::case_annotation(d.types_at(&projected), &projected) {
                    Ok(Some((pat, _, _))) => scalar_patterns.push((pat, guard.is_some())),
                    Ok(None) => return None,
                    Err(issue) => {
                        annotation_error.get_or_insert(issue);
                    }
                }
                arms.push((projected, guard, body));
                continue;
            }
            let head = single(&pattern::ungroup(&projected)).ok()?;
            if head.kind() == K::ParenthesizedPattern && product::comma(&head) {
                if nested {
                    return None;
                }
                for part in tuple_leaves(&head, tuple.as_ref()?)? {
                    // Resolve an admitted annotation in the ordinary
                    // checker, even if its name or type is invalid.
                    if annotated_field_head(&part).is_none() {
                        let leaf = single(&pattern::ungroup(&part)).ok()?;
                        let chosen = atom(&leaf)?;
                        let ordinary = Atom::read(&d.types, &leaf).ok()?;
                        if std::mem::discriminant(&chosen) != std::mem::discriminant(&ordinary) {
                            return None;
                        }
                    }
                }
                destructures_tuple = true;
            } else if head.kind() == K::RecordPattern {
                if nested {
                    return None;
                }
                for part in record_parts(&head, record_keys.as_ref()?)? {
                    if annotated_field_head(&part).is_none() {
                        let leaf = single(&pattern::ungroup(&part)).ok()?;
                        let a = atom(&leaf)?;
                        let b = Atom::read(&d.types, &leaf).ok()?;
                        if std::mem::discriminant(&a) != std::mem::discriminant(&b) {
                            return None;
                        }
                    }
                }
                destructures_record = true;
            } else {
                let base = match atom(&head)? {
                    Atom::Bind(_) => {
                        if (record_keys.is_some() || tuple.is_some())
                            && !matches!(Atom::read(&d.types, &head).ok()?, Atom::Bind(_))
                        {
                            return None;
                        }
                        None
                    }
                    Atom::Bit(_) => Some(Base::Bool),
                    Atom::Int { .. } => Some(Base::Int),
                };
                if let Some(base) = base {
                    scalar_base.get_or_insert(base);
                }
                let pattern = Pattern::read(d.types_at(&projected), &projected).ok()?;
                scalar_patterns.push((pattern, guard.is_some()));
            }
            arms.push((projected, guard, body));
        }
        let route = if !nested
            && (destructures_record
                || (record_keys.is_some()
                    && scalar_base.is_none()
                    && !annotated
                    && !destructures_tuple))
        {
            if destructures_tuple || scalar_base.is_some() || annotated {
                return None;
            }
            Route::Record
        } else if !nested
            && (destructures_tuple
                || (record_keys.is_none()
                    && !annotated
                    && scalar_base.is_none()
                    && tuple.as_ref().is_some_and(|tuple| {
                        tuple
                            .children()
                            .any(|child| written_tuple(&child).is_some())
                    })))
        {
            if scalar_base.is_some() || annotated {
                return None;
            }
            Route::Tuple
        } else {
            // The ordinary graph pass reads scalar patterns using this
            // scope. Do not choose the projected path if name lookup would
            // disagree with either of the other two readers.
            for (pat, _, _) in &arms {
                if annotated_field_head(pat).is_some() {
                    // The source and execution check the annotation
                    // in the declaration scope returned above.
                    continue;
                }
                let head = single(&pattern::ungroup(pat)).ok()?;
                let a = Atom::read(d.types_at(&head), &head).ok()?;
                let b = Atom::read(&d.types, &head).ok()?;
                if std::mem::discriminant(&a) != std::mem::discriminant(&b) {
                    return None;
                }
            }
            let coverage = annotation_error.map_or_else(
                || {
                    pattern::cover(
                        block,
                        scalar_patterns.iter().map(|(pat, guard)| (pat, *guard)),
                    )
                },
                Err,
            );
            // A plain binder has no scalar domain. Keep its original
            // leaf, including a list, closure, nominal value or any.
            if nested && scalar_base.is_none() {
                Route::Binding { coverage }
            } else {
                Route::Scalar {
                    base: scalar_base,
                    annotated,
                    coverage,
                }
            }
        };
        Some(Self {
            labels,
            argument,
            arms,
            route,
        })
    }

    pub(in super::super) fn nested(&self) -> bool {
        self.labels.len() > 1
    }

    pub(in super::super) fn requires_matrix(&self) -> bool {
        self.labels.len() > 1
            || matches!(
                self.route,
                Route::Tuple
                    | Route::Record
                    | Route::Unit { .. }
                    | Route::Binding { .. }
                    | Route::Scalar { base: Some(_), .. }
                    | Route::Scalar {
                        annotated: true,
                        ..
                    }
            )
    }

    // Binder-only scalar cases also compile every arm. On arbitrary
    // payload shapes (closures, references, lists) retain tag_arms and
    // its existing binding machinery.
    pub(super) fn needs_lowering(&self, subject: &Data) -> bool {
        self.requires_matrix()
            || matches!(
                subject,
                Data::Symbol(Tag::Symbol(_), Some(value))
                    if matches!(value.as_ref(), Data::Scalar(..) | Data::Inferred(..))
            )
    }

    pub(super) fn lower(
        self,
        d: &mut Driver<'_>,
        env: &Env,
        subject: Data,
        block: &Node,
    ) -> Check<Data> {
        let nested = self.labels.len() > 1;
        let unit = matches!(self.route, Route::Unit { .. });
        let mut payload = subject;
        for (i, expected) in self.labels.iter().enumerate() {
            let Data::Symbol(Tag::Symbol(label), value) = payload else {
                return if matches!(payload, Data::Never(_)) {
                    Ok(payload)
                } else {
                    Err(mismatch(block))
                };
            };
            if &label != expected {
                return Err(mismatch(block));
            }
            payload = match value {
                Some(value) => Rc::unwrap_or_clone(value),
                None if unit && i + 1 == self.labels.len() => Data::unit(),
                None => return Err(mismatch(block)),
            };
        }
        match self.route {
            Route::Binding { coverage } => {
                coverage?;
                if matches!(payload, Data::Never(_)) {
                    return Ok(payload);
                }
                // The binding's value is not an ascription. Share a
                // computed scalar once, but retain other representations.
                let payload = match payload {
                    Data::Scalar(base, expr)
                        if !matches!(expr, Expr::Literal(_) | Expr::Read(_)) =>
                    {
                        d.store(base, expr)
                    }
                    Data::Inferred(expr, base)
                        if !matches!(expr, Expr::Literal(_) | Expr::Read(_)) =>
                    {
                        Data::Inferred(d.push(expr, Event::Private), base)
                    }
                    original => original,
                };
                d.projected_rows(
                    env,
                    payload,
                    block,
                    true,
                    self.arms.into_iter().map(Ok),
                    None,
                    patterns::ProjectedLeaf::Binding,
                )
            }
            Route::Unit { coverage, .. } => {
                coverage?;
                if matches!(payload, Data::Never(_)) {
                    return Ok(payload);
                }
                if !matches!(&payload, Data::Tuple(items) if items.is_empty()) {
                    return Err(mismatch(&self.argument));
                }
                d.projected_rows(
                    env,
                    payload,
                    block,
                    true,
                    self.arms.into_iter().map(Ok),
                    None,
                    patterns::ProjectedLeaf::Unit,
                )
            }
            Route::Tuple => {
                d.caller_rows(env, payload, block, false, self.arms.into_iter().map(Ok))
            }
            Route::Record => {
                if matches!(payload, Data::Never(_)) {
                    return Ok(payload);
                }
                if !matches!(payload, Data::Record(None, _)) {
                    return Err(mismatch(&self.argument));
                }
                d.caller_rows(env, payload, block, false, self.arms.into_iter().map(Ok))
            }
            Route::Scalar {
                base,
                annotated,
                coverage,
            } => {
                coverage?;
                let raw = d.scalar_input(payload, &self.argument);
                if matches!(raw, Data::Never(_)) {
                    return Ok(raw);
                }
                if annotated && !matches!(raw, Data::Scalar(..) | Data::Inferred(..)) {
                    return Err(mismatch(&self.argument));
                }
                if nested && !matches!(raw, Data::Scalar(..) | Data::Inferred(..)) {
                    return Err(unsupported(&self.argument));
                }
                // The subject has already run once. Multiple tests and
                // binders share its value, including a computed expression.
                let payload = if let Some(base) = base {
                    let expr = raw.require(base, &self.argument)?;
                    if matches!(expr, Expr::Literal(_) | Expr::Read(_)) {
                        Data::Scalar(base, expr)
                    } else {
                        d.store(base, expr)
                    }
                } else {
                    match raw {
                        Data::Scalar(base, expr)
                            if !matches!(expr, Expr::Literal(_) | Expr::Read(_)) =>
                        {
                            d.store(base, expr)
                        }
                        Data::Inferred(expr, base)
                            if !matches!(expr, Expr::Literal(_) | Expr::Read(_)) =>
                        {
                            Data::Inferred(d.push(expr, Event::Private), base)
                        }
                        other => other,
                    }
                };
                // Compile every arm, not just a prefix reaching coverage.
                // This retains dormant diagnostics even when row inference
                // could not finish a body. The ordinary branch chain only
                // executes the selected guard and body. Coverage proves
                // that its unmatched edge can never be reached.
                d.caller_rows(env, payload, block, true, self.arms.into_iter().map(Ok))
            }
        }
    }
}
