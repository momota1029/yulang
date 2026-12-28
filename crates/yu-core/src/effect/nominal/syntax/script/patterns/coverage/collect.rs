//! Flatten a product without distributing choices in separate fields.
//! Each default is checked against its own descendant tests.
use super::*;

pub(super) fn tests(
    d: &Driver<'_>,
    pat: &Node,
    path: &mut Vec<Field>,
    row: &mut Vec<Test>,
    case_payload_annotations: bool,
) -> Check<bool> {
    if let Ok(group) = one(pat, K::ParenthesizedPattern)
        && !product::comma(&group)
        && let Ok(inner) = one(&group, K::Pattern)
    {
        return tests(d, &inner, path, row, case_payload_annotations);
    }
    if lists::pattern::projected_list(pat) {
        let plans = Plan::choices(d, pat)?;
        if let [plan] = plans.as_slice() {
            return list(d, plan, path, row);
        }
        let mut alternatives = Vec::new();
        for plan in plans {
            let mut branch = Vec::new();
            if !list(d, &plan, path, &mut branch)? {
                return Ok(false);
            }
            branch.sort_unstable_by(|a, b| a.path.cmp(&b.path));
            if branch.windows(2).any(|pair| pair[0].path == pair[1].path) {
                return Ok(false);
            }
            alternatives.push(branch);
        }
        path.push(Field::Length);
        let mut choice = Test::new(path, None);
        choice.alternatives = Some(alternatives.into_boxed_slice());
        row.push(choice);
        path.pop();
        return Ok(true);
    }
    if let Some(Constructor {
        tag: constructor,
        payload,
        ..
    }) = d.nested_constructor(pat)?
    {
        let (column, tag, count) = match &constructor {
            Tag::Enum(key) => (
                Field::Tag(key.owner),
                key.tag,
                d.types_at(pat).count(key.owner),
            ),
            Tag::Error(id) => {
                let (owner, tag, count) = d.effects.catalog.error_tag(*id);
                (Field::Error(owner), tag, count)
            }
            _ => return Ok(false),
        };
        // Clamping an integer to 0..count-1 is onto. The preimages
        // partition the sweep column, including the two unbounded ends.
        let discriminator = Pattern {
            choices: vec![Atom::Int {
                lo: (tag > 0).then(|| tag.into()),
                hi: (tag + 1 < count).then(|| tag.into()),
            }],
            binders: Vec::new(),
        };
        path.push(column);
        row.push(Test::new(path, Some(discriminator)));
        path.pop();
        if !payload.is_empty() {
            path.push(Field::Payload(tag));
            for (i, child) in payload.iter().enumerate() {
                // An admitted annotation constrains the binder above;
                // it contributes no additional runtime predicate.
                if d.payload_binder(child).is_some()
                    || case_payload_annotations
                        && payload.len() == 1
                        && d.case_payload_annotation(&constructor, child).is_some()
                {
                    continue;
                }
                if payload.len() > 1 {
                    path.push(Field::Index(i));
                }
                if !tests(d, child, path, row, false)? {
                    return Ok(false);
                }
                if payload.len() > 1 {
                    path.pop();
                }
            }
            path.pop();
        }
        return Ok(true);
    }
    let direct = single(pat)
        .ok()
        .or_else(|| d.annotated_record_alias(pat).map(|(head, _)| head));
    if let Some(head) = direct {
        match head.kind() {
            K::ParenthesizedPattern if head.first_child().is_none() && !product::comma(&head) => {
                // The pattern checker requires Unit at this port
                // (rows::source::packets); its only inhabitant needs no
                // discriminator. An enclosing record still tracks presence.
                return Ok(true);
            }
            K::ParenthesizedPattern if product::comma(&head) => {
                return tuple_tests(d, &head, path, row);
            }
            K::RecordPattern => {
                for field in head.children() {
                    let mut parts = field.children().peekable();
                    let child = parts.next_if(|n| n.kind() == K::Pattern);
                    if field.kind() == K::RecordPatternSpreadItem {
                        if let Some(child) = child
                            && !tests(d, &child, path, row, false)?
                        {
                            return Ok(false);
                        }
                        continue;
                    }
                    let default = parts.next_if(|n| n.kind() == K::OperatorChain);
                    path.push(Field::Name(identifier(&field)?));
                    let before = row.len();
                    if let Some(child) = child
                        && d.record_case_annotation(&child)?.is_none()
                        && !tests(d, &child, path, row, false)?
                    {
                        return Ok(false);
                    }
                    // The annotated binder contributes no scalar test,
                    // but the field's presence is still part of this row.
                    let scalar = row.len() == before + 1 && row[before].path == *path;
                    let absent = default.as_ref().is_some_and(|rhs| {
                        if row.len() == before {
                            return true;
                        }
                        builder::covers(d, rhs, path.len(), &row[before..])
                    });
                    if !scalar {
                        row.push(Test::new(path, None));
                    }
                    let test = row.last_mut().unwrap();
                    test.site = Some(field.text_range().start().into());
                    test.absent = absent;
                    path.pop();
                }
                return Ok(true);
            }
            _ => {}
        }
    }
    // A tuple choice needs separate correlated rows; it is not a
    // column of scalar choices. String rules are not scalar tests.
    let Ok(p) = Pattern::read(&d.types, pat) else {
        return Ok(false);
    };
    if !p.choices.iter().any(|a| matches!(a, Atom::Bind(_))) {
        row.push(Test::new(path, Some(p)));
    }
    Ok(true)
}

pub(super) fn length(path: &mut Vec<Field>, width: usize, spread: bool) -> Test {
    // Zero represents the whole nonpositive region of the sweep.
    let atom = Atom::Int {
        lo: (width > 0).then(|| width.into()),
        hi: (!spread).then(|| width.into()),
    };
    path.push(Field::Length);
    let test = Test::new(
        path,
        Some(Pattern {
            choices: vec![atom],
            binders: vec![],
        }),
    );
    path.pop();
    test
}

pub(super) fn list(
    d: &Driver<'_>,
    plan: &Plan,
    path: &mut Vec<Field>,
    row: &mut Vec<Test>,
) -> Check<bool> {
    use lists::pattern::Projection;
    let (width, spread) = plan.width();
    row.push(length(path, width, spread));
    for (part, pat) in &plan.parts {
        let at = match part {
            Projection::Front(i) => Field::Front(*i),
            Projection::Back(i) => Field::Back(*i),
            Projection::Rest | Projection::Half(_) | Projection::Whole => {
                if d.list_rest_annotation(pat)?.is_some() {
                    continue;
                }
                if !Pattern::read(d.types_at(pat), pat)
                    .is_ok_and(|p| matches!(p.choices.as_slice(), [Atom::Bind(_)]))
                {
                    return Ok(false);
                }
                continue;
            }
        };
        path.push(at);
        let success = tests(d, pat, path, row, false)?;
        path.pop();
        if !success {
            return Ok(false);
        }
    }
    Ok(true)
}

fn tuple_tests(
    d: &Driver<'_>,
    tuple: &Node,
    path: &mut Vec<Field>,
    row: &mut Vec<Test>,
) -> Check<bool> {
    for (i, child) in tuple.children().enumerate() {
        path.push(Field::Index(i));
        let success = if d.tuple_case_annotation(&child)?.is_some() {
            // The typed binder is irrefutable; its projected input is
            // constrained by the same annotation in the row checker.
            true
        } else {
            tests(d, &child, path, row, false)?
        };
        path.pop();
        if !success {
            return Ok(false);
        }
    }
    Ok(true)
}

// Split an explicit choice of scalar tuples into one conjunction per
// alternative. Scalar choices *within* a component stay in its column;
// taking their Cartesian product would be both unnecessary and expensive.
// Record presence and constructor tags require their own accounting.
pub(super) fn tuple_choice(d: &Driver<'_>, pat: &Node) -> Check<Option<Vec<Vec<Test>>>> {
    let Some(choices) = d.scalar_tuple_choices(pat) else {
        return Ok(None);
    };
    let mut rows = Vec::with_capacity(choices.len());
    for (head, _) in choices {
        let mut row = Vec::new();
        if !tuple_tests(d, &head, &mut Vec::new(), &mut row)?
            || row.iter().any(|test| {
                !test
                    .path
                    .iter()
                    .all(|field| matches!(field, Field::Index(_)))
            })
        {
            return Ok(None);
        }
        row.sort_unstable_by(|a, b| a.path.cmp(&b.path));
        if row.windows(2).any(|pair| pair[0].path == pair[1].path) {
            return Ok(None);
        }
        rows.push(row);
    }
    Ok(Some(rows))
}

impl Test {
    fn new(path: &[Field], pattern: Option<Pattern>) -> Self {
        Self {
            path: path.to_vec(),
            pattern,
            site: None,
            absent: false,
            alternatives: None,
        }
    }
}
