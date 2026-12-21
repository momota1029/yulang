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
        return tests(d, &inner, path, row, false);
    }
    if let Some((constructor, payload)) = d.nested_constructor(pat)? {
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
    if let Ok(head) = single(pat) {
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
                        && !tests(d, &child, path, row, false)?
                    {
                        return Ok(false);
                    }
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

fn tuple_tests(
    d: &Driver<'_>,
    tuple: &Node,
    path: &mut Vec<Field>,
    row: &mut Vec<Test>,
) -> Check<bool> {
    for (i, child) in tuple.children().enumerate() {
        path.push(Field::Index(i));
        let success = tests(d, &child, path, row, false)?;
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
        }
    }
}
