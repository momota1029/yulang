//! Flatten a product without distributing choices in separate fields.
//! Each default is checked against its own descendant tests.
use super::*;

pub(super) fn tests(
    d: &Driver<'_>,
    pat: &Node,
    path: &mut Vec<Field>,
    row: &mut Vec<Test>,
) -> Check<bool> {
    if let Ok(group) = one(pat, K::ParenthesizedPattern)
        && !product::comma(&group)
        && let Ok(inner) = one(&group, K::Pattern)
    {
        return tests(d, &inner, path, row);
    }
    if let Some((Tag::Enum(key), payload)) = d.nested_constructor(pat)? {
        // Clamping an integer to 0..count-1 is onto. The preimages
        // partition the sweep column, including the two unbounded ends.
        let count = d.types_at(pat).count(key.owner);
        let discriminator = Pattern {
            choices: vec![Atom::Int {
                lo: (key.tag > 0).then(|| key.tag.into()),
                hi: (key.tag + 1 < count).then(|| key.tag.into()),
            }],
            binders: Vec::new(),
        };
        path.push(Field::Tag(key.owner));
        row.push(Test::new(path, Some(discriminator)));
        path.pop();
        if let Some(child) = payload
            && d.payload_binder(&child).is_none()
        {
            path.push(Field::Payload(key.tag));
            let covered = tests(d, &child, path, row)?;
            path.pop();
            return Ok(covered);
        }
        return Ok(true);
    }
    if let Ok(head) = single(pat) {
        match head.kind() {
            K::ParenthesizedPattern if product::comma(&head) => {
                for (i, child) in head.children().enumerate() {
                    path.push(Field::Index(i));
                    if !tests(d, &child, path, row)? {
                        return Ok(false);
                    }
                    path.pop();
                }
                return Ok(true);
            }
            K::RecordPattern => {
                for field in head.children() {
                    let mut parts = field.children().peekable();
                    let child = parts.next_if(|n| n.kind() == K::Pattern);
                    if field.kind() == K::RecordPatternSpreadItem {
                        if let Some(child) = child
                            && !tests(d, &child, path, row)?
                        {
                            return Ok(false);
                        }
                        continue;
                    }
                    let default = parts.next_if(|n| n.kind() == K::OperatorChain);
                    path.push(Field::Name(identifier(&field)?));
                    let before = row.len();
                    if let Some(child) = child
                        && !tests(d, &child, path, row)?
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
    // Whole-product disjunctions and string rules cannot certify a
    // column of scalar choices here.
    let Ok(p) = Pattern::read(&d.types, pat) else {
        return Ok(false);
    };
    if !p.choices.iter().any(|a| matches!(a, Atom::Bind(_))) {
        row.push(Test::new(path, Some(p)));
    }
    Ok(true)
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
