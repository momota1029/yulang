//! Flatten a product without distributing choices in separate fields.
//! Only a scalar default can decide absence for a single column.
use super::super::super::super::expressions::strip;
use super::*;

pub(super) fn tests(
    d: &Driver<'_>,
    pat: &Node,
    path: &mut Vec<Field>,
    row: &mut Vec<Test>,
) -> Check<bool> {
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
                    // A required parent and its nested fields can miss
                    // independently. A default for a whole product cannot
                    // be attributed to one of its leaves.
                    if row.len() == before || row[before].path != *path {
                        if row.len() != before && default.is_some() {
                            return Ok(false);
                        }
                        row.push(Test::new(path, None));
                    }
                    let test = row.last_mut().unwrap();
                    test.site = Some(field.text_range().start().into());
                    if let Some(rhs) = default {
                        test.absent = test
                            .pattern
                            .as_ref()
                            .is_none_or(|p| accepts_default(d, p, &rhs));
                    }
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

// Never evaluate a user expression during coverage. Even identical
// calls in two arms may be resumed with different values.
fn accepts_default(d: &Driver<'_>, p: &Pattern, rhs: &Node) -> bool {
    if let Ok(chain) = strip(rhs) {
        if let Ok(n) = d.lib.integer(&chain) {
            return Probe::Int(Some(&n)).accepts(p);
        }
        if let Ok(id) = one(&chain, K::IdentifierExpression)
            && tokens(&id).count() == 1
            && let Ok(name) = identifier(&id)
            && matches!(name.as_str(), "true" | "false")
        {
            return Probe::Bit(name == "true").accepts(p);
        }
    }
    pattern::cover(rhs, std::iter::once((p, false))).is_ok()
}
