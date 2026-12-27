//! §2.1. The flat-file name table has one owner between compilations.
//! A verified fresh binding cannot change the order of private shadows.
//! Keep the buckets and key buffers, and make just this splice reversible.
use super::{FileNames, K, Link, Local, Locals, Node, Rc, binding_header, one};
use std::ops::Range;

pub(in super::super) struct NameInsertion {
    pub statements: Range<usize>,
    name: String,
}

impl FileNames {
    pub(in super::super) fn distinct_names(&self) -> usize {
        self.names.len()
    }

    // The local parser has verified the two seams, the complete old file,
    // and a new spelling. A REPL separator can precede the binding.
    pub(in super::super) fn insert(
        &mut self,
        items: &[Node],
        statements: Range<usize>,
    ) -> Option<(Link, NameInsertion)> {
        let added = items.get(statements.clone())?;
        if self.headers.len() + added.len() != items.len() {
            return None;
        }
        let item = match added {
            [item] => item,
            [unit, item] if unit.kind() == K::OperatorChain => item,
            _ => return None,
        };
        if item.kind() != K::BindingStatement {
            return None;
        }
        let header = item.first_child()?;
        let pattern = one(&header, K::Pattern).ok()?;
        let names = super::super::binders::names(&pattern).ok()?;
        if names.len() != 1 {
            return None;
        }
        let name = Local::key_name(names.into_iter().next()?);
        let table = Rc::get_mut(&mut self.names)?;
        if table.contains_key(&name) {
            return None;
        }
        let position = statements.end - 1;
        if statements.start < self.headers.len() {
            relocate(table, statements.start, statements.end);
        }
        table.insert(name.clone(), vec![Local::new(position, Some(&name))]);
        self.headers.splice(
            statements.start..statements.start,
            added.iter().map(|n| {
                if n.kind() == K::BindingStatement {
                    binding_header(&n.green()).map(ToOwned::to_owned)
                } else {
                    None
                }
            }),
        );
        Some((
            Link::file_frame(items, self.names.clone()),
            NameInsertion { statements, name },
        ))
    }

    pub(in super::super) fn undo(&mut self, insertion: NameInsertion) {
        let NameInsertion { statements, name } = insertion;
        // compile_reporting has dropped the link, including on a diagnostic.
        let table = Rc::get_mut(&mut self.names).expect("unique file names after checking");
        table.remove(&name);
        if statements.end < self.headers.len() {
            relocate(table, statements.end, statements.start);
        }
        self.headers.drain(statements);
    }
}

fn relocate(table: &mut Locals, from: usize, to: usize) {
    for (name, ids) in table {
        for local in ids {
            if local.position >= from {
                // Flat-file keys always have the form @<position>:<name>.
                // The suffix is unchanged, including for a private shadow.
                let end = local.key.len() - name.len() - 1;
                local.position = local.position - from + to;
                local
                    .key
                    .replace_range(1..end, itoa::Buffer::new().format(local.position));
            }
        }
    }
}

#[cfg(test)]
impl FileNames {
    pub(in super::super) fn check_table(&self, root: &Node) {
        let items = root.children().collect::<Vec<_>>();
        let expected = Link::binders(&items, |_| None, 0).unwrap();
        assert_eq!(*self.names, expected);
        let link = Link::file_frame(&items, self.names.clone());
        for (name, locals) in &expected {
            for local in locals {
                let at = link.at(local.position);
                let key = at.declaration_key(name);
                assert!(matches!(key, std::borrow::Cow::Borrowed(_)));
                assert_eq!(key, at.binding_key(name));
            }
        }
        assert_eq!(self.headers.len(), items.len());
        for (item, header) in items.iter().zip(&self.headers) {
            let rebuilt = (item.kind() == K::BindingStatement)
                .then(|| item.first_child().unwrap().green().into_owned());
            assert_eq!(*header, rebuilt);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn moving_a_flat_key_across_decimal_boundaries_preserves_its_suffix() {
        let mut table = Locals::new();
        for name in ["café", "$名", "shadow"] {
            let ids = [0, 8, 9, 10, 98, 99, 999, 9999].map(|i| Local::new(i, Some(name)));
            table.insert(name.to_owned(), ids.into());
        }
        let saved = table.clone();
        for (start, len) in [(0, 1), (8, 2), (99, 1), (100, 2)] {
            relocate(&mut table, start, start + len);
            for (name, ids) in &table {
                for (actual, old) in ids.iter().zip(&saved[name]) {
                    let i = old.position + if old.position >= start { len } else { 0 };
                    assert_eq!(actual.position, i);
                    assert_eq!(actual.key, format!("@{i}:{name}"));
                }
            }
            relocate(&mut table, start + len, start);
            assert_eq!(table, saved);
        }
        for i in [0, 9, 10, 1234, usize::MAX] {
            assert_eq!(Local::new(i, None).key, format!("@{i}"));
            assert_eq!(Local::new(i, Some("é")).key, format!("@{i}:é"));
        }
    }
}
