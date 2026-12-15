//! A parameter repeated in a struct receives the join of all its
//! fields. Specialization must not choose a type from the first field.
//! ScriptSiblingEvidence.column_exact covers the scalar leaf of this walk.
use super::*;

type Group = (usize, Vec<*const Fields>);
type Updates = HashMap<*const Fields, Rc<Fields>>;

struct Frame<'a> {
    layout: &'a Layout,
    rows: Vec<&'a Fields>,
    next: usize,
    changed: Updates,
}

impl<'a> Frame<'a> {
    fn edit(&mut self, row: &'a Fields, name: &str, value: Data) {
        let fields = self
            .changed
            .entry(row)
            .or_insert_with(|| Rc::new(row.clone()));
        Rc::make_mut(fields).insert(name.to_owned(), value);
    }

    fn column(
        &self,
        i: usize,
    ) -> impl Iterator<Item = (&'a Fields, &'a str, &'a Data)> + use<'a, '_> {
        let names = &self.layout.parameters[i];
        self.rows.iter().flat_map(move |&row| {
            names
                .iter()
                .map(move |name| (row, name.as_str(), &row[name]))
        })
    }

    fn advance(
        &mut self,
        catalog: &'a Catalog,
        done: &HashMap<Group, Updates>,
    ) -> Option<(Group, Self)> {
        while self.next < self.layout.parameters.len() {
            let i = self.next;
            self.next += 1;
            if self.rows.len() == 1 && self.layout.parameters[i].len() < 2 {
                continue;
            }
            let first = self.column(i).next().map(|t| t.2);
            match first {
                Some(Data::Scalar(..)) => {
                    let joined = self.column(i).try_fold(Union::NEVER, |acc, (_, _, v)| {
                        let Data::Scalar(b, _) = v else {
                            return None;
                        };
                        Some(acc.join(Union::atom(*b)))
                    });
                    let Some(target) = joined.and_then(|u| u.canonical().sole_atom()) else {
                        continue;
                    };
                    let edits: Vec<_> = self
                        .column(i)
                        .filter_map(|(row, name, v)| {
                            let Data::Scalar(b, expr) = v else {
                                return None;
                            };
                            (*b != target).then(|| {
                                (
                                    row,
                                    name,
                                    Data::Scalar(
                                        target,
                                        Expr::Ascribe(Union::atom(target), Box::new(expr.clone())),
                                    ),
                                )
                            })
                        })
                        .collect();
                    for (row, name, v) in edits {
                        self.edit(row, name, v);
                    }
                }
                Some(Data::Record(Some(owner), _)) => {
                    let Some(layout) = catalog.layouts.get(owner) else {
                        continue;
                    };
                    let mut rows = Vec::new();
                    for (_, _, v) in self.column(i) {
                        let Data::Record(Some(tag), fields) = v else {
                            rows.clear();
                            break;
                        };
                        if tag != owner {
                            rows.clear();
                            break;
                        }
                        rows.push(fields.as_ref());
                    }
                    rows.sort_unstable_by_key(|r| std::ptr::from_ref(*r));
                    rows.dedup_by(|a, b| std::ptr::eq(*a, *b));
                    if rows.len() < 2 {
                        continue;
                    }
                    let group = (
                        layout.id,
                        rows.iter().map(|r| std::ptr::from_ref(*r)).collect(),
                    );
                    let Some(changed) = done.get(&group) else {
                        self.next = i;
                        return Some((
                            group,
                            Self {
                                layout,
                                rows,
                                next: 0,
                                changed: Updates::new(),
                            },
                        ));
                    };
                    if changed.is_empty() {
                        continue;
                    }
                    let edits: Vec<_> = self
                        .column(i)
                        .filter_map(|(row, name, v)| {
                            let Data::Record(tag, fields) = v else {
                                return None;
                            };
                            let new = changed.get(&Rc::as_ptr(fields))?;
                            Some((row, name, Data::Record(tag.clone(), new.clone())))
                        })
                        .collect();
                    for (row, name, v) in edits {
                        self.edit(row, name, v);
                    }
                }
                _ => (),
            }
        }
        None
    }
}

impl Catalog {
    // Nonrecursive, keyed by immutable source records. Repeated references
    // to the same subtree share the new records. No expression runs here.
    pub(in super::super) fn construct_fields(&self, owner: &str, fields: Fields) -> Rc<Fields> {
        let Some(layout) = self.layouts.get(owner).filter(|l| l.repeated) else {
            return Rc::new(fields);
        };
        let mut current = Frame {
            layout,
            rows: vec![&fields],
            next: 0,
            changed: Updates::new(),
        };
        let mut saved = Vec::new();
        let mut done = HashMap::new();
        loop {
            if let Some((key, child)) = current.advance(self, &done) {
                saved.push((key, current));
                current = child;
            } else if let Some((key, parent)) = saved.pop() {
                done.insert(key, current.changed);
                current = parent;
            } else {
                return current
                    .changed
                    .remove(&std::ptr::from_ref(&fields))
                    .unwrap_or_else(|| Rc::new(fields));
            }
        }
    }
}
