//! Keep the product tree across packing, indexed updates and handler
//! capture. The registers are always ordered by the leaves of that tree.
use super::*;

#[derive(Clone, PartialEq, Eq)]
pub(in super::super) struct Columns {
    pub(in super::super) shape: RowShape,
    pub(in super::super) slots: Rc<[usize]>,
}

impl std::ops::Deref for Columns {
    type Target = [usize];
    fn deref(&self) -> &[usize] {
        &self.slots
    }
}

fn shape(value: &Data) -> Option<RowShape> {
    match value {
        Data::Scalar(..) | Data::Inferred(..) | Data::Never(_) => Some(RowShape::Leaf),
        Data::Tuple(xs) if !xs.is_empty() => Some(RowShape::Tuple(
            xs.iter().map(shape).collect::<Option<_>>()?,
        )),
        _ => None,
    }
}

fn visit<'a>(tree: &RowShape, value: &'a Data, f: &mut impl FnMut(&'a Data)) -> Option<()> {
    match (tree, value) {
        (RowShape::Leaf, Data::Scalar(..) | Data::Inferred(..) | Data::Never(_)) => f(value),
        (RowShape::Tuple(fields), Data::Tuple(xs)) if fields.len() == xs.len() => {
            for (field, item) in fields.iter().zip(xs.iter()) {
                visit(field, item, f)?;
            }
        }
        _ => return None,
    }
    Some(())
}

impl Columns {
    pub(in super::super) fn flatten<'a>(&self, row: &'a Data) -> Option<Vec<&'a Data>> {
        let mut leaves = Vec::with_capacity(self.len());
        visit(&self.shape, row, &mut |v| leaves.push(v))?;
        Some(leaves)
    }

    pub(in super::super) fn read(&self, mut get: impl FnMut(usize) -> Data) -> Data {
        fn row(tree: &RowShape, next: &mut impl FnMut() -> Data) -> Data {
            match tree {
                RowShape::Leaf => next(),
                RowShape::Tuple(xs) => Data::Tuple(xs.iter().map(|x| row(x, next)).collect()),
            }
        }
        let mut slots = self.iter();
        row(&self.shape, &mut || {
            get(*slots.next().expect("one register per leaf"))
        })
    }
}

impl Driver<'_> {
    pub(super) fn pack_columns(&mut self, values: &[Data], site: &Node) -> Check<Option<Columns>> {
        let Some(tree @ RowShape::Tuple(_)) = values.first().and_then(shape) else {
            return Ok(None);
        };
        // All row expressions have run in source order before transpose.
        let mut columns = vec![Vec::with_capacity(values.len()); tree.width()];
        for value in values {
            let mut fields = columns.iter_mut();
            if visit(&tree, value, &mut |v| {
                fields.next().unwrap().push(v.clone())
            })
            .is_none()
            {
                return Ok(None);
            }
        }
        let slots = columns
            .into_iter()
            .map(|xs| self.pack(xs, site))
            .collect::<Check<_>>()?;
        Ok(Some(Columns { shape: tree, slots }))
    }

    pub(in super::super) fn demand_columns(
        &mut self,
        mut value: Data,
        group: &Node,
        site: &Node,
    ) -> Check<Data> {
        fn annotation(group: &Node, fields: &mut Vec<Node>) -> Check<RowShape> {
            let mut parts = Vec::new();
            for ty in group.children() {
                if let Ok(tuple) = one(&ty, K::ParenthesizedTypeGroup) {
                    parts.push(annotation(&tuple, fields)?);
                } else if ty.first_child().is_none() {
                    fields.push(ty);
                    parts.push(RowShape::Leaf);
                } else {
                    return Err(unsupported(&ty));
                }
            }
            if parts.is_empty() {
                return Err(unsupported(group));
            }
            Ok(RowShape::Tuple(parts.into()))
        }
        let mut fields = Vec::new();
        let shape = annotation(group, &mut fields)?;
        if let Data::Sequence(i) = value
            && self.general_empty(i)
        {
            value = self.empty_columns(shape.clone());
        }
        let Data::Columns(cols) = value else {
            return Err(mismatch(site));
        };
        if cols.shape != shape {
            return Err(mismatch(site));
        }
        let mut result = Vec::with_capacity(cols.len());
        for (&i, ty) in cols.iter().zip(fields) {
            let target = self
                .types
                .aliases
                .primitive(&identifier(&ty)?)
                .ok_or_else(|| unsupported(&ty))?;
            result.push(self.pin_list(i, target, site)?);
        }
        Ok(Data::Columns(Columns {
            shape,
            slots: result.into(),
        }))
    }
}
