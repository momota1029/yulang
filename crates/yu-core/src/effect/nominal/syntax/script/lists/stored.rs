//! User enums and applied structures can require more than a
//! homogeneous scalar column. Retain their stored values. Under
//! prelude options a length prefix alone can witness absence.
//! See OptionalRows.same_owner and OptionalRows.extend.
use super::*;

#[cfg(test)]
mod replay;

impl Driver<'_> {
    pub(in super::super) fn applied_record_name<'a>(&self, value: &'a Data) -> Option<&'a str> {
        let Data::Record(Some(name), _) = value else {
            return None;
        };
        (self.attached.layouts.get(name)?.arity != 0).then_some(name)
    }

    pub(in super::super) fn stored_item_depth(&self, ty: &Node) -> Option<usize> {
        let mut item = ty.clone();
        let mut depth = 0;
        for _ in 0..rows::TREE_LIMIT {
            item = ungroup_element(item).ok()?;
            if super::super::super::aliases::atomic(&item)
                && let Some(declared) = self.types_at(&item).aliases.declared_at(&item)
            {
                item = declared;
                continue;
            }
            if let Some(next) = self.option_column_argument(&item) {
                depth += 1;
                item = next;
                continue;
            }
            if self.applied_record_term(&item).is_some() {
                return Some(depth);
            }
            let (owner, path) = self.annotated_enum(&item)?;
            let args = item.children().skip(path);
            if self
                .lib
                .option_tags()
                .is_some_and(|[key, _]| key.owner == owner)
                || !args.clone().all(|p| p.kind() == K::TypeApplyArgument)
                || self.types.layout(owner).0 != args.count()
            {
                return None;
            }
            return Some(depth);
        }
        None
    }

    pub(in super::super) fn contains_stored_argument(&self, ty: &Node) -> bool {
        // A single name can hide the whole option chain, or a
        // product whose fields have independent declared owners.
        // Visit the defining nodes so imports retain their scope.
        let mut seen = rustc_hash::FxHashSet::default();
        let mut pending = vec![ty.clone()];
        while let Some(root) = pending.pop() {
            for n in root.descendants().filter(|n| n.kind() == K::TypeExpression) {
                if self.stored_item_depth(&n).is_some() {
                    return true;
                }
                if super::super::super::aliases::atomic(&n)
                    && let Some(declared) = self
                        .types_at(&n)
                        .aliases
                        .declared_at(&n)
                        .or_else(|| self.types_at(&n).aliases.record(&n, false))
                    && seen.insert(declared.clone())
                {
                    pending.push(declared);
                }
            }
        }
        false
    }

    pub(in super::super) fn stored_list_annotation(&self, ty: &Node) -> bool {
        let Ok(arg) = self.annotation_list_argument(ty) else {
            return false;
        };
        let Ok(item) = one(&arg, K::TypeExpression) else {
            return false;
        };
        self.contains_stored_argument(&item)
    }

    pub(in super::super) fn demand_stored_rows(
        &mut self,
        value: Data,
        ty: &Node,
        depth: usize,
        site: &Node,
        header: bool,
    ) -> Check<Data> {
        match value {
            Data::List(xs) if xs.owner().is_none() => {
                let values = xs
                    .iter()
                    .map(|x| self.expect_in(x.clone(), ty, site, header))
                    .collect::<Check<_>>()?;
                Ok(Data::List(xs.rebuild(values)))
            }
            Data::Sequence(i) if Completion::Annotated.accepts(self, i) => {
                Ok(Data::List(Items::new(Vec::new(), None)))
            }
            Data::Columns(cols) => {
                let mut shape = &cols.shape;
                let mut observed = 0;
                while let RowShape::Opt(child) = shape {
                    observed += 1;
                    shape = child;
                }
                if !matches!(shape, RowShape::Leaf) {
                    return Err(mismatch(site));
                }
                let clear = self.known_empty(cols[observed]);
                let accepted = observed <= depth && clear;
                #[cfg(test)]
                replay::observe(observed, depth, clear, accepted);
                if !accepted {
                    return Err(mismatch(site));
                }
                // Freeze the actual tags of a finite value. A later
                // alias may have different registers with no writer
                // information for the empty child.
                let rows = Data::Columns(cols);
                let Some(len) = self.item_count(&rows).filter(|&n| n <= rows::TREE_LIMIT) else {
                    return Ok(rows);
                };
                let Data::Columns(cols) = rows else {
                    unreachable!()
                };
                let mut values = Vec::with_capacity(len);
                for pos in 0..len {
                    let index = self.slot(Expr::Literal(Value::Num(pos.into())));
                    values.push(cols.read(self, index, false, site)?);
                }
                Ok(Data::List(Items::new(values, None)))
            }
            _ => Err(mismatch(site)),
        }
    }
}
