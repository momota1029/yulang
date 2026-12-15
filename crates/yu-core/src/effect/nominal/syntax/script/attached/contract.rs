//! A method's closed upper bound and projections of the dictionary's
//! associated rows. Neither is evidence for choosing a dictionary.
use super::*;
use rows::Operation;

#[derive(Default)]
pub(in super::super) struct Contract {
    pub fixed: Vec<Operation>,
    pub slots: Vec<usize>,
}

impl Contract {
    pub(super) fn signature(
        effects: &effects::Catalog,
        result: &Node,
        labels: &[String],
    ) -> Check<Self> {
        if result.first_child().is_none() {
            return Ok(Self::default());
        }
        Self::read(effects, &one(result, K::BracketRow)?, labels)
    }

    fn read(effects: &effects::Catalog, row: &Node, labels: &[String]) -> Check<Self> {
        let mut result = Self::default();
        for eff in row.children() {
            if eff.kind() != K::TypeExpression || eff.first_child().is_some() {
                return Err(unsupported(&eff));
            }
            let name = identifier(&eff)?;
            if let Some(i) = labels.iter().position(|s| *s == name) {
                if !result.slots.contains(&i) {
                    result.slots.push(i);
                }
                continue;
            }
            let (parent, arity) = effects
                .family(&name, &eff)
                .ok_or_else(|| error(&eff, Cause::Unknown(name.clone())))?;
            if arity != 0 {
                return Err(unsupported(&eff));
            }
            result
                .fixed
                .extend(effects.keys(parent).map(|(_, op)| Operation {
                    parent,
                    op,
                    name: name.clone(),
                }));
        }
        result.fixed.sort();
        result.fixed.dedup();
        Ok(result)
    }

    pub(super) fn bound(&self, entries: &[Row]) -> Arc<[Operation]> {
        if self.fixed.is_empty()
            && let [i] = self.slots.as_slice()
            && let Row::Fixed(ops) = &entries[*i]
        {
            return ops.clone();
        }
        let mut bound = self.fixed.clone();
        for &i in &self.slots {
            if let Row::Fixed(ops) = &entries[i] {
                bound.extend_from_slice(ops);
            }
        }
        bound.sort();
        bound.dedup();
        bound.into()
    }
}

impl Signature {
    pub(super) fn bind_rows(
        &self,
        effects: &effects::Catalog,
        head: &Node,
        outputs: &mut Vec<Node>,
        projections: &HashMap<String, (usize, usize)>,
    ) -> Check<Vec<Row>> {
        let mut rows = Vec::new();
        for label in &self.rows {
            let index = outputs
                .iter()
                .position(|t| identifier(t).is_ok_and(|name| &name == label))
                .ok_or_else(|| error(head, Cause::Unknown(label.clone())))?;
            let ty = one(&outputs.remove(index), K::TypeExpression)?;
            if let Ok(v) = acts::variable(&ty) {
                let &(j, k) = projections
                    .get(&v)
                    .ok_or_else(|| error(&ty, Cause::Unknown(v)))?;
                rows.push(Row::Child(j, k));
                continue;
            }
            // [ask] int has the same first child, but also a value head.
            if tokens(&ty).next().is_some() {
                return Err(mismatch(&ty));
            }
            let row = one(&ty, K::BracketRow).or_else(|_| one(&ty, K::EffectRowType))?;
            rows.push(Row::Fixed(Contract::read(effects, &row, &[])?.fixed.into()));
        }
        Ok(rows)
    }
}
