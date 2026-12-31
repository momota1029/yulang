//! A method's closed upper bound and projections of the dictionary's
//! associated rows. Neither is evidence for choosing a dictionary.
use super::*;
use rows::Operation;

// The role's second input occurs exactly once. Every other argument
// denotes the associated value supplied by this same dictionary.
pub(in super::super) struct Command {
    pub name: String,
    pub key: usize,
    pub arity: usize,
    pub(super) site: Node,
}

impl Command {
    pub(super) fn read(sig: Node, key: &str, result: &Node) -> Check<Self> {
        let output = identifier(result)?;
        let mut position = None;
        let mut arity = 0;
        for arg in sig.children().take_while(|n| n.kind() != K::TypeArrowTail) {
            if arg.kind() != K::TypeApplyArgument {
                return Err(unsupported(&arg));
            }
            let ty = one(&arg, K::TypeExpression)?;
            if bare_variable(&ty).is_ok_and(|v| v == key) {
                if position.replace(arity).is_some() {
                    return Err(unsupported(&arg));
                }
            } else if ty.first_child().is_some() || identifier(&ty)? != output {
                return Err(unsupported(&arg));
            }
            arity += 1;
        }
        Ok(Self {
            name: identifier(&sig)?,
            key: position.ok_or_else(|| unsupported(&sig))?,
            arity,
            site: sig,
        })
    }
}

#[derive(Clone, Default)]
pub(in super::super) struct Contract {
    // §2.2. The bands whose files can select or implement the member.
    pub access: Access,
    pub value: Option<Base>,
    // Occurrences of the role's own parameter are shared with the
    // receiver, even while its dictionary remains open.
    pub receiver_input: bool,
    pub receiver_result: bool,
    // Both ordinary inputs and the output use one receiver projection.
    pub projected_pair: bool,
    pub ordinary: Option<Rc<effects::MethodArgument>>,
    pub wrapper: Option<Rc<Command>>,
    pub fixed: Vec<Operation>,
    pub slots: Vec<usize>,
}

impl Contract {
    pub(super) fn signature(
        effects: &effects::Catalog,
        sig: &Node,
        result: &Node,
        labels: &[String],
    ) -> Check<Self> {
        if result.first_child().is_none() {
            return Ok(Self::default());
        }
        Self::read(effects, &one(result, K::BracketRow)?, labels, Some(sig))
    }

    // The same closed row syntax is used in an impl and a where
    // equation. A computation such as [ask] int has an extra value head.
    pub(super) fn closed(effects: &effects::Catalog, ty: &Node) -> Check<Row> {
        if tokens(ty).next().is_some() {
            return Err(mismatch(ty));
        }
        let row = one(ty, K::BracketRow).or_else(|_| one(ty, K::EffectRowType))?;
        Ok(Row::Fixed(Self::fixed_row(effects, &row)?.into()))
    }

    pub(in super::super) fn fixed_row(
        effects: &effects::Catalog,
        row: &Node,
    ) -> Check<Vec<Operation>> {
        Ok(Self::read(effects, row, &[], None)?.fixed)
    }

    fn read(
        effects: &effects::Catalog,
        row: &Node,
        labels: &[String],
        signature: Option<&Node>,
    ) -> Check<Self> {
        let mut result = Self::default();
        for eff in row.children() {
            if eff.kind() != K::TypeExpression
                || eff.children().any(|t| t.kind() != K::TypePathTail)
            {
                return Err(unsupported(&eff));
            }
            // RoleRowHeaders.resolve. Only a declared associated name
            // projects a row from this dictionary. An unbound variable
            // in the result is not an implicit projection.
            let (name, _) = effects::Catalog::row_name(&eff).map_err(|e| {
                if let Some(sig) = signature
                    && let Ok(var) = bare_variable(&eff)
                    && !sig
                        .descendants()
                        .take_while(|node| node != row)
                        .any(|node| {
                            node.kind() == K::TypeExpression
                                && acts::variable(&node).is_ok_and(|v| v == var)
                        })
                {
                    return error(&eff, Cause::UnboundRoleRow(var));
                }
                e
            })?;
            if let Some(i) = labels.iter().position(|s| *s == name) {
                if !result.slots.contains(&i) {
                    result.slots.push(i);
                }
                continue;
            }
            let (parent, arity) = effects
                .family(&name, &eff)
                .ok_or_else(|| effects.unknown_family(name.clone(), &eff))?;
            if arity != 0 {
                return Err(unsupported(&eff));
            }
            let name = Arc::<str>::from(effects.label(parent, &name));
            result
                .fixed
                .extend(effects.keys(parent).map(|(_, op)| Operation {
                    parent,
                    op,
                    name: name.clone(),
                }));
        }
        result.fixed.sort();
        result.fixed.dedup_by_key(|op| (op.parent, op.op));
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
        projections: &HashMap<String, Row>,
    ) -> Check<Vec<Row>> {
        let mut rows = Vec::new();
        for label in &self.rows {
            let index = outputs
                .iter()
                .position(|t| identifier(t).is_ok_and(|name| &name == label))
                .ok_or_else(|| error(head, Cause::Unknown(label.clone())))?;
            let ty = one(&outputs.remove(index), K::TypeExpression)?;
            if let Ok(v) = bare_variable(&ty) {
                let output = projections
                    .get(&v)
                    .ok_or_else(|| error(&ty, Cause::Unknown(v)))?;
                rows.push(output.clone());
            } else {
                rows.push(Contract::closed(effects, &ty)?);
            }
        }
        Ok(rows)
    }
}
