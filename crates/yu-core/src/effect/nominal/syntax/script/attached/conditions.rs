//! §6.3. Declare premises before checking any method. Each accepted input
//! is a direct parameter of a nominal head paired with a primitive key.
//! It therefore loses the outer constructor and never duplicates a variable
//! (IntervalWhereSize.Smaller). Associated answers are never inputs.
use super::*;

#[derive(Clone, Debug)]
pub(in super::super) struct Need {
    pub param: usize,
    pub role: Arc<Signature>,
    pub key: Base,
    pub expected: Option<Base>,
}

#[derive(Default)]
pub(super) struct Conditions {
    pub needs: Vec<Need>,
    by_input: HashMap<(usize, u64, Base), usize>,
    pub values: HashMap<String, usize>,
    pub rows: HashMap<String, (usize, usize)>,
}

pub(super) fn parts(node: &Node) -> Check<(Node, Vec<Node>, Node)> {
    let mut ns = node.children().peekable();
    let head = ns
        .next()
        .filter(|n| n.kind() == K::TypeExpression)
        .ok_or_else(|| unsupported(node))?;
    let mut clauses = Vec::new();
    while let Some(c) = ns.next_if(|n| n.kind() == K::WhereClause) {
        clauses.push(c);
    }
    let block = ns
        .next()
        .filter(|n| {
            matches!(
                n.kind(),
                K::IndentedStatementBlock | K::BracedStatementBlockExpression
            )
        })
        .ok_or_else(|| unsupported(node))?;
    if ns.next().is_some() {
        return Err(unsupported(node));
    }
    Ok((head, clauses, block))
}

impl Conditions {
    pub(super) fn read(
        catalog: &Catalog,
        vars: &HashMap<String, usize>,
        clauses: impl Iterator<Item = Node>,
    ) -> Check<Self> {
        let mut conditions = Self::default();
        for clause in clauses {
            let mut ns = clause.children().peekable();
            let mut separators = tokens(&clause)
                .filter(|t| matches!(t.kind(), K::Colon | K::Comma))
                .peekable();
            while let Some(first) = ns.next() {
                let (receiver, goal) = if separators.next_if(|t| t.kind() == K::Colon).is_some() {
                    (Some(first), ns.next().ok_or_else(|| unsupported(&clause))?)
                } else {
                    (None, first)
                };
                conditions.add(catalog, vars, receiver, &goal)?;
                if ns.peek().is_some() && separators.next_if(|t| t.kind() == K::Comma).is_none() {
                    return Err(unsupported(&clause));
                }
            }
        }
        Ok(conditions)
    }

    fn add(
        &mut self,
        catalog: &Catalog,
        vars: &HashMap<String, usize>,
        receiver: Option<Node>,
        goal: &Node,
    ) -> Check<()> {
        let name = identifier(goal)?;
        let role = catalog
            .roles
            .get(&name)
            .ok_or_else(|| error(goal, Cause::Unknown(name)))?
            .signature
            .clone();
        let mut inputs: Vec<_> = receiver.into_iter().collect();
        let mut named = Vec::new();
        if let Ok(args) = one(goal, K::TypeCallTail) {
            for arg in args.children() {
                match arg.kind() {
                    K::TypeExpression if named.is_empty() => inputs.push(arg),
                    K::TypeNamedArgument => named.push(arg),
                    K::TypeCallClose => (),
                    _ => return Err(unsupported(&arg)),
                }
            }
        } else {
            for arg in goal.children() {
                if arg.kind() != K::TypeApplyArgument {
                    return Err(unsupported(&arg));
                }
                inputs.push(one(&arg, K::TypeExpression)?);
            }
        }
        let [recv, key] = inputs.as_slice() else {
            return Err(error(goal, Cause::Arity));
        };
        let var = acts::variable(recv).map_err(|_| mismatch(recv))?;
        let param = *vars
            .get(&var)
            .ok_or_else(|| error(recv, Cause::Unknown(var)))?;
        let key = primitive(&catalog.aliases, key)?;
        // The unnamed inputs determine the evidence. Separate equations
        // on that evidence must share both the value and every row slot.
        let index = *self
            .by_input
            .entry((param, role.id, key))
            .or_insert_with(|| {
                let j = self.needs.len();
                self.needs.push(Need {
                    param,
                    role: role.clone(),
                    key,
                    expected: None,
                });
                j
            });
        let need = &mut self.needs[index];
        let mut seen = HashSet::new();
        for arg in named {
            let label = identifier(&arg)?;
            if !seen.insert(label.clone()) {
                return Err(error(&arg, Cause::Duplicate(label)));
            }
            let t = one(&arg, K::TypeExpression)?;
            let ty = result_type(&catalog.aliases, &t)?;
            if label == role.output {
                match ty {
                    ResultType::Atom(base) => {
                        if need.expected.replace(base).is_some_and(|b| b != base) {
                            return Err(mismatch(&arg));
                        }
                    }
                    ResultType::Param(v) => {
                        if vars.contains_key(&v)
                            || self.rows.contains_key(&v)
                            || self.values.insert(v, index).is_some_and(|i| i != index)
                        {
                            return Err(unsupported(&arg));
                        }
                    }
                }
            } else if let Some(i) = role.rows.iter().position(|n| *n == label) {
                let ResultType::Param(v) = ty else {
                    return Err(mismatch(&arg));
                };
                if vars.contains_key(&v)
                    || self.values.contains_key(&v)
                    || self
                        .rows
                        .insert(v, (index, i))
                        .is_some_and(|p| p != (index, i))
                {
                    return Err(unsupported(&arg));
                }
            } else {
                return Err(error(&arg, Cause::Unknown(label)));
            }
        }
        Ok(())
    }
}
