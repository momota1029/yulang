//! §6.3. Declare premises before checking any method. Each accepted input
//! is a direct parameter of a nominal head paired with a primitive or a
//! different head parameter (ScriptPremiseInputs.universal_iff).
//! Associated answers are never inputs.
use super::*;

#[derive(Clone, Debug)]
pub(in super::super) struct Need {
    pub param: usize,
    pub role: Arc<Signature>,
    pub key: Column,
    pub expected: Option<Base>,
    // Value and row outputs are independent equivalence classes.
    pub group: usize,
    pub rows: Vec<Row>,
}

#[derive(Default)]
pub(super) struct Conditions {
    pub needs: Vec<Need>,
    by_input: HashMap<(usize, u64, Column), usize>,
    pub values: HashMap<String, usize>,
    pub rows: HashMap<String, Row>,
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
        effects: &effects::Catalog,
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
                conditions.add(catalog, effects, vars, receiver, &goal)?;
                if ns.peek().is_some() && separators.next_if(|t| t.kind() == K::Comma).is_none() {
                    return Err(unsupported(&clause));
                }
            }
        }
        for j in 0..conditions.needs.len() {
            let root = conditions.representative(j);
            conditions.needs[j].group = root;
            conditions.needs[j].expected = conditions.needs[root].expected;
            for k in 0..conditions.needs[j].rows.len() {
                // Every link goes to an earlier slot, already normalized.
                if let Row::Child(p, q) = conditions.needs[j].rows[k] {
                    conditions.needs[j].rows[k] = conditions.needs[p].rows[q].clone();
                }
            }
        }
        for row in conditions.rows.values_mut() {
            if let Row::Child(j, k) = *row {
                *row = conditions.needs[j].rows[k].clone();
            }
        }
        for j in conditions.values.values_mut() {
            *j = conditions.needs[*j].group;
        }
        Ok(conditions)
    }

    // Keep the earliest occurrence as the representative. Later
    // constraints may identify previously distinct result variables.
    // Unnamed inputs and row slots stay independent.
    fn representative(&mut self, mut i: usize) -> usize {
        while self.needs[i].group != i {
            let parent = self.needs[i].group;
            self.needs[i].group = self.needs[parent].group;
            i = self.needs[i].group;
        }
        i
    }

    fn equate(&mut self, a: usize, b: usize, site: &Node) -> Check<()> {
        let a = self.representative(a);
        let b = self.representative(b);
        let (first, second) = (a.min(b), a.max(b));
        if let Some(base) = self.needs[second].expected
            && self.needs[first]
                .expected
                .replace(base)
                .is_some_and(|other| other != base)
        {
            return Err(mismatch(site));
        }
        self.needs[second].group = first;
        Ok(())
    }

    // ScriptRowEquations.redirect. A row slot names itself initially.
    // Link larger pairs to smaller ones. A closed row is a terminal.
    fn root_row(&mut self, mut row: Row) -> Row {
        while let Row::Child(j, k) = row {
            let parent = self.needs[j].rows[k].clone();
            if let Row::Child(p, q) = parent {
                if (j, k) == (p, q) {
                    break;
                }
                self.needs[j].rows[k] = self.needs[p].rows[q].clone();
            }
            row = parent;
        }
        row
    }

    fn equate_rows(&mut self, a: Row, b: Row, site: &Node) -> Check<()> {
        let a = self.root_row(a);
        let b = self.root_row(b);
        match (&a, &b) {
            (Row::Child(j, k), Row::Child(p, q)) if (j, k) < (p, q) => self.needs[*p].rows[*q] = a,
            (Row::Child(j, k), _) => self.needs[*j].rows[*k] = b,
            (_, Row::Child(p, q)) => self.needs[*p].rows[*q] = a,
            _ if !a.agrees(&b) => return Err(mismatch(site)),
            _ => (),
        }
        Ok(())
    }

    fn add(
        &mut self,
        catalog: &Catalog,
        effects: &effects::Catalog,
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
        let var = bare_variable(recv).map_err(|_| mismatch(recv))?;
        let param = *vars
            .get(&var)
            .ok_or_else(|| error(recv, Cause::Unknown(var)))?;
        let key = match result_type(&catalog.aliases, key)? {
            ResultType::Atom(b) => Column::Fixed(b),
            ResultType::Param(name) => {
                let Some(&i) = vars.get(&name) else {
                    return Err(mismatch(key));
                };
                if i == param {
                    return Err(mismatch(key));
                }
                Column::Parameter(i)
            }
        };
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
                    group: j,
                    rows: (0..role.rows.len()).map(|k| Row::Child(j, k)).collect(),
                });
                j
            });
        let mut seen = HashSet::new();
        for arg in named {
            let label = identifier(&arg)?;
            if !seen.insert(label.clone()) {
                return Err(error(&arg, Cause::Duplicate(label)));
            }
            let t = one(&arg, K::TypeExpression)?;
            if label == role.output {
                match result_type(&catalog.aliases, &t)? {
                    ResultType::Atom(base) => {
                        let root = self.representative(index);
                        if self.needs[root]
                            .expected
                            .replace(base)
                            .is_some_and(|b| b != base)
                        {
                            return Err(mismatch(&arg));
                        }
                    }
                    ResultType::Param(v) => {
                        if vars.contains_key(&v) || self.rows.contains_key(&v) {
                            return Err(unsupported(&arg));
                        }
                        if let Some(other) = self.values.insert(v, index) {
                            self.equate(index, other, &arg)?;
                        }
                    }
                }
            } else if let Some(i) = role.rows.iter().position(|n| *n == label) {
                let slot = Row::Child(index, i);
                let target = if let Ok(v) = bare_variable(&t) {
                    if vars.contains_key(&v) || self.values.contains_key(&v) {
                        return Err(unsupported(&arg));
                    }
                    let Some(previous) = self.rows.insert(v, slot.clone()) else {
                        continue;
                    };
                    previous
                } else {
                    Contract::closed(effects, &t)?
                };
                self.equate_rows(slot, target, &arg)?;
            } else {
                return Err(error(&arg, Cause::Unknown(label)));
            }
        }
        Ok(())
    }
}
