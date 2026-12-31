//! §6.3. Declare premises before checking any method. Each accepted input
//! is a direct parameter paired with a nullary constructor (RoleInputs)
//! or another head parameter (ScriptPremiseInputs.universal_iff).
//! Associated answers are never inputs.
use super::super::super::aliases::atomic;
use super::*;

// Substitution acts only on parameters. A nominal identity is neither a
// parameter index nor permission to inspect the key's fields.
#[cfg_attr(
    not(target_family = "wasm"),
    derive(serde::Serialize, serde::Deserialize)
)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(in super::super) enum PremiseKey {
    Unary,
    Fixed(Base),
    Nominal(usize),
    Parameter(usize),
}

impl Catalog {
    // A local declaration has priority over the standard type spelling.
    pub(in super::super) fn standard_name<'a>(&self, name: &'a str) -> &'a str {
        if name == "char"
            && !self.layouts.contains_key(name)
            && self.layouts.contains_key(text::CHAR)
        {
            text::CHAR
        } else {
            name
        }
    }

    /// The key of the structure that a type names. Its own module decides.
    pub(super) fn owner_name(&self, ty: &Node) -> Check<String> {
        match self.annotations.get(ty).and_then(|a| a.owner()) {
            Some(owner) => Ok(owner.to_owned()),
            None => {
                let name = identifier(ty)?;
                let owner = self.standard_name(&name);
                Ok(if owner == name {
                    name
                } else {
                    owner.to_owned()
                })
            }
        }
    }

    pub(super) fn nominal_key(&self, ty: &Node) -> Check<Option<usize>> {
        if self.aliases.linked_scalar_at(ty).is_some() {
            return Ok(None);
        }
        if atomic(ty)
            && let Ok(label) = self.owner_name(ty)
            && let Some(layout) = self.layouts.get(&label)
        {
            if layout.arity != 0 {
                return Err(error(ty, Cause::Arity));
            }
            return Ok(Some(layout.id));
        }
        Ok(None)
    }
}

// Concrete where outputs are caps. Only numeric atoms admit a
// nontrivial widening here. Nominal identities never compare by shape.
#[cfg_attr(
    not(target_family = "wasm"),
    derive(serde::Serialize, serde::Deserialize)
)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(in super::super) enum Upper {
    Scalar(Base),
    Nominal(usize),
}

#[cfg_attr(
    not(target_family = "wasm"),
    derive(serde::Serialize, serde::Deserialize)
)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub(in super::super) struct Need {
    pub param: usize,
    pub role: Arc<Signature>,
    pub key: PremiseKey,
    // Constants bound the actual outputs. Repeated variables alone
    // identify the outputs of separate premises.
    pub upper: Option<Upper>,
    pub row_upper: Vec<Option<Arc<[rows::Operation]>>>,
    // Value and row outputs are independent equivalence classes.
    pub group: usize,
    pub rows: Vec<Row>,
}

// A binding can send standard premises directly to the caller's solver.
// Impl prerequisites still require a decreasing dictionary head.
pub(in super::super) struct BindingPremises<'a> {
    pub lib: &'a Prelude,
    pub link: Option<&'a super::super::super::modules::Link>,
    pub operators: &'a mut Vec<(usize, Arithmetic)>,
    pub displays: &'a mut Vec<(usize, rows::Formatting)>,
}

struct WrittenGoal<'a> {
    node: &'a Node,
    name: String,
    program_visible: bool,
}

#[derive(Default)]
pub(in super::super) struct Conditions {
    pub needs: Vec<Need>,
    by_input: HashMap<(usize, u64, PremiseKey), usize>,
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

pub(super) fn goals(clause: &Node) -> Check<Vec<(Option<Node>, Node)>> {
    let mut result = Vec::new();
    let mut ns = clause.children().peekable();
    let mut separators = tokens(clause)
        .filter(|t| matches!(t.kind(), K::Colon | K::Comma))
        .peekable();
    while let Some(first) = ns.next() {
        let (receiver, goal) = if separators.next_if(|t| t.kind() == K::Colon).is_some() {
            (Some(first), ns.next().ok_or_else(|| unsupported(clause))?)
        } else {
            (None, first)
        };
        result.push((receiver, goal));
        if ns.peek().is_some() && separators.next_if(|t| t.kind() == K::Comma).is_none() {
            return Err(unsupported(clause));
        }
    }
    Ok(result)
}

pub(super) fn arguments(receiver: Option<Node>, goal: &Node) -> Check<(Vec<Node>, Vec<Node>)> {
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
    Ok((inputs, named))
}

impl Conditions {
    pub(in super::super) fn read(
        catalog: &Catalog,
        effects: &effects::Catalog,
        vars: &HashMap<String, usize>,
        clauses: impl Iterator<Item = Node>,
        site: &Node,
        mut binding: Option<&mut BindingPremises<'_>>,
    ) -> Check<Self> {
        let mut conditions = Self::default();
        let mut parents = Vec::new();
        for clause in clauses {
            for (receiver, goal) in goals(&clause)? {
                let name = identifier(&goal)?;
                let link = binding.as_ref().and_then(|b| b.link);
                let program_visible = link.is_none_or(|l| l.can_name_role(&name, &goal));
                if program_visible && catalog.type_roles.contains(&name) {
                    parents.push((receiver, goal));
                    continue;
                }
                conditions
                    .add(
                        catalog,
                        effects,
                        vars,
                        receiver,
                        WrittenGoal {
                            node: &goal,
                            name,
                            program_visible,
                        },
                        binding.as_deref_mut(),
                    )
                    .map_err(|e| match link {
                        Some(l) => l.locate(&goal, e),
                        None => e,
                    })?;
            }
        }
        if !catalog.type_roles.is_empty() {
            conditions.link_outputs(catalog, vars, parents)?;
        }
        for j in 0..conditions.needs.len() {
            let root = conditions.representative(j);
            conditions.needs[j].group = root;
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
        normalize(&mut conditions.needs).ok_or_else(|| mismatch(site))?;
        Ok(conditions)
    }

    // A written parent equation can precede or follow the binary
    // requirement. Its evidence is already in each dependent dictionary.
    fn link_outputs(
        &mut self,
        catalog: &Catalog,
        vars: &HashMap<String, usize>,
        parents: Vec<(Option<Node>, Node)>,
    ) -> Check<()> {
        let mut slots = HashMap::new();
        for i in 0..self.needs.len() {
            let need = &self.needs[i];
            if let Some(p) = &need.role.projection {
                let first = *slots.entry((need.param, p.clone())).or_insert(i);
                self.equate(first, i);
            }
        }
        for (receiver, goal) in parents {
            let (input, named) = projections::arguments(receiver.as_ref(), &goal)?;
            let name = bare_variable(&input)?;
            let param = *vars
                .get(&name)
                .ok_or_else(|| error(&input, Cause::Unknown(name)))?;
            let p = Projection {
                parent: identifier(&goal)?,
                field: identifier(&named)?,
            };
            let index = *slots.get(&(param, p)).ok_or_else(|| unsupported(&goal))?;
            self.bind_value(catalog, vars, index, &named)?;
        }
        Ok(())
    }

    fn bind_value(
        &mut self,
        catalog: &Catalog,
        vars: &HashMap<String, usize>,
        index: usize,
        arg: &Node,
    ) -> Check<()> {
        let t = one(arg, K::TypeExpression)?;
        let upper = if let Some(id) = catalog.nominal_key(&t)? {
            Upper::Nominal(id)
        } else {
            match result_type(&catalog.aliases, &t)? {
                ResultType::Atom(base) => Upper::Scalar(base),
                ResultType::Param(v) => {
                    if vars.contains_key(&v) || self.rows.contains_key(&v) {
                        return Err(unsupported(arg));
                    }
                    if let Some(other) = self.values.insert(v, index) {
                        self.equate(index, other);
                    }
                    return Ok(());
                }
            }
        };
        meet_value(&mut self.needs[index].upper, upper).ok_or_else(|| mismatch(arg))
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

    fn equate(&mut self, a: usize, b: usize) {
        let a = self.representative(a);
        let b = self.representative(b);
        self.needs[a.max(b)].group = a.min(b);
    }

    // ScriptRowEquations.redirect. A row slot names itself initially.
    // Link larger pairs to smaller ones. Keep row caps separate.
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

    fn equate_rows(&mut self, a: Row, b: Row) {
        let (Row::Child(j, k), Row::Child(p, q)) = (self.root_row(a), self.root_row(b)) else {
            unreachable!("only projected slots can be equated")
        };
        if (j, k) < (p, q) {
            self.needs[p].rows[q] = Row::Child(j, k);
        } else {
            self.needs[j].rows[k] = Row::Child(p, q);
        }
    }

    fn slot(&mut self, param: usize, role: &Arc<Signature>, key: PremiseKey) -> usize {
        *self
            .by_input
            .entry((param, role.id, key))
            .or_insert_with(|| {
                let j = self.needs.len();
                self.needs.push(Need {
                    param,
                    role: role.clone(),
                    key,
                    upper: None,
                    row_upper: vec![None; role.rows.len()],
                    group: j,
                    rows: (0..role.rows.len()).map(|k| Row::Child(j, k)).collect(),
                });
                j
            })
    }

    fn add(
        &mut self,
        catalog: &Catalog,
        effects: &effects::Catalog,
        vars: &HashMap<String, usize>,
        receiver: Option<Node>,
        written: WrittenGoal<'_>,
        binding: Option<&mut BindingPremises<'_>>,
    ) -> Check<()> {
        let WrittenGoal {
            node: goal,
            name,
            program_visible,
        } = written;
        // Resolve the name before inspecting its arguments when the program
        // declaration is hidden: an unknown role has no arity or outputs.
        let standard = if !program_visible {
            let formatting = binding
                .as_ref()
                .and_then(|b| rows::Formatting::named(&name, b.lib));
            let arithmetic = catalog.standard_operator_role(&name, goal);
            if formatting.is_none() && arithmetic.is_none() {
                return Err(error(goal, Cause::Unknown(name)));
            }
            Some((formatting, arithmetic))
        } else {
            None
        };
        let (inputs, named) = arguments(receiver, goal)?;
        let parameter = |recv: &Node| {
            let var = bare_variable(recv).map_err(|_| mismatch(recv))?;
            vars.get(&var)
                .copied()
                .ok_or_else(|| error(recv, Cause::Unknown(var)))
        };
        // open_display adds nominal instances to the standard role.
        // Its table alone cannot discharge scalar or structural demands.
        let role = catalog.roles.get(&name).filter(|_| {
            program_visible
                && !(binding.is_some()
                    && catalog.standard_display
                    && name == rows::Formatting::Display.role())
        });
        let Some(role) = role else {
            let Some(binding) = binding else {
                return Err(error(goal, Cause::Unknown(name)));
            };
            let input = || {
                let [recv] = inputs.as_slice() else {
                    return Err(error(goal, Cause::Arity));
                };
                if !named.is_empty() {
                    return Err(unsupported(goal));
                }
                parameter(recv)
            };
            let (formatting, arithmetic) = standard.unwrap_or_else(|| {
                (
                    rows::Formatting::named(&name, binding.lib),
                    catalog.operator_role(&name, goal),
                )
            });
            if let Some(mode) = formatting {
                binding.displays.push((input()?, mode));
            } else if let Some(op) = arithmetic {
                binding.operators.push((input()?, op));
            } else {
                return Err(error(goal, Cause::Unknown(name)));
            }
            return Ok(());
        };
        let role = role.signature.clone();
        let (recv, key) = match (role.unary.is_some(), inputs.as_slice()) {
            (true, [recv]) => (recv, None),
            (false, [recv, key]) => (recv, Some(key)),
            _ => return Err(error(goal, Cause::Arity)),
        };
        let param = parameter(recv)?;
        let key = match key {
            None => PremiseKey::Unary,
            Some(key) => {
                if let Some(id) = catalog.nominal_key(key)? {
                    PremiseKey::Nominal(id)
                } else {
                    match result_type(&catalog.aliases, key)? {
                        ResultType::Atom(b) => PremiseKey::Fixed(b),
                        ResultType::Param(name) => {
                            let Some(&i) = vars.get(&name) else {
                                return Err(mismatch(key));
                            };
                            if i == param {
                                return Err(mismatch(key));
                            }
                            PremiseKey::Parameter(i)
                        }
                    }
                }
            }
        };
        // The unnamed inputs determine the evidence. Separate equations
        // on that evidence must share both the value and every row slot.
        let index = self.slot(param, &role, key);
        if key == PremiseKey::Unary {
            for parent in catalog.inherited(&role.name) {
                self.slot(param, parent, key);
            }
        }
        let mut seen = HashSet::new();
        for arg in named {
            let label = identifier(&arg)?;
            if !seen.insert(label.clone()) {
                return Err(error(&arg, Cause::Duplicate(label)));
            }
            if role.output.as_ref() == Some(&label) {
                self.bind_value(catalog, vars, index, &arg)?;
            } else if let Some(i) = role.rows.iter().position(|n| *n == label) {
                let t = one(&arg, K::TypeExpression)?;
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
                    let Row::Fixed(upper) = Contract::closed(effects, &t)? else {
                        unreachable!()
                    };
                    meet_row(&mut self.needs[index].row_upper[i], upper);
                    continue;
                };
                self.equate_rows(slot, target);
            } else {
                return Err(error(&arg, Cause::Unknown(label)));
            }
        }
        Ok(())
    }
}

pub(super) fn merge(needs: &mut Vec<Need>, mut new: Need, site: &Node) -> Check<()> {
    let Some(old) = needs
        .iter_mut()
        .find(|n| n.param == new.param && n.role.id == new.role.id && n.key == new.key)
    else {
        new.group = needs.len();
        new.rows = (0..new.role.rows.len())
            .map(|k| Row::Child(new.group, k))
            .collect();
        needs.push(new);
        return Ok(());
    };
    if let Some(b) = new.upper {
        meet_value(&mut old.upper, b).ok_or_else(|| mismatch(site))?;
    }
    for (slot, cap) in old.row_upper.iter_mut().zip(new.row_upper) {
        if let Some(cap) = cap {
            meet_row(slot, cap);
        }
    }
    Ok(())
}

fn meet_value(slot: &mut Option<Upper>, bound: Upper) -> Option<()> {
    *slot = Some(match (*slot, bound) {
        (Some(Upper::Scalar(a)), Upper::Scalar(b)) if a.below(b) => Upper::Scalar(a),
        (Some(Upper::Scalar(a)), Upper::Scalar(b)) if b.below(a) => bound,
        (Some(a), b) if a != b => return None,
        _ => bound,
    });
    Some(())
}

fn meet_row(slot: &mut Option<Arc<[rows::Operation]>>, cap: Arc<[rows::Operation]>) {
    *slot = Some(match slot.take() {
        None => cap,
        Some(prior) => row_bounds::intersect(&prior, &cap),
    });
}

// All group links point directly to the earliest occurrence. Meet
// once at each representative and distribute before checking bodies.
pub(super) fn normalize(needs: &mut [Need]) -> Option<()> {
    for i in 0..needs.len() {
        let root = needs[i].group;
        if root != i
            && let Some(b) = needs[i].upper
        {
            meet_value(&mut needs[root].upper, b)?;
        }
        for k in 0..needs[i].rows.len() {
            if let Row::Child(j, l) = needs[i].rows[k]
                && (j, l) != (i, k)
                && let Some(cap) = needs[i].row_upper[k].clone()
            {
                meet_row(&mut needs[j].row_upper[l], cap);
            }
        }
    }
    for i in 0..needs.len() {
        needs[i].upper = needs[needs[i].group].upper;
        for k in 0..needs[i].rows.len() {
            if let Row::Child(j, l) = needs[i].rows[k] {
                needs[i].row_upper[k] = needs[j].row_upper[l].clone();
            }
        }
    }
    Some(())
}
