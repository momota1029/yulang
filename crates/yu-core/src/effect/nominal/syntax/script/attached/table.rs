//! Test export for ScriptPrerequisites. The table uses numeric constructor
//! identities, not source names. Encode n parameters as a right-nested
//! tuple so the Where kernel checks the full ordered list of inputs.
use super::*;
use crate::recursive::branch::handlers::Source;

pub(in super::super) struct Report {
    pub table: String,
    pub queries: Vec<String>,
    pub calls: Vec<Call>,
    pub packets: Vec<Packet>,
}

pub(in super::super) struct Packet {
    pub tag: usize,
    pub before: String,
    pub after: String,
    pub literals: Vec<(usize, String)>,
}

pub(in super::super) struct Call {
    pub goal: String,
    pub receiver: String,
    pub argument: String,
}

pub(in super::super) fn owner(id: usize, args: Vec<String>) -> String {
    let mut x = format!("(.app \"{id}\" ");
    for arg in &args {
        x.push_str("(.arr ");
        x.push_str(arg);
        x.push(' ');
    }
    x.push_str(".any");
    x.push_str(&")".repeat(args.len() + 1));
    x
}

pub(in super::super) fn atom(b: Base) -> String {
    format!("(.atom .{})", format!("{b:?}").to_lowercase())
}

pub(in super::super) fn ops(xs: &[rows::Operation]) -> String {
    let pairs = xs
        .iter()
        .map(|x| format!("⟨{},{}⟩", x.parent, x.op))
        .collect::<Vec<_>>();
    format!("[{}]", pairs.join(","))
}

fn slot(item: &Row) -> String {
    match item {
        Row::Child(j, k) => format!(".child {j} {k}"),
        Row::Fixed(xs) => format!(".fixed {}", ops(xs)),
    }
}

impl Driver<'_> {
    pub(in super::super) fn prerequisite_table(&self, bodies: &[Rc<Body>]) -> Option<String> {
        let mut entries = Vec::new();
        if !self.attached.layouts.values().any(|layout| {
            layout
                .entries
                .values()
                .flatten()
                .any(|d| !d.needs.is_empty())
        }) {
            return None;
        }
        for layout in self.attached.layouts.values() {
            for (&(role, key), choice) in &layout.entries {
                let rule = choice.as_ref()?;
                let receiver = owner(
                    layout.id,
                    (0..layout.arity).map(|i| format!("(.var {i})")).collect(),
                );
                let InputKey::Fixed(key) = key else {
                    return None;
                };
                let head = format!("⟨{role},[{receiver},{}]⟩", atom(key));
                let value = match rule.output? {
                    Output::Receiver | Output::Sequence(..) => return None,
                    Output::Direct(Column::Fixed(b)) => atom(b),
                    Output::Direct(Column::Parameter(i)) => format!("(.var (.input {i}))"),
                    Output::Nominal(id) => owner(id, Vec::new()),
                    Output::Child(j) => format!("(.var (.child {j} 0))"),
                };
                let mut conditions = Vec::new();
                let mut equations = Vec::new();
                let mut row_eqs = Vec::new();
                for (j, c) in rule.needs.iter().enumerate() {
                    // The old witness format proves particular successful
                    // queries under the stronger equality to each cap.
                    // It does not certify completeness for upper bounds.
                    for (k, cap) in c.row_upper.iter().enumerate() {
                        if let Some(ops) = cap {
                            row_eqs.push(format!(
                                "(.child {j} {k},{})",
                                slot(&Row::Fixed(ops.clone()))
                            ));
                        }
                    }
                    conditions.push(format!(
                        "⟨{},[.var {},{}]⟩",
                        c.role.id,
                        c.param,
                        match c.key {
                            PremiseKey::Unary => return None,
                            PremiseKey::Fixed(b) => atom(b),
                            PremiseKey::Nominal(id) => owner(id, Vec::new()),
                            PremiseKey::Parameter(i) => format!("(.var {i})"),
                        }
                    ));
                    for (k, entry) in c.rows.iter().enumerate() {
                        if !matches!(entry, Row::Child(p,q) if (*p,*q) == (j,k)) {
                            row_eqs.push(format!("(.child {j} {k},{})", slot(entry)));
                        }
                    }
                    if c.group != j {
                        equations.push(format!("shared {} 0 {j} 0", c.group));
                    }
                    if let Some(b) = c.upper {
                        let cap = match b {
                            Upper::Scalar(b) => atom(b),
                            Upper::Nominal(id) => owner(id, Vec::new()),
                        };
                        equations.push(format!("(.var (.child {j} 0),{cap})"));
                    }
                }
                let slots = rule.rows.iter().map(slot).collect::<Vec<_>>();
                let action = self
                    .member_report(layout, rule, bodies)
                    .map_or_else(|| "none".to_string(), |t| format!("some ({t})"));
                entries.push(format!(
                    "(⟨{head},[{}],[(0,{value})],[{}]⟩,[{}],[{}],{action})",
                    conditions.join(","),
                    equations.join(","),
                    slots.join(","),
                    row_eqs.join(",")
                ));
            }
        }
        entries.sort();
        Some(format!("[{}]", entries.join(",")))
    }

    // A single member fixes the method at each step. The compiler's
    // checked delegation chooses a field, independently of the slot
    // chosen for the result row. Missing code still allows type checks.
    fn member_report(
        &self,
        layout: &Layout,
        rule: &Dictionary,
        bodies: &[Rc<Body>],
    ) -> Option<String> {
        if rule.bodies.len() != 1 || rule.rows.len() != 1 {
            return None;
        }
        let Method::Computed(index) = rule.bodies.values().next()? else {
            return None;
        };
        let body = &bodies[*index];
        if body.input != Input::Key(InputKey::Fixed(Base::Int)) || body.wrapper.is_some() {
            return None;
        }
        let fields = layout.fields.as_deref()?;
        match body.checked.get()? {
            Calls::Delegate(plan) => {
                let index = |field: &str| fields.iter().position(|(name, _)| name == field);
                let k = index(&plan.field)?;
                let key = match &plan.key_field {
                    Some(name) => format!("(some {})", index(name)?),
                    None => "none".into(),
                };
                Some(format!(".delegate {} {k} {key}", plan.premise))
            }
            Calls::Leaf if body.output == Output::Direct(Column::Fixed(Base::Int)) => {
                let [(field, Column::Fixed(Base::Int))] = fields else {
                    return None;
                };
                let term = self.integer_member(body, field)?;
                Some(format!(".localCode {term}"))
            }
            _ => None,
        }
    }
}

// Read the specialized call independently of the inference graph. The
// same traversal writes the ordered fields consumed by Dispatch.select
// and the parameter tuple against which Where matches the rule.
impl Catalog {
    pub(super) fn report_call(
        &self,
        role: u64,
        input: &Data,
        key: &Data,
        cells: &super::super::render::Cells,
    ) -> Option<Call> {
        let Data::Scalar(Base::Int, Expr::Literal(Value::Num(arg))) = key else {
            return None;
        };
        let literal = |e: &Expr| match e {
            Expr::Literal(Value::Num(n)) => Some(format!("(.scalar ({n}))")),
            _ => None,
        };
        let joined = |e: &Expr| match e {
            Expr::Literal(_) => leaf(e),
            Expr::Read(i) => {
                let Expr::Branch(test, yes, no) = cells.get(i.checked_sub(1)?)? else {
                    return None;
                };
                let Expr::Read(id) = test.as_ref() else {
                    return None;
                };
                Some(format!(
                    "(if hit = some {} then {} else {})",
                    id.checked_sub(1)?,
                    leaf(yes)?,
                    leaf(no)?
                ))
            }
            _ => None,
        };
        let (ty, receiver) = self
            .encode(input, literal)
            .or_else(|| self.encode(input, joined))?;
        Some(Call {
            goal: format!("⟨{role},[{ty},.atom .int]⟩"),
            receiver,
            argument: arg.to_string(),
        })
    }

    // The absolute source and the layout-relative recipe are recorded
    // separately. Only the VM instruction supplies the field mapping.
    pub(in super::super) fn recipe(&self, input: &Data) -> Option<String> {
        self.encode(input, leaf).map(|(_, recipe)| recipe)
    }

    fn encode(
        &self,
        input: &Data,
        scalar: impl Fn(&Expr) -> Option<String>,
    ) -> Option<(String, String)> {
        let mut stack = vec![(input, false)];
        let mut terms = Vec::<(String, String)>::new();
        let mut seen = HashSet::new();
        while let Some((v, done)) = stack.pop() {
            match v {
                Data::Scalar(Base::Int, e) => {
                    terms.push((atom(Base::Int), scalar(e)?));
                }
                Data::Record(Some(name), fields) => {
                    let layout = self.layouts.get(name)?;
                    let columns = layout.fields.as_deref()?;
                    if !done {
                        if !seen.insert(Rc::as_ptr(fields)) {
                            return None;
                        }
                        stack.push((v, true));
                        for (label, _) in columns.iter().rev() {
                            stack.push((fields.get(label)?, false));
                        }
                        continue;
                    }
                    let mut params = vec![None; layout.arity];
                    let mut values = Vec::new();
                    for ((_, column), (ty, value)) in columns
                        .iter()
                        .zip(terms.drain(terms.len() - columns.len()..))
                    {
                        match column {
                            Column::Fixed(b) if ty != atom(*b) => return None,
                            Column::Fixed(_) => (),
                            Column::Parameter(i) => {
                                if params[*i].as_ref().is_some_and(|v| v != &ty) {
                                    return None;
                                }
                                params[*i] = Some(ty);
                            }
                        }
                        values.push(value);
                    }
                    let ty = owner(layout.id, params.into_iter().collect::<Option<_>>()?);
                    let value = if matches!(columns, [(_, Column::Fixed(Base::Int))]) {
                        values.pop()?
                    } else {
                        format!("(.record [{}])", values.join(","))
                    };
                    terms.push((ty, value));
                }
                _ => return None,
            }
        }
        terms.pop()
    }
}

fn leaf(e: &Expr) -> Option<String> {
    match e {
        Expr::Literal(Value::Num(n)) => Some(format!("(.literal ({n}))")),
        Expr::Read(i) => Some(format!("(.slot {})", i.checked_sub(1)?)),
        _ => None,
    }
}

impl Driver<'_> {
    pub(in super::super) fn report_packet(
        &mut self,
        before: String,
        value: &Data,
        layout: &[Source],
    ) {
        let Some(after) = self.attached.recipe(value) else {
            return;
        };
        let literals = layout
            .iter()
            .filter_map(|s| {
                let Source::Cell(i) = s else { return None };
                let Expr::Literal(Value::Num(n)) = self.cells.get(*i)? else {
                    return None;
                };
                Some((*i, n.to_string()))
            })
            .collect();
        self.effects.packets.push(Packet {
            tag: self.steps.len(),
            before,
            after,
            literals,
        });
    }
}
