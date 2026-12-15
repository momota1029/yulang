//! Test export for ScriptPrerequisites. The table uses numeric constructor
//! identities, not source names. Encode n parameters as a right-nested
//! tuple so the Where kernel checks the full ordered list of inputs.
use super::*;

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
                let head = format!("⟨{role},[{receiver},{}]⟩", atom(key));
                let value = match rule.output {
                    Output::Direct(Column::Fixed(b)) => atom(b),
                    Output::Direct(Column::Parameter(i)) => format!("(.var (.input {i}))"),
                    Output::Child(j) => format!("(.var (.child {j} 0))"),
                };
                let mut conditions = Vec::new();
                let mut equations = Vec::new();
                let mut row_eqs = Vec::new();
                for (j, c) in rule.needs.iter().enumerate() {
                    conditions.push(format!(
                        "⟨{},[.var {},{}]⟩",
                        c.role.id,
                        c.param,
                        atom(c.key)
                    ));
                    for (k, entry) in c.rows.iter().enumerate() {
                        if !matches!(entry, Row::Child(p,q) if (*p,*q) == (j,k)) {
                            row_eqs.push(format!("(.child {j} {k},{})", slot(entry)));
                        }
                    }
                    if c.group != j {
                        equations.push(format!("shared {} 0 {j} 0", c.group));
                    }
                    if let Some(b) = c.expected {
                        equations.push(format!("(.var (.child {j} 0),{})", atom(b)));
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
        if body.key != Base::Int {
            return None;
        }
        let fields = layout.fields.as_deref()?;
        match body.checked.get()? {
            Calls::Delegate(plan) => {
                let (k, (_, Column::Parameter(param))) = fields
                    .iter()
                    .enumerate()
                    .find(|(_, (name, _))| *name == plan.field)?
                else {
                    return None;
                };
                let (role, _) = self.attached.signature(&plan.method)?;
                let j = rule.needs.iter().position(|need| {
                    need.param == *param && need.role.id == role.id && need.key == body.key
                })?;
                Some(format!(".delegate {j} {k}"))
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
