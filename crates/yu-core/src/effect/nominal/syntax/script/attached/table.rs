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

impl Catalog {
    pub(in super::super) fn prerequisite_table(&self) -> Option<String> {
        let mut entries = Vec::new();
        if !self.layouts.values().any(|layout| {
            layout
                .entries
                .values()
                .flatten()
                .any(|d| !d.needs.is_empty())
        }) {
            return None;
        }
        for layout in self.layouts.values() {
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
                for (j, c) in rule.needs.iter().enumerate() {
                    conditions.push(format!(
                        "⟨{},[.var {},{}]⟩",
                        c.role.id,
                        c.param,
                        atom(c.key)
                    ));
                    if c.group != j {
                        equations.push(format!("shared {} 0 {j} 0", c.group));
                    }
                    if let Some(b) = c.expected {
                        equations.push(format!("(.var (.child {j} 0),{})", atom(b)));
                    }
                }
                let slots = rule
                    .rows
                    .iter()
                    .map(|item| match item {
                        Row::Child(j, k) => format!(".child {j} {k}"),
                        Row::Fixed(xs) => format!(".fixed {}", ops(xs)),
                    })
                    .collect::<Vec<_>>();
                entries.push(format!(
                    "(⟨{head},[{}],[(0,{value})],[{}]⟩,[{}])",
                    conditions.join(","),
                    equations.join(","),
                    slots.join(",")
                ));
            }
        }
        entries.sort();
        Some(format!("[{}]", entries.join(",")))
    }
}
