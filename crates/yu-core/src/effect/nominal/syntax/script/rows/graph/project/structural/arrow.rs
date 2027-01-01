//! Capture the graph inputs independently of the final ArrowRows.
//! The activation plan is checked elsewhere.
//! Keep the original variable, operation and erasure even with a plan.
use super::*;

impl Symbols {
    fn grant(&mut self, g: &Grant) -> String {
        let mask = match &g.permission {
            Permission::Hidden => "some []".to_string(),
            Permission::Glob => "none".to_string(),
            Permission::Only(ids) => format!("some {ids:?}"),
        };
        let names: Vec<_> = g
            .names
            .iter()
            .map(|x| {
                let next = self.names.len();
                *self.names.entry(x.clone()).or_insert(next)
            })
            .collect();
        format!("({mask},{names:?},{:?})", g.keys)
    }

    fn declared(&mut self, grants: &HashMap<Id, Grant>) -> String {
        let mut keys: Vec<_> = grants.keys().copied().collect();
        keys.sort_unstable();
        keys.iter()
            .map(|id| format!("({id},{})", self.grant(&grants[id])))
            .collect::<Vec<_>>()
            .join(",")
    }

    pub(super) fn effects(&mut self, g: &Graph, env: &Boundary) -> String {
        let mut actions: Vec<_> = g.computations.iter().collect();
        actions.sort_unstable();
        let mut alternatives: Vec<_> = g.alternatives.iter().collect();
        alternatives.sort_unstable();
        let declared = self.declared(&g.grants);
        let opened = self.declared(&g.opened);
        let mut inputs: Vec<_> = env.inputs.iter().collect();
        inputs.sort_unstable();
        let visible: Vec<_> = g
            .visible
            .iter()
            .map(routes::Visible::operations)
            .enumerate()
            .filter(|(_, ops)| !ops.is_empty())
            .map(|(i, ops)| {
                (
                    i,
                    ops.iter().map(|op| (op.parent, op.op)).collect::<Vec<_>>(),
                )
            })
            .collect();
        let paths = routes::observations::scc::paths(g);
        let mut tails: Vec<_> = env.tails.values().flatten().copied().collect();
        tails.sort_unstable();
        format!(
            "⟨{actions:?},{alternatives:?},[{declared}],[{opened}],{inputs:?},{visible:?},\
              {paths},{tails:?}⟩"
        )
    }

    pub(super) fn arrow(&mut self, rows: &ArrowRows) -> String {
        let args = rows
            .arguments
            .iter()
            .map(|(id, g)| format!("({id},{})", self.grant(g)))
            .collect::<Vec<_>>()
            .join(",");
        let result = self.atoms(&rows.result);
        format!("⟨[{args}],{},{result}⟩", rows.named_input)
    }

    pub(super) fn atoms(&mut self, atoms: &[Atom]) -> String {
        if let [Atom::Import(id, g, xs)] = atoms {
            format!(".imported {id} {} {xs:?}", self.grant(g))
        } else {
            let mut returns = Vec::new();
            let mut ops = Vec::new();
            for atom in atoms {
                match atom {
                    Atom::Import(..) => panic!("a row import must be a singleton"),
                    Atom::Return(id, how, removed, _) => {
                        assert!(ops.is_empty());
                        returns.push((*id, *how == Transport::Forward, removed));
                    }
                    Atom::Op(op, _) => ops.push((op.parent, op.op)),
                }
            }
            format!(".emitted {returns:?} {ops:?}")
        }
    }
}
