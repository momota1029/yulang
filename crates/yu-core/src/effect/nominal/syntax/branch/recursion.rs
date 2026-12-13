//! Closed first-order recursion in a script uses the ordinary compiler.
//! A dependency on a script-only definition keeps the whole caller SCC
//! in the script elaborator. No partly resolved group reaches inference.
use super::*;
use crate::recursive::graph;
use std::collections::HashSet;

#[derive(Default)]
pub(in super::super) struct Library {
    pub functions: Vec<Function>,
    pub sites: Vec<Node>,
    pub entries: HashMap<String, (Node, usize)>,
}

impl Prelude {
    pub(in super::super) fn recursive_library(&self, root: &Node) -> Library {
        let mut seen = HashSet::new();
        let mut shadowed = HashSet::new();
        let mut candidates = Vec::new();
        for item in root.children().filter(|n| n.kind() == K::BindingStatement) {
            let binding = self.binding(&item);
            let name = match &binding {
                Ok((name, ..)) => Some(name.clone()),
                Err(_) => item
                    .first_child()
                    .and_then(|h| h.first_child())
                    .and_then(|p| p.first_child())
                    .and_then(|id| super::super::identifier(&id).ok()),
            };
            if let Some(name) = name
                && !seen.insert(name.clone())
            {
                shadowed.insert(name);
            }
            if let Ok((name, Some(param), rhs)) = binding {
                candidates.push((name, param, rhs));
            }
        }
        candidates.retain(|(name, ..)| !shadowed.contains(name));
        if candidates.is_empty() {
            return Library::default();
        }
        let mut scope = Scope {
            lib: self,
            types: &self.exports,
            layouts: HashMap::new(),
            lifted: Vec::new(),
            base: candidates.len(),
            methods: &methods::Methods::default(),
            read_action: |_, site| Err(unsupported(site)),
            order: None,
            names: candidates
                .iter()
                .enumerate()
                .map(|(i, (name, ..))| (name.clone(), Name::Function(i)))
                .collect(),
            locals: Vec::new(),
        };
        let mut edges = vec![Vec::new(); candidates.len()];
        let mut bodies = Vec::new();
        for (i, (_, param, rhs)) in candidates.iter().enumerate() {
            let mut body = scope.function(param.clone(), rhs).ok();
            scope.locals.clear();
            scope.lifted.clear();
            scope.layouts.clear();
            if let Some(f) = &mut body
                && !calls(f, |target| edges[i].push(*target))
            {
                body = None;
            }
            bodies.push(body);
        }
        let unavailable = bodies
            .iter()
            .enumerate()
            .filter_map(|(i, b)| b.is_none().then_some(i));
        let parts = graph::partition(&edges, unavailable);
        let mut needed = vec![false; parts.members.len()];
        // Visit callers first. A selected cycle also needs its ordinary
        // dependencies, even when one was declared after the cycle.
        for (g, group) in parts.members.iter().enumerate().rev() {
            let i = group[0];
            if !parts.safe[g] || !(needed[g] || group.len() > 1 || edges[i].contains(&i)) {
                continue;
            }
            needed[g] = true;
            for &v in group {
                for &to in &edges[v] {
                    needed[parts.index[to]] = true;
                }
            }
        }
        let mut library = Library::default();
        let mut addresses = vec![0; candidates.len()];
        for (i, (name, _, rhs)) in candidates.into_iter().enumerate() {
            if needed[parts.index[i]] {
                // Address zero is the module initializer.
                let entry = library.functions.len() + 1;
                addresses[i] = entry;
                library.entries.insert(name, (rhs.clone(), entry));
                library.sites.push(rhs);
                library
                    .functions
                    .push(bodies[i].take().expect("closed dependency"));
            }
        }
        for f in &mut library.functions {
            calls(f, |target| *target = addresses[*target]);
        }
        library
    }
}

// The same walk identifies scalar dependencies and relocates their calls.
fn calls(f: &mut Function, mut visit: impl FnMut(&mut usize)) -> bool {
    let mut stack = vec![&mut f.body];
    stack.extend(&mut f.bindings);
    while let Some(e) = stack.pop() {
        match e {
            Expr::Literal(_) | Expr::Read(_) => (),
            Expr::Call(i, x) => {
                visit(i);
                stack.push(x);
            }
            Expr::Binary(_, a, b) => {
                stack.push(a);
                stack.push(b);
            }
            Expr::Branch(c, a, b) => {
                stack.push(c);
                stack.push(a);
                stack.push(b);
            }
            Expr::Abort(a) | Expr::Display(a) | Expr::Ascribe(_, a) | Expr::Index(_, a) => {
                stack.push(a)
            }
            Expr::Capture(_)
            | Expr::CapturedIndex(..)
            | Expr::Action(_)
            | Expr::Case(..)
            | Expr::Make(..) => return false,
        }
    }
    true
}
