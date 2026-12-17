//! Port slices observed before and after solving. Only visited ports have
//! entries. Unvisited children get distinct out-of-range indices, so dropping
//! a required visit cannot silently turn a child into a leaf.
use super::*;
use std::collections::BTreeMap;

pub(in super::super) fn registration(
    graph: &Graph,
    root: Id,
    lambda: bool,
    stages: &[Id],
    params: &[Parameter],
) {
    REPORT.with_borrow_mut(|report| {
        let Some(lines) = report else { return };
        // Include the last continuation even if no stage was emitted for
        // it, and the input of every arrow whose shape was consulted.
        let mut read = BTreeSet::from([root]);
        for &i in stages {
            let a = graph.ports[i].arrow.unwrap();
            read.extend([i, a.input, a.output]);
        }
        let mut arrows = Vec::new();
        let mut computations = Vec::new();
        for i in read {
            if let Some(a) = graph.ports[i].arrow {
                arrows.push((i, arrow(a)));
            }
            if graph.computations.contains_key(&i) {
                computations.push(i);
            }
        }
        let declared = graph.rows.len();
        let actual: Vec<_> = params.iter().map(|p| (arrow(p.arrow), p.direct, p.declared)).collect();
        lines.insert(format!(
            "Yulang.BoundaryRegistration.check {arrows:?} {computations:?} {root} {lambda} {declared} {stages:?} {actual:?} = true"
        ));
    });
}

pub(in super::super) fn arrows(
    g: &Graph,
    root: Id,
    follow_return: bool,
    order: &[Id],
    actual: &[Arrow],
) {
    REPORT.with_borrow_mut(|report| {
        let Some(lines) = report else { return };
        callbacks::scan(root, follow_return, order, actual);
        let slice = Slice::new(order.iter().copied());
        let table = slice.table(g, false);
        let root = slice.id(root);
        let order: Vec<_> = order.iter().map(|&i| slice.id(i)).collect();
        let actual: Vec<_> = actual.iter().map(|&a| slice.arrow(a)).collect();
        let check = if follow_return {
            "checkValue"
        } else {
            "checkHeads"
        };
        lines.insert(format!(
            "Yulang.BoundaryShape.{check} {table} {root} {order:?} {actual:?} = true"
        ));
    });
}

pub(in super::super) fn interface(
    g: &Graph,
    root: Id,
    order: &[(Id, bool)],
    inputs: &[Id],
    outputs: &[Id],
) {
    REPORT.with_borrow_mut(|report| {
        let Some(lines) = report else { return };
        let slice = Slice::new(order.iter().map(|&(i, _)| i));
        let table = slice.table(g, true);
        let mut actions = BTreeMap::new();
        let mut nonempty = BTreeSet::new();
        for &i in slice.0.keys() {
            if let Some(a) = g.ports[i].arrow {
                if let Some(action) = g.computations.get(&a.input) {
                    actions.insert(slice.id(a.input), g.paths(action));
                }
                if !g.rows[a.latent].is_empty() {
                    nonempty.insert(a.latent);
                }
            }
        }
        let root = slice.id(root);
        let order: Vec<_> = order.iter().map(|&(i, pos)| 2 * slice.id(i) + usize::from(!pos)).collect();
        let actions: Vec<_> = actions.into_iter().collect();
        let nonempty: Vec<_> = nonempty.into_iter().collect();
        let pure = &g.pure_rows;
        lines.insert(format!(
            "Yulang.BoundaryShape.checkInterface {table} {root} {order:?} {actions:?} {nonempty:?} {pure:?} {inputs:?} {outputs:?} = true"
        ));
    });
}

pub(super) fn full(g: &Graph) -> String {
    Slice::new(0..g.ports.len()).table(g, false)
}

struct Slice(BTreeMap<Id, Id>);

impl Slice {
    fn new(order: impl Iterator<Item = Id>) -> Self {
        let visited = order.collect::<BTreeSet<_>>();
        Self(
            visited
                .into_iter()
                .enumerate()
                .map(|(i, v)| (v, i))
                .collect(),
        )
    }

    fn id(&self, i: Id) -> Id {
        self.0.get(&i).copied().unwrap_or(self.0.len() + i)
    }

    fn arrow(&self, a: Arrow) -> Triple {
        (self.id(a.input), self.id(a.output), a.latent)
    }

    fn table(&self, g: &Graph, interface: bool) -> String {
        let mut rows = Vec::new();
        for &i in self.0.keys() {
            let a = option(g.ports[i].arrow.map(|a| self.arrow(a)));
            let fields = g.products.get(&i);
            let all = option(fields.map(|fs| fs.values().map(|&v| self.id(v)).collect::<Vec<_>>()));
            let mut exposed = Vec::new();
            let mut bounds = Vec::new();
            if interface {
                if let Some(fs) = fields {
                    for (key, &child) in fs {
                        if g.exposes(i, key) {
                            exposed.push(self.id(child));
                        }
                    }
                }
                if g.leaf(i) && !g.product_bounds.is_empty() {
                    visit(
                        g.value_root(i),
                        |j| &g.ports[j].before,
                        |j| {
                            if let Some(values) = g.product_bounds.get(&j) {
                                bounds.extend(values.iter().map(|&v| self.id(v)));
                            }
                        },
                    );
                }
            }
            let child: Vec<_> = g
                .lists
                .get(&i)
                .or_else(|| g.variants.get(&i).map(|(_, v)| v))
                .map(|&v| self.id(v))
                .into_iter()
                .collect();
            rows.push(format!("({a}, {all}, {exposed:?}, {child:?}, {bounds:?})"));
        }
        format!("[{}]", rows.join(", "))
    }
}
