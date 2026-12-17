//! Declaration-time stage spines and the common port table after solving.
use super::*;

pub(in super::super) fn registration(
    graph: &mut Graph,
    root: Id,
    lambda: bool,
    stages: &[Id],
    start: usize,
) {
    if REPORT.with_borrow(Option::is_some) {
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
        let actual: Vec<_> = graph.parameters[start..]
            .iter()
            .map(|p| (arrow(p.arrow), p.direct, p.declared))
            .collect();
        graph.replay.get_or_insert_default().registrations.push(format!(
            "⟨{arrows:?}, {computations:?}, {root}, {lambda}, {declared}, {stages:?}, {actual:?}⟩"
        ));
    }
}

pub(in super::super) fn arrows(g: &Graph, root: Id, follow: bool, order: &[Id], actual: &[Arrow]) {
    let Some(log) = &g.replay else { return };
    let mut pass = log.pass.borrow_mut();
    let arrows: Vec<_> = actual.iter().copied().map(arrow).collect();
    if pass.worklist {
        pass.scans.insert((root, follow, order.to_vec(), arrows));
    } else {
        assert!(follow);
        let (_, _, input, output, _) = pass.bounds.last_mut().unwrap();
        let dest = if input.0.is_empty() { input } else { output };
        assert!(dest.0.is_empty());
        *dest = (order.to_vec(), arrows);
    }
}

pub(in super::super) fn interface(
    g: &Graph,
    root: Id,
    order: &[(Id, bool)],
    inputs: &[Id],
    outputs: &[Id],
) {
    if let Some(log) = &g.replay {
        let order = order
            .iter()
            .map(|&(i, pos)| 2 * i + usize::from(!pos))
            .collect();
        log.pass.borrow_mut().interfaces.push((
            root,
            order,
            inputs.to_vec(),
            outputs.to_vec(),
            vec![],
        ));
    }
}

pub(super) fn full(g: &Graph) -> String {
    let mut rows = Vec::new();
    for i in 0..g.ports.len() {
        let a = option(g.ports[i].arrow.map(arrow));
        let fields = g.products.get(&i);
        let all = option(fields.map(|fs| fs.values().copied().collect::<Vec<_>>()));
        let mut exposed = Vec::new();
        let mut bounds = Vec::new();
        if let Some(fs) = fields {
            for (key, &child) in fs {
                if g.exposes(i, key) {
                    exposed.push(child);
                }
            }
        }
        if g.leaf(i) && !g.product_bounds.is_empty() {
            visit(
                g.value_root(i),
                |j| &g.ports[j].before,
                |j| {
                    if let Some(values) = g.product_bounds.get(&j) {
                        bounds.extend(values.iter().copied());
                    }
                },
            );
        }
        let child: Vec<_> = g
            .lists
            .get(&i)
            .or_else(|| g.variants.get(&i).map(|(_, v)| v))
            .copied()
            .into_iter()
            .collect();
        rows.push(format!("({a}, {all}, {exposed:?}, {child:?}, {bounds:?})"));
    }
    format!("[{}]", rows.join(", "))
}
