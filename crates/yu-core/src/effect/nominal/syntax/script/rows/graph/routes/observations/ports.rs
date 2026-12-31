//! Declaration-time stage spines and the common port table after solving.
use super::*;

pub(in super::super) fn registration(
    graph: &mut Graph,
    root: CallTarget,
    lambda: bool,
    stages: &[CallTarget],
    start: usize,
) {
    if REPORT.with_borrow(Option::is_some) {
        // Include the last continuation even if no stage was emitted for
        // it, and the input of every arrow whose shape was consulted.
        // The registration checker expects a name for the first stage.
        // Extend its private table by the single equation of DirectArrow.
        let direct = root;
        let index = |f: CallTarget| f.value().unwrap_or(graph.ports.len());
        let root = index(root);
        let mut read = BTreeSet::from([root]);
        let mut walked = Vec::new();
        for &i in stages {
            let a = i.arrow(graph).unwrap();
            walked.push(index(i));
            read.extend([index(i), a.input, a.output]);
        }
        let mut arrows = Vec::new();
        let mut computations = Vec::new();
        for i in read {
            if i == graph.ports.len() {
                arrows.push((i, arrow(direct.arrow(graph).unwrap())));
                continue;
            }
            if let Some(a) = graph.arrow_at(i) {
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
            "⟨{arrows:?}, {computations:?}, {root}, {lambda}, {declared}, {walked:?}, {actual:?}⟩"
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

/// Serialize the raw solved tables. Reusing Graph::exposes or the product
/// traversal here would make the boundary checker assume their answers.
pub(in super::super::super) fn full(g: &Graph) -> String {
    let names: BTreeSet<_> = g
        .products
        .values()
        .flat_map(|fs| fs.keys())
        .chain(g.required.values().flat_map(|keys| keys.iter()))
        .chain(g.optional.values().flatten())
        .collect();
    let ids: HashMap<_, _> = names.into_iter().enumerate().map(|(i, f)| (f, i)).collect();
    let mut arrows = Vec::new();
    let mut products = Vec::new();
    let mut required = Vec::new();
    let mut optional = Vec::new();
    let mut lists = Vec::new();
    let mut variants = Vec::new();
    let mut roots = Vec::new();
    let mut before = Vec::new();
    let mut bounds = Vec::new();
    for (i, port) in g.ports.iter().enumerate() {
        if let Some(a) = port.arrow_in(i, &g.arrows, &g.wide_arrows) {
            arrows.push((i, arrow(a)));
        }
        if let Some(fs) = g.products.get(&i) {
            products.push((i, fs.iter().map(|(k, &v)| (ids[k], v)).collect::<Vec<_>>()));
        }
        if let Some(fs) = g.required.get(&i) {
            let mut keys: Vec<_> = fs.iter().map(|k| ids[k]).collect();
            keys.sort_unstable();
            required.push((i, keys));
        }
        if let Some(fs) = g.optional.get(&i) {
            optional.push((i, fs.iter().map(|k| ids[k]).collect::<Vec<_>>()));
        }
        if let Some(child) = g.list_center(i) {
            lists.push((i, child));
        }
        if let Some(&(_, child)) = g.variants.get(&i) {
            variants.push((i, child));
        }
        if !g.product_bounds.is_empty() {
            if let Some(&root) = g.value_roots.get(i)
                && root != i
            {
                roots.push((i, root));
            }
            if !g.before[i].is_empty() {
                before.push((i, &g.before[i]));
            }
            if let Some(xs) = g.product_bounds.get(&i) {
                bounds.push((i, xs));
            }
        }
    }
    let n = g.ports.len();
    format!(
        "(Yulang.PortProjection.project ⟨{n}, {arrows:?}, {products:?}, {required:?}, {optional:?}, \
         {lists:?}, {variants:?}, {roots:?}, {before:?}, {bounds:?}⟩)"
    )
}
