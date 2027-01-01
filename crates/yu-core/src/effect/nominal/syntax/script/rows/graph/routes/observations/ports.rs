//! Declaration-time stage spines and the common port table after solving.
use super::*;

// Keep the arrow observations from declaration time. The live table can
// grow before propagation, so assign the private names only at replay.
#[derive(Clone)]
pub(super) struct Registration {
    arrows: Vec<(CallTarget, Stage)>,
    computations: Vec<Id>,
    root: CallTarget,
    lambda: bool,
    declared: usize,
    walked: Vec<CallTarget>,
    actual: Vec<Parameter>,
}

impl Registration {
    pub(super) fn render(&self, g: &Graph) -> String {
        let arrows: Vec<_> = self
            .arrows
            .iter()
            .map(|&(i, a)| (i.witness(g), arrow(a.witness(g))))
            .collect();
        let walked: Vec<_> = self.walked.iter().map(|i| i.witness(g)).collect();
        let actual: Vec<_> = self
            .actual
            .iter()
            .map(|p| (arrow(p.arrow.witness(g)), p.direct, p.declared))
            .collect();
        format!(
            "⟨{arrows:?}, {:?}, {}, {}, {}, {walked:?}, {actual:?}⟩",
            self.computations,
            self.root.witness(g),
            self.lambda,
            self.declared
        )
    }
}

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
        let mut read = HashSet::from([root]);
        for &i in stages {
            let a = i.arrow(graph).unwrap();
            read.extend([i, a.input.into(), a.output]);
        }
        let mut arrows = Vec::new();
        let mut computations = Vec::new();
        for i in read {
            if let Some(a) = i.arrow(graph) {
                arrows.push((i, a));
            }
            if let Some(id) = i.value()
                && graph.computations.contains_key(&id)
            {
                computations.push(id);
            }
        }
        arrows.sort_unstable_by_key(|(i, _)| i.witness(graph));
        computations.sort_unstable();
        let registration = Registration {
            arrows,
            computations,
            root,
            lambda,
            declared: graph.rows.len(),
            walked: stages.to_vec(),
            actual: graph.parameters[start..].to_vec(),
        };
        graph
            .replay
            .get_or_insert_default()
            .registrations
            .push(registration);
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
    project(g, 0)
}

pub(super) fn with_stages(g: &Graph) -> String {
    project(g, g.direct.stages.len())
}

fn project(g: &Graph, stages: usize) -> String {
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
    for i in 0..stages {
        let f = CallTarget::Direct(i);
        arrows.push((f.witness(g), arrow(f.arrow(g).unwrap().witness(g))));
    }
    let n = g.ports.len() + stages;
    format!(
        "(Yulang.PortProjection.project ⟨{n}, {arrows:?}, {products:?}, {required:?}, {optional:?}, \
         {lists:?}, {variants:?}, {roots:?}, {before:?}, {bounds:?}⟩)"
    )
}
