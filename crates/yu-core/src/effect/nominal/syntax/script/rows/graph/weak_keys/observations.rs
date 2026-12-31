use super::*;

const NS: &str = "Yulang.UnifiedInference.SccProjection.WeakFields";

// Serialize the stored type independently. Only the observation uses
// Rust's walk to identify the actual order and the emitted ports.
pub(super) fn shape(
    traces: &mut Vec<String>,
    ty: &Ty,
    owner: usize,
    shared: &stored::Slots,
    visited: &[(*const Ty, bool)],
    inputs: &[Id],
) {
    attached::output_replay::observe(|log| {
        fn number<'a>(
            t: &'a Ty,
            ids: &mut HashMap<*const Ty, usize>,
            queue: &mut Vec<&'a Ty>,
        ) -> usize {
            *ids.entry(std::ptr::from_ref(t)).or_insert_with(|| {
                queue.push(t);
                queue.len() - 1
            })
        }

        let mut ids = HashMap::new();
        let mut queue = Vec::new();
        let mut ports = Vec::new();
        let mut labels = Vec::new();
        let mut named = false;
        number(ty, &mut ids, &mut queue);
        while let Some(&t) = queue.get(ports.len()) {
            let port = match t {
                Ty::Arrow(x, _, y) => {
                    let left = number(x, &mut ids, &mut queue);
                    let right = number(y, &mut ids, &mut queue);
                    format!("(some ({left},{right},0),none,[],[],[])")
                }
                Ty::Product(parts, layout)
                    if layout.spread.is_none() && layout.sources.is_empty() =>
                {
                    named |= parts.keys().any(|f| matches!(f, Field::Name(_)));
                    let children = parts
                        .values()
                        .map(|part| number(part, &mut ids, &mut queue))
                        .collect::<Vec<_>>();
                    format!("(none,some {children:?},{children:?},[],[])")
                }
                _ => {
                    if let Ty::Input(i, _) = t {
                        labels.push((ports.len(), *i));
                    }
                    "(none,none,[],[],[])".into()
                }
            };
            ports.push(port);
        }

        let ports = ports.join(",");
        let slots = shared.values.iter().collect::<Vec<_>>();
        let order = visited
            .iter()
            .map(|(node, pos)| 2 * ids[node] + usize::from(!pos))
            .collect::<Vec<_>>();
        let sample = format!("⟨[{ports}],{labels:?},{owner},{slots:?}⟩");
        traces.push(format!("({sample},{order:?},{inputs:?})"));
        let verify = format!("{NS}.check {sample}");
        log.insert(format!("{verify} {order:?} {inputs:?} = true"));
        if let Some((_, missing)) = inputs.split_first() {
            log.cover("declared weak record field", named);
            log.insert(format!("{verify} {order:?} {missing:?} = false"));
            log.insert(format!("{verify} {:?} {inputs:?} = false", &order[1..]));
        }
    });
}

pub(super) fn inputs(
    table: &Bindings,
    g: &Graph,
    open: &HashSet<Id>,
    visits: &[Id],
    actual: &HashSet<Id>,
) {
    attached::output_replay::observe(|log| {
        let fields = (0..g.ports.len())
            .map(|i| {
                g.products
                    .get(&i)
                    .into_iter()
                    .flatten()
                    .map(|(key, &id)| {
                        (
                            id,
                            matches!(key, Field::Index(_)),
                            g.required.get(&i).is_some_and(|r| r.contains(key)),
                            g.optional.get(&i).is_some_and(|r| r.contains(key)),
                        )
                    })
                    .collect::<Vec<_>>()
            })
            .collect::<Vec<_>>();
        let annotations = g
            .ports
            .iter()
            .enumerate()
            .filter_map(|(i, p)| p.annotated().then_some(i))
            .collect::<Vec<_>>();
        let sorted = |ids: &HashSet<Id>| {
            let mut ids = ids.iter().copied().collect::<Vec<_>>();
            ids.sort_unstable();
            ids
        };
        let roots = sorted(&table.declared);
        let traces = table.traces.join(",");
        let open = sorted(open);
        let result = sorted(actual);
        let check = format!(
            "{NS}.inputs ⟨[{traces}],{roots:?},#{fields:?},{visits:?}⟩ {open:?} {annotations:?}"
        );
        log.insert(format!("{check} {result:?} = true"));
        if let Some((&i, _)) = result.split_first() {
            let mut omit = result.clone();
            let j = result
                .iter()
                .find(|&&x| !roots.contains(&x) && !open.contains(&x))
                .copied();
            log.cover("later weak product", j.is_some());
            omit.retain(|&x| x != j.unwrap_or(i));
            log.insert(format!("{check} {omit:?} = false"));
        }
    });
}
