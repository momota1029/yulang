//! Replay carrier selection without trusting DFS roots, the blocked
//! components or the actual decision. Only direct adjacency, the
//! observable ports and raw role occurrences are read from the graph.
use super::*;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;

type Edges = Vec<(Id, Id)>;
type Scopes = BTreeMap<*const attached::Signature, usize>;

fn obstacles(g: &Graph) -> Vec<usize> {
    vec![
        usize::from(g.probing),
        g.members.len().abs_diff(1),
        usize::from(g.initializer.is_some()),
        usize::from(!g.shared.is_empty()),
        g.weak_names.len(),
        g.list_heads.len(),
        g.variants.len(),
        g.defaults.len(),
        usize::from(g.template.is_some()),
        g.product_bounds.len(),
        g.pure_rows.len(),
        g.displays.len(),
        g.rigid.len(),
        g.computations.len(),
        g.grants.len(),
        usize::from(g.families.is_some()),
        g.conversions.len(),
        g.handled.len(),
        g.local_rows.len(),
        g.operations.len(),
        usize::from(g.has_suffixes()),
        usize::from(g.has_assumptions()),
        g.value_roots.len(),
        g.elements
            .iter()
            .filter(|(_, k, _)| {
                let Some(k) = k else {
                    return true;
                };
                k.explicit
                    || k.collection
                    || !k.consumed.is_empty()
                    || k.member.is_none()
                    || !k.declaration.as_ref().is_some_and(|d| d.unary.is_some())
            })
            .count(),
    ]
}

fn interface(g: &Graph) -> (Vec<Id>, Edges) {
    let offset = g.ports.len();
    let mut visible = BTreeSet::new();
    let mut es = Vec::new();
    for (i, p) in g.ports.iter().enumerate() {
        if p.annotated()
            || p.dividing()
            || p.upper.is_some()
            || p.lower != Bound::NEVER
            || p.arrow.is_some()
            || g.products.contains_key(&i)
        {
            visible.insert(i);
        }
        es.extend(g.before[i].iter().map(|&j| (j, i)));
    }
    for (i, r) in g.rows.iter().enumerate() {
        es.extend(r.iter().map(|&j| (offset + j, offset + i)));
    }
    // Descend from all public value roots. The actual classifier walks
    // Graph::interface, which also handles shapes outside this fragment.
    let mut todo = g.members.clone();
    todo.extend_from_slice(&g.projections);
    let mut visited = BTreeSet::new();
    while let Some(p) = todo.pop() {
        if !visited.insert(p) {
            continue;
        }
        visible.insert(p);
        if let Some(a) = g.arrow_at(p) {
            todo.extend([a.input, a.output]);
            visible.insert(offset + a.latent);
        }
        if let Some(xs) = g.products.get(&p) {
            todo.extend(xs.values().copied());
        }
    }
    for (&i, &(j, _)) in &g.calls {
        visible.extend([offset + i, offset + j]);
    }
    for &(a, b, _) in &g.origins.calls_at {
        visible.extend([a, b]);
    }
    for &(a, b, _) in &g.operators {
        visible.extend([a, b]);
    }
    for &(a, b, _) in &g.comparisons {
        visible.extend([a, b]);
    }
    visible.extend(g.origins.direct_demands.iter().map(|&(i, _)| i));
    (visible.into_iter().collect(), es)
}

fn atoms(g: &Graph, scopes: &mut Scopes) -> String {
    let offset = g.ports.len();
    let mut atoms = Vec::new();
    for (source, selector, item) in &g.elements {
        let k = selector.as_ref().unwrap();
        let role = k.declaration.as_ref().unwrap();
        let m = k.member.as_ref().unwrap();
        let next = scopes.len();
        let scope = *scopes.entry(Arc::as_ptr(role)).or_insert(next);
        let mut ports = vec![*source, *item];
        if *source != k.port {
            ports.push(k.port);
        }
        ports.extend(k.rows.iter().map(|(_, row)| offset + row));
        let rows: Vec<_> = k.rows.iter().map(|&(id, _)| id).collect();
        atoms.push(format!(
            "⟨({}, {}, {:?}, {:?}), ({}, {}), {:?}⟩",
            role.id, scope, m.name, rows, m.range.start, m.range.end, ports
        ));
    }
    atoms.join(", ")
}

pub(super) fn record(
    old: &Graph,
    new: &Graph,
    c: Option<&Components>,
    choices: &[(Range<usize>, Id, Decision)],
    out: &mut String,
) {
    let mut validation = obstacles(old);
    let Some(c) = c else {
        for (_, _, d) in choices {
            assert_eq!(*d, Decision::Blocked);
            writeln!(out,"example : Projection.Selection.assess ⟨[],[]⟩ [] [] {validation:?} [] .blocked = true := by decide +kernel").unwrap();
        }
        return;
    };
    let (visible, links) = interface(old);
    let mut scopes = Scopes::new();
    let original = atoms(old, &mut scopes);
    let observed = atoms(new, &mut scopes);
    let src = format!("⟨{visible:?}, [{original}]⟩");
    let dst = format!("⟨{visible:?}, [{observed}]⟩");
    let mut forward = BTreeMap::new();
    let mut backward = BTreeMap::new();
    for (group, owner, d) in choices {
        let stale = group
            .clone()
            .enumerate()
            .filter(|(slot, i)| {
                let Some((source, k, item)) = old.elements.get(*i) else {
                    return true;
                };
                if k.as_ref().unwrap().port != *source {
                    return true;
                }
                let site = k.as_ref().unwrap().member.as_ref().unwrap().range.start;
                old.role_slots
                    .as_ref()
                    .unwrap()
                    .outgoing
                    .get(&(*item, site))
                    != Some(&(*owner, *slot))
            })
            .count();
        validation.push(stale);
        let expected = match *d {
            Decision::Blocked => ".blocked".into(),
            Decision::None => ".none".into(),
            Decision::Many => ".many".into(),
            Decision::Only(i) => format!("(.only {i})"),
        };
        let slots: Vec<_> = group.clone().collect();
        let emit = |answer: &str, want: bool| {
            format!(
                "example : Projection.Selection.assess {src} {links:?} {:?} {validation:?} {slots:?} {answer} = {want} := by decide +kernel\n",
                c.forest
            )
        };
        out.push_str(&emit(&expected, true));
        let wrong = if *d == Decision::Many {
            ".none"
        } else {
            ".many"
        };
        out.push_str("-- incorrect component count\n");
        out.push_str(&emit(wrong, false));
        validation.pop();
        let Decision::Only(focus) = *d else {
            continue;
        };
        let (input, key, result) = &old.elements[focus];
        for i in group.clone().filter(|&i| i != focus) {
            let (hidden, k, item) = &old.elements[i];
            forward.insert(c.class[*hidden], *input);
            backward.insert(c.class[*item], *result);
            for ((_, r), (_, v)) in k
                .as_ref()
                .unwrap()
                .rows
                .iter()
                .zip(&key.as_ref().unwrap().rows)
            {
                backward.insert(c.class[c.row + r], c.row + v);
            }
        }
    }
    if forward.is_empty() {
        assert_eq!(src, dst);
        return;
    }
    let expand = |map: BTreeMap<Id, Id>| -> Edges {
        c.class
            .iter()
            .enumerate()
            .filter_map(|(i, r)| Some((i, *map.get(r)?)))
            .collect()
    };
    let f = expand(forward);
    let g = expand(backward);
    let emit = |edges: &Edges, want: bool| {
        format!(
            "example : Projection.diagonal {src} {dst} {edges:?} {f:?} {g:?} = {want} := by decide +kernel\n"
        )
    };
    out.push_str(&emit(&links, true));
    let mut connected = links;
    connected.push((f[0].0, c.class.len()));
    out.push_str("-- a hidden input acquires an external bound\n");
    out.push_str(&emit(&connected, false));
    if !c.forest.is_empty() {
        writeln!(out,"-- missing tree edge\nexample : Projection.Selection.spanning {:?} {:?} = false := by decide +kernel",
            &connected[..connected.len()-1],&c.forest[1..]).unwrap();
    }
}
