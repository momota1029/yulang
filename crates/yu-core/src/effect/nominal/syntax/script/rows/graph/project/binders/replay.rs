//! Read the original graph without reusing the traversal's adjacency list.
//! Flatten the pieces *after* grouping and restoring the original IDs,
//! so omissions during generalization are observable.
use super::*;
mod projection;

impl Graph {
    pub(super) fn record_cut(
        &self,
        split: &HashMap<Id, stored::ProjectionScheme>,
        owners: &[Option<Id>],
        out: &mut String,
    ) {
        let mut labels: Vec<_> = split.keys().copied().collect();
        labels.sort_unstable();
        let base = self.ports.len();
        let mut exposed = Vec::new();
        let mut parts = Vec::new();
        for root in labels {
            let mut ports = Vec::new();
            self.interface([root], |p, _| {
                if self.leaf(p) {
                    ports.push(p);
                }
                if let Some(a) = self.ports[p].arrow {
                    ports.push(base + a.latent);
                }
            });
            ports.sort_unstable();
            exposed.push((root, ports));
            parts.push((root, split[&root].1.concat()));
        }
        let mut links = Vec::new();
        for (i, p) in self.ports.iter().enumerate() {
            links.extend(
                p.before
                    .iter()
                    .copied()
                    .chain([self.value_root(i)])
                    .filter(|&j| j != i)
                    .map(|j| (i, j)),
            );
        }
        for (i, r) in self.rows.iter().enumerate() {
            links.extend(
                r.iter()
                    .copied()
                    .chain([self.row_root(i)])
                    .filter(|&j| j != i)
                    .map(|j| (base + i, base + j)),
            );
        }
        let requests: Vec<_> = self
            .elements
            .iter()
            .map(|(i, k, j)| {
                let k = k.as_ref().unwrap();
                let mut ports = vec![*i, k.port, *j];
                ports.extend(k.rows.iter().map(|(_, r)| base + r));
                ports
            })
            .collect();
        let marks: Vec<_> = owners
            .iter()
            .map(|o| o.map_or("none".into(), |v| format!("some {v}")))
            .collect();
        let emit = |links: &[(Id, Id)], parts: &[(Id, Vec<usize>)], ok: bool| {
            format!(
                "example : checkCut ⟨{exposed:?}, {links:?}, {requests:?}⟩ ⟨[{}], {parts:?}⟩ = {ok} := by decide +kernel\n",
                marks.join(", ")
            )
        };
        out.push_str(&emit(&links, &parts, true));
        let mut missing = parts.clone();
        missing
            .iter_mut()
            .find(|(_, xs)| !xs.is_empty())
            .unwrap()
            .1
            .pop();
        out.push_str("-- missing request\n");
        out.push_str(&emit(&links, &missing, false));
        if let [(_, xs), (_, ys), ..] = exposed.as_slice()
            && let (Some(&x), Some(&y)) = (xs.first(), ys.first())
        {
            links.push((x, y));
            out.push_str("-- crossed binding dependency\n");
            out.push_str(&emit(&links, &parts, false));
        }
    }
}
