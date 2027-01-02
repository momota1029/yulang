pub(super) fn inventory(b: &Book) -> [usize; 4] {
    [
        b.len(),
        b.iter().map(|s| s.answers.len()).sum(),
        b.iter().map(|s| s.answers.items().len()).sum(),
        entry_root(b).map_or(0, |n| u32::from(n.text_range().len()) as usize),
    ]
}

pub(super) fn entry_root(b: &Book) -> Option<Node> {
    b.last()?.domain.as_ref().map(|d| d.root.clone())
}

pub(super) fn weak_outputs(b: &Book) -> Vec<Weak<Scheme>> {
    let mut distinct = std::collections::HashSet::new();
    let mut weak = Vec::new();
    for s in &b.steps {
        for (_, a) in s.answers.items() {
            let p = &a.changes;
            for value in p
                .headers
                .iter()
                .filter_map(|h| h.scheme.as_ref())
                .chain(local_schemes(&p.plans))
            {
                if distinct.insert(Arc::as_ptr(value)) {
                    weak.push(Arc::downgrade(value));
                }
            }
        }
    }
    weak
}
