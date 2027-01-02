use super::*;

// Give each currently live allocation an integer local to this Book.
// A shared allocation can have several owners. Keep all of them in the log.
pub(super) fn dump(book: &Book, d: &Driver<'_>) {
    let mut ids = Map::default();
    let mut record = |kind: &'static str, key: *const ()| {
        let n = ids.len();
        let index = ids.entry(key).or_insert(n);
        eprintln!("edge {kind} {index}");
    };
    for (step, s) in book.steps.iter().enumerate() {
        for (visit, answer) in s.answers.items() {
            let p = &answer.changes;
            let node = &p.headers[0].body;
            let span = node.text_range();
            let module = d
                .link
                .unwrap()
                .documentation_program(&node.ancestors().last().unwrap())
                .map_or("-", |m| m.file());
            eprintln!(
                "vertex {step} {visit} {module} {} {} {}",
                u32::from(span.start()),
                u32::from(span.end()),
                answer.eligible as u8
            );
            let roots = p
                .headers
                .iter()
                .filter_map(|h| h.scheme.as_ref())
                .chain(local_schemes(&p.plans));
            for scheme in roots.clone() {
                record("scheme", Arc::as_ptr(scheme).cast());
            }
            for r in &answer.seen.reads {
                if let Some(w) = &r.old
                    && w.strong_count() > 0
                {
                    record("read", w.as_ptr().cast());
                }
            }
            graph::representations::study_edges(roots, &p.plans, &mut record);
        }
    }
}
