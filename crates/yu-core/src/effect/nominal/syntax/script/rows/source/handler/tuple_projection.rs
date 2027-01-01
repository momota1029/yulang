//! ProjectionCuts.cut_iff. After the receiver probe has established
//! width, keep the width requirement once and each selected edge in order.
//! Never identify two results, even for two reads of the very same slot.
use super::*;
use rustc_hash::FxHashMap;
use std::collections::hash_map::Entry;

pub(super) fn finish(
    g: &mut Graph,
    solved: &Graph,
    dots: &[Dot],
    schedule: &Schedule,
) -> Option<()> {
    #[cfg(test)]
    if tests::DISABLED.get() {
        return None;
    }
    if !matches!(dots[0].key, Field::Index(_))
        || !g.read_only_positions()
        || !solved.read_only_positions()
    {
        return None;
    }
    let mut tuples = FxHashMap::default();
    let mut sources = Vec::with_capacity(dots.len());
    let mut count = 0usize;
    for dot in dots {
        let Field::Index(index) = dot.key else {
            return None;
        };
        if dot.index.is_some() || schedule.frozen.contains_key(&dot.site) {
            return None;
        }
        let id = dot.value;
        let fields = match tuples.entry(id) {
            Entry::Occupied(entry) => entry.into_mut(),
            Entry::Vacant(entry) => {
                if !g.closed_product(id) {
                    return None;
                }
                // Use only original ports. A solved probe can have its own
                // expanded children, even when the key sets happen to agree.
                let items = g.products.get(&id)?;
                if !items.iter().eq(solved.products.get(&id)?.iter()) {
                    return None;
                }
                let mut fields = Vec::with_capacity(items.len());
                for (i, (key, &child)) in items.iter().enumerate() {
                    if key != &Field::Index(i) || !solved.leaf(child) {
                        return None;
                    }
                    fields.push(child);
                }
                entry.insert(fields)
            }
        };
        sources.push(*fields.get(index)?);
        count = count.checked_add(fields.len())?;
    }
    // The extra snapshot pays for itself only on repeated projections.
    if tuples.len() == dots.len() || count <= g.next_port() {
        return None;
    }
    let mut proposed = g.snapshot();
    let first = proposed.next_port();
    for (dot, source) in dots.iter().zip(sources) {
        proposed.enter_module(&dot.node);
        proposed.note_result_field_view(dot.value, &dot.key, dot.result);
        dot.share_field_uses(&mut proposed);
        proposed.tuple_reads.push(dot.value);
        proposed.flow(source, dot.result);
        proposed.include(dot.action, dot.now);
    }
    debug_assert_eq!(first, proposed.next_port());
    proposed.reserve_projection_gap(count);
    // An unused sibling of a structured value can still spend TREE_LIMIT
    // on expansion. Prove flatness again with consumers attached. On any
    // failure let the original solver determine the diagnostic and order.
    if !finish_graph(&mut proposed, &[])?
        || !proposed.read_only_positions()
        || !tuples.iter().all(|(id, fields)| {
            proposed
                .products
                .get(id)
                .is_some_and(|p| p.len() == fields.len())
                && fields.iter().all(|&i| proposed.leaf(i))
        })
        || !dots.iter().all(|d| proposed.leaf(d.result))
    {
        return None;
    }
    #[cfg(test)]
    tests::SAVED.update(|n| n + count);
    *g = proposed;
    Some(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::cell::Cell;

    thread_local! {
        pub(super) static DISABLED: Cell<bool> = const { Cell::new(false) };
        pub(super) static SAVED: Cell<usize> = const { Cell::new(0) };
    }

    fn compare(src: &str) -> usize {
        let lib = Prelude::standard().unwrap();
        let run = |disabled| {
            DISABLED.set(disabled);
            SAVED.set(0);
            let check = lib.check_at(src.into(), None, true);
            let execute = lib.inspect_at(src.into(), None).map(|(s, types)| {
                let mut out = Vec::new();
                let result = s.run(&mut out, 1024);
                (types, out, format!("{result:?}"))
            });
            (check, execute)
        };
        let old = run(true);
        assert_eq!(run(false), old, "{src}");
        SAVED.get()
    }

    #[test]
    fn repeated_columns_keep_their_own_results() {
        let saved = compare("our f x = {my p = (x,x,x,x); (p.0,p.1,p.0,p.2,p.0,p.0)}\nsay: f 2");
        assert!(saved >= 24, "{saved}");
    }

    #[test]
    fn the_call_can_fail_after_the_body_was_projected() {
        let src = "our f x = {my p = (x,true,x,x); (p.0,p.1+1,p.0,p.2,p.0,p.0)}\nsay: f 2";
        assert!(compare(src) >= 24);
        assert!(
            Prelude::standard()
                .unwrap()
                .check_at(src.into(), None, true)
                .is_err()
        );
    }

    #[test]
    fn structured_siblings_and_out_of_range_reads_use_full_width() {
        for s in [
            "our f x = {my p = (x,x,(x,x),x); (p.0,p.1,p.0,p.3,p.0,p.0)}\nsay: f 2",
            "our f x = {my p = (x,x,x,x); (p.0,p.1,p.0,p.4,p.0,p.0)}\nsay: f 2",
        ] {
            assert_eq!(compare(s), 0, "{s}");
        }
    }
}
