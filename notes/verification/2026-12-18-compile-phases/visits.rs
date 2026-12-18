// Only in the temporary census worktree. Keep nodes from different roots distinct.
use std::cell::RefCell;
use std::collections::{BTreeMap, HashSet};
use yu_syntax::SyntaxNode;

#[derive(Default, serde::Serialize)]
pub struct Visits {
    pub total: usize,
    pub distinct: usize,
    #[serde(skip)]
    seen: HashSet<(SyntaxNode, Option<SyntaxNode>)>,
}

type Counts = BTreeMap<&'static str, Visits>;
thread_local! {
    static COUNTS: RefCell<Option<Counts>> = const { RefCell::new(None) };
}

pub fn start() {
    COUNTS.replace(Some(Counts::new()));
}

pub fn stop() -> Counts {
    COUNTS.take().unwrap()
}

pub fn visit(name: &'static str, node: &SyntaxNode, site: Option<&SyntaxNode>) {
    COUNTS.with_borrow_mut(|slot| {
        if let Some(counts) = slot {
            let v = counts.entry(name).or_default();
            v.total += 1;
            v.seen.insert((node.clone(), site.cloned()));
            v.distinct = v.seen.len();
        }
    });
}
