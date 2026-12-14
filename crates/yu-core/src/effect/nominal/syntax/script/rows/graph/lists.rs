//! §4.7, §6.5. Literal elements flow into a fresh center. Transferring
//! an existing list links centers in both directions. Only real value
//! edges identify centers, never the shared skeleton of a hidden field.
use super::*;

impl Graph {
    pub fn list(&mut self, center: Id, provided: bool) -> Id {
        let id = self.port();
        self.lists.insert(id, center);
        self.list_sites.insert(id, provided);
        id
    }

    pub fn pin_list(&mut self, id: Id, item: Bound, input: bool) {
        let center = self.literal(item);
        self.require(center, item);
        self.lists.insert(id, center);
        self.list_sites.insert(id, input);
    }
}

#[derive(Default)]
pub(super) struct Centers {
    parent: HashMap<Id, Id>,
}

impl Centers {
    fn root(&mut self, mut i: Id) -> Id {
        while let Some(&p) = self.parent.get(&i) {
            if let Some(&next) = self.parent.get(&p) {
                self.parent.insert(i, next);
            }
            i = p;
        }
        i
    }

    pub(super) fn align(
        &mut self,
        g: &mut Graph,
        from: Id,
        to: Id,
        element: Id,
        class: &mut Vec<Id>,
        original: usize,
    ) -> Option<()> {
        let item = match (g.lists.get(&from), g.lists.get(&to)) {
            (Some(&a), Some(&b)) => {
                let (x, y) = (self.root(a), self.root(b));
                if x != y {
                    self.parent.insert(x.max(y), x.min(y));
                    // ListFlow.invariant. Upper bounds travel backwards
                    // through both endpoints, even after reopening.
                    g.flow(x, y);
                    g.flow(y, x);
                }
                return Some(());
            }
            (Some(&a), None) | (None, Some(&a)) => a,
            (None, None) => {
                if class.len() >= original + TREE_LIMIT {
                    return None;
                }
                class.push(element);
                g.port()
            }
        };
        g.lists.insert(from, item);
        g.lists.insert(to, item);
        Some(())
    }

    pub(super) fn finish(mut self, g: &mut Graph) {
        if !self.parent.is_empty() {
            for item in g.lists.values_mut() {
                *item = self.root(*item);
            }
        }
    }
}
