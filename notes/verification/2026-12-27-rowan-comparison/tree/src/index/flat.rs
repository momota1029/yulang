//! Original whole-root table, retained as the control.
use super::*;

#[derive(Clone)]
pub struct SyntaxNode<L> {
    tree: Rc<Vec<Occurrence>>,
    id: u32,
    marker: PhantomData<L>,
}

impl<L: Language> SyntaxNode<L> {
    pub fn new_root(green: GreenNode) -> Self {
        let mut rows = Vec::with_capacity(green.nodes() as usize);
        rows.push(Occurrence {
            green,
            parent: 0,
            index: 0,
            start: 0.into(),
        });
        // Preorder, using the completed parent links to unwind. Never use
        // the process stack, even for a deeply nested fragment.
        let (mut id, mut slot) = (0u32, 0usize);
        loop {
            let parent = &rows[id as usize];
            let slots = parent.green.slots();
            if let Some((i, child)) = slots
                .iter()
                .enumerate()
                .skip(slot)
                .find(|(_, s)| s.element.as_node().is_some())
            {
                let next = Occurrence {
                    green: child.element.as_node().unwrap().clone(),
                    parent: id,
                    index: u32::try_from(i).unwrap(),
                    start: parent.start + child.at,
                };
                debug_assert_eq!(id + child.before, rows.len() as u32);
                id = rows.len() as u32;
                rows.push(next);
                slot = 0;
            } else if id != 0 {
                slot = parent.index as usize + 1;
                id = parent.parent;
            } else {
                break;
            }
        }
        debug_assert_eq!(rows.len(), rows[0].green.nodes() as usize);
        Self {
            tree: Rc::new(rows),
            id: 0,
            marker: PhantomData,
        }
    }
    fn row(&self) -> &Occurrence {
        &self.tree[self.id as usize]
    }
    fn at(&self, id: u32) -> Self {
        Self {
            tree: self.tree.clone(),
            id,
            marker: PhantomData,
        }
    }
    pub(super) fn data(&self) -> &GreenNodeData {
        &self.row().green
    }
    pub(super) fn located(&self) -> (&GreenNodeData, TextSize) {
        let row = self.row();
        (&row.green, row.start)
    }
    pub(super) fn child_at(&self, _index: usize, slot: &Slot) -> Self {
        self.at(self.id + slot.before)
    }
    pub fn index(&self) -> usize {
        self.row().index as usize
    }
    pub fn parent(&self) -> Option<Self> {
        (self.id != 0).then(|| self.at(self.row().parent))
    }
    pub fn descendants(&self) -> impl Iterator<Item = Self> + use<L> {
        let root = self.clone();
        (self.id..self.id + self.row().green.nodes()).map(move |id| root.at(id))
    }
    pub fn next_sibling(&self) -> Option<Self> {
        let next = self.id + self.row().green.nodes();
        let row = self.tree.get(next as usize)?;
        (row.parent == self.row().parent).then(|| self.at(next))
    }
}
