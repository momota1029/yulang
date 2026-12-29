//! An immutable root already has the offsets of its immediate children.
//! Number each such child (usually a declaration) and its descendants
//! independently so a new root can reuse every unchanged child's table.
use super::*;

#[derive(Clone)]
pub struct SyntaxNode<L> {
    root: Rc<GreenNode>,
    // The root has no slot. Otherwise this is a slot in the current root,
    // including any tokens preceding the fragment.
    top: u32,
    // Zero denotes the fragment itself. Only descendants have table rows.
    local: u32,
    marker: PhantomData<L>,
}

const ROOT: u32 = u32::MAX;

impl<L: Language> SyntaxNode<L> {
    pub fn new_root(green: GreenNode) -> Self {
        #[cfg(feature = "index-counters")]
        crate::counters::open(&green);
        Self {
            root: Rc::new(green),
            top: ROOT,
            local: 0,
            marker: PhantomData,
        }
    }

    fn at(&self, top: u32, local: u32) -> Self {
        Self {
            root: self.root.clone(),
            top,
            local,
            marker: PhantomData,
        }
    }

    fn fragment(&self) -> (&GreenNodeData, TextSize) {
        let slot = &self.root.slots()[self.top as usize];
        (slot.element.as_node().unwrap(), slot.at)
    }

    // A node and its byte position come from the same row. Keep the two
    // offsets separate until a caller actually needs the absolute position.
    #[inline]
    fn parts(&self) -> (&GreenNodeData, TextSize, TextSize) {
        if self.top == ROOT {
            return (&self.root, 0.into(), 0.into());
        }
        let (owner, base) = self.fragment();
        if self.local == 0 {
            (owner, base, 0.into())
        } else {
            let row = owner.row(self.local);
            (&row.green, base, row.start)
        }
    }

    pub(super) fn data(&self) -> &GreenNodeData {
        self.parts().0
    }

    pub(super) fn located(&self) -> (&GreenNodeData, TextSize) {
        let (node, base, relative) = self.parts();
        (node, base + relative)
    }

    pub fn index(&self) -> usize {
        if self.top == ROOT {
            return 0;
        }
        if self.local == 0 {
            return self.top as usize;
        }
        self.fragment().0.row(self.local).index as usize
    }

    pub fn parent(&self) -> Option<Self> {
        if self.top == ROOT {
            return None;
        }
        if self.local == 0 {
            return Some(self.at(ROOT, 0));
        }
        Some(self.at(self.top, self.fragment().0.row(self.local).parent))
    }

    pub(super) fn child_at(&self, index: usize, slot: &Slot) -> Self {
        if self.top == ROOT {
            let top = u32::try_from(index).unwrap();
            assert_ne!(top, ROOT);
            self.at(top, 0)
        } else {
            self.at(self.top, self.local + slot.before)
        }
    }

    pub fn next_sibling(&self) -> Option<Self> {
        if self.top == ROOT {
            return None;
        }
        if self.local == 0 {
            let (i, _) = next_fragment(&self.root, self.top as usize + 1)?;
            return Some(self.at(i, 0));
        }
        let (owner, _) = self.fragment();
        let row = owner.row(self.local);
        let next = self.local + row.green.nodes();
        (next < owner.nodes() && owner.row(next).parent == row.parent)
            .then(|| self.at(self.top, next))
    }

    pub fn descendants(&self) -> impl Iterator<Item = Self> + use<L> {
        let base = self.clone();
        let mut top = self.top;
        let mut local = self.local;
        let mut end = if top == ROOT {
            1
        } else {
            local + self.data().nodes()
        };
        std::iter::from_fn(move || {
            if local == end {
                if base.top != ROOT {
                    return None;
                }
                let start = if top == ROOT { 0 } else { top as usize + 1 };
                let (index, child) = next_fragment(&base.root, start)?;
                top = index;
                local = 0;
                end = child.nodes();
            }
            let node = base.at(top, local);
            local += 1;
            Some(node)
        })
    }
}

fn next_fragment(root: &GreenNodeData, from: usize) -> Option<(u32, &GreenNodeData)> {
    let (index, child) = root
        .slots()
        .iter()
        .enumerate()
        .skip(from)
        .find_map(|(i, s)| s.element.as_node().map(|n| (i, n)))?;
    let top = u32::try_from(index).unwrap();
    assert_ne!(top, ROOT);
    Some((top, child))
}

impl GreenNodeData {
    #[inline]
    fn row(&self, id: u32) -> &Occurrence {
        let rows = self.descendants.get().unwrap_or_else(|| self.populate());
        &rows[id as usize - 1]
    }

    #[cold]
    fn populate(&self) -> &Vec<Occurrence> {
        self.descendants
            .get_or_init(|| Box::new(index_fragment(self)))
    }
}

// Store strong references strictly below the owner. Storing the owner in
// its own cache would create a cycle. The parent links double as a stack.
fn index_fragment(owner: &GreenNodeData) -> Vec<Occurrence> {
    #[cfg(feature = "index-counters")]
    crate::counters::build(owner.nodes() - 1);
    let mut rows = Vec::<Occurrence>::with_capacity(owner.nodes() as usize - 1);
    let (mut parent, mut from) = (0u32, 0usize);
    loop {
        let (green, start): (&GreenNodeData, TextSize) = if parent == 0 {
            (owner, 0.into())
        } else {
            let row = &rows[parent as usize - 1];
            (&row.green, row.start)
        };
        let next = green
            .slots()
            .iter()
            .enumerate()
            .skip(from)
            .find_map(|(i, s)| Some((i, s, s.element.as_node()?)));
        if let Some((i, slot, child)) = next {
            debug_assert_eq!(parent + slot.before, rows.len() as u32 + 1);
            rows.push(Occurrence {
                green: child.clone(),
                parent,
                index: u32::try_from(i).unwrap(),
                start: start + slot.at,
            });
            parent = rows.len() as u32;
            from = 0;
        } else if parent != 0 {
            let row = &rows[parent as usize - 1];
            from = row.index as usize + 1;
            parent = row.parent;
        } else {
            break;
        }
    }
    debug_assert_eq!(rows.len() + 1, owner.nodes() as usize);
    rows
}
