//! Rebind the first row when a persistent update keeps every child.
//! Checking only the tag or the number of children is insufficient.
use super::*;

pub(super) struct Branch {
    name: Arc<str>,
    children: SmallVec<[Option<std::rc::Weak<Root>>; 4]>,
}

impl Branch {
    pub(super) fn shared(root: &Root) -> Option<Self> {
        let Some(V::Tuple(fields, false)) = &root.1 else {
            return None;
        };
        if fields.len() > 16
            || !fields
                .iter()
                .any(|v| matches!(v, V::Variant(x, false) if Rc::strong_count(x) > 1))
        {
            return None;
        }
        let mut children = SmallVec::new();
        for v in fields.iter() {
            children.push(match v {
                V::Variant(x, false) => Some(Rc::downgrade(x)),
                _ if matches!(Cell::input(v), Some(Cell::Scalar(_))) => None,
                _ => return None,
            });
        }
        Some(Self {
            name: root.0.name.clone(),
            children,
        })
    }

    pub(super) fn covers(&self, row: &[Slot], payload: usize) -> bool {
        row.len() == self.children.len() + 2
            && row[0].tag > 0
            && row[1].tag == DATA
            && row[1].bits == payload as i64
    }

    pub(super) fn refresh(&self, root: &Root, rows: &mut [Slot]) -> bool {
        let Some(V::Tuple(fields, false)) = &root.1 else {
            return false;
        };
        if fields.len() != self.children.len() || root.0.name != self.name {
            return false;
        }
        let Some(first) = rows.get_mut(2..2 + fields.len()) else {
            return false;
        };
        // Validate before publishing even one scalar. A failed match
        // leaves this entry available for its original root.
        let mut fresh = SmallVec::<[Slot; 4]>::new();
        for ((child, v), &old) in self.children.iter().zip(fields.iter()).zip(first.iter()) {
            match (child, v) {
                (Some(w), V::Variant(x, false))
                    if w.as_ptr() == Rc::as_ptr(x) && old.tag == DATA =>
                {
                    fresh.push(old)
                }
                (None, v) => {
                    let Some(slot) = Cell::input(v)
                        .and_then(|x| x.number())
                        .and_then(Slot::scalar)
                    else {
                        return false;
                    };
                    fresh.push(slot);
                }
                _ => return false,
            }
        }
        first.copy_from_slice(&fresh);
        true
    }
}
