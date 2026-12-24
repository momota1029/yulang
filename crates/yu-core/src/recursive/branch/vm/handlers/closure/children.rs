//! Persistent concatenation of slices of constructor handles. A saved
//! continuation may retain either input at any prefix of a fold.
use super::*;

#[cfg(test)]
mod tests;
use crate::recursive::branch::Value;

pub(super) struct Join {
    pub(super) children: [Slot; 2],
    start: [usize; 2],
    middle: usize,
    len: usize,
    height: u32,
    skip: Option<(usize, Rc<Closure>)>,
}

fn array(slot: &Slot) -> Option<&Rc<Closure>> {
    match slot {
        Slot::Closure(xs) => Some(xs),
        _ => None,
    }
}

impl Join {
    pub(super) fn take(self: Box<Self>) -> Vec<Slot> {
        let mut work = Vec::from(self.children);
        if let Some((_, root)) = self.skip {
            work.push(Slot::Closure(root));
        }
        work
    }

    // As for ordinary lists, store a shortcut into a chain of appends
    // at multiples of powers of two. Skip only whole children; a slice
    // always checks its own endpoints before entering the backing store.
    fn shortcut(&self) -> Option<(usize, Rc<Closure>)> {
        if self.height < 64 || self.height % 8 != 0 {
            return None;
        }
        let goal = self.height - (1 << self.height.trailing_zeros().min(16));
        let (mut node, mut base) = (self, 0usize);
        loop {
            let (offset, child) = if let Some((offset, child)) = &node.skip
                && child.height() >= goal
            {
                (*offset, child)
            } else {
                let i = usize::from(
                    array(&node.children[0])?.height() < array(&node.children[1])?.height(),
                );
                let child = array(&node.children[i])?;
                let (offset, width) = if i == 0 {
                    (0, node.middle)
                } else {
                    (node.middle, node.len - node.middle)
                };
                if width != child.array_len() {
                    return None;
                }
                (offset, child)
            };
            base = base.checked_add(offset)?;
            if child.height() <= goal {
                return Some((base, child.clone()));
            }
            let Fields::Joined(next) = &child.fields else {
                return None;
            };
            node = next;
        }
    }
}

impl Closure {
    fn height(&self) -> u32 {
        match &self.fields {
            Fields::Joined(link) => link.height,
            _ => 0,
        }
    }

    pub(super) fn array_len(&self) -> usize {
        match &self.fields {
            Fields::Joined(link) => link.len,
            xs => xs.len(),
        }
    }

    // RecursiveProducts.leftPart / rightPart after selecting the two
    // windows. No flattening, including on a shared, exponentially large DAG.
    pub(super) fn array_item(&self, mut i: usize) -> Option<&Slot> {
        let mut at = self;
        while let Fields::Joined(node) = &at.fields {
            if i >= node.len {
                return None;
            }
            if let Some((base, child)) = &node.skip
                && let Some(local) = i.checked_sub(*base)
                && local < child.array_len()
            {
                at = child;
                i = local;
                continue;
            }
            let side = usize::from(i >= node.middle);
            if side == 1 {
                i -= node.middle;
            }
            i = i.checked_add(node.start[side])?;
            at = array(&node.children[side])?;
        }
        at.fields.get(i)
    }
}

pub(super) fn append(cells: &[Slot], tag: usize, parts: [[usize; 3]; 2]) -> Option<Rc<Closure>> {
    let offset = |i: usize| {
        let Value::Num(n) = &cells.get(i)?.atom()?.value else {
            return None;
        };
        usize::try_from(n).ok()
    };
    let slice = |[xs, lo, hi]: [usize; 3]| {
        let xs = array(cells.get(xs)?)?;
        let (lo, hi) = (offset(lo)?, offset(hi)?);
        (lo <= hi && hi <= xs.array_len()).then(|| (xs, lo, hi - lo))
    };
    let (a, first, middle) = slice(parts[0])?;
    let (b, second, last) = slice(parts[1])?;
    if middle == 0 && last == b.array_len() {
        return Some(b.clone());
    }
    if last == 0 && middle == a.array_len() {
        return Some(a.clone());
    }
    let mut link = Box::new(Join {
        children: [Slot::Closure(a.clone()), Slot::Closure(b.clone())],
        start: [first, second],
        middle,
        len: middle.checked_add(last)?,
        height: a.height().max(b.height()).saturating_add(1),
        skip: None,
    });
    link.skip = link.shortcut();
    Some(Rc::new(Closure {
        tag,
        fields: Fields::Joined(link),
    }))
}
