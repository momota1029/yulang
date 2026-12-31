//! Scope-local value numbering. A bucket links only live definitions.
//! The lookup window and equality test are the same as a reverse scan.
use super::*;

const BUCKETS: usize = 32;
const WINDOW: usize = 24;
// A scoped write is never a bucket head. Its second field records the
// post-store version instead of a link. Both are bounded by the node cap.
const WRITE: u8 = BUCKETS as u8;

#[derive(Default)]
pub(super) struct Available {
    // Zero is empty. Other entries are one-based positions in the trail.
    heads: [u16; BUCKETS],
    trail: SmallVec<[(u16, u16, u8); 32]>,
}

impl Available {
    pub(super) fn len(&self) -> usize {
        self.trail.len()
    }

    pub(super) fn truncate(&mut self, scope: usize) {
        while self.len() > scope {
            let (_, old, key) = self.trail.pop().unwrap();
            if key != WRITE {
                self.heads[key as usize] = old;
            }
        }
    }

    pub(super) fn written(&mut self, id: Id, version: usize) {
        self.trail.push((id as u16, version as u16, WRITE));
    }

    // The same version number alone is insufficient: a branch may have
    // written the array on only one edge. Only dominating writes remain
    // on this trail after otherwise(), join() or an inner back edge.
    pub(super) fn forwarded(
        &self,
        nodes: &[Node],
        array: usize,
        version: usize,
        index: Id,
    ) -> Option<Id> {
        if version == 0 {
            return None;
        }
        for &(id, v, tag) in self.trail.iter().rev().take(WINDOW) {
            if tag == WRITE
                && v as usize == version
                && let Op::Write(c, at, value) = nodes[id as usize].op
                && c == array
                && (at == index
                    || matches!((nodes[at].op, nodes[index].op),
                    (Op::Constant(x), Op::Constant(y)) if x == y))
            {
                return Some(value);
            }
        }
        None
    }

    fn find(&self, key: usize, nodes: &[Node], kind: Kind, op: Op) -> Option<Id> {
        let mut pos = self.heads[key] as usize;
        let floor = self.len().saturating_sub(WINDOW);
        while pos > floor {
            let (id, prev, _) = self.trail[pos - 1];
            let node = nodes[id as usize];
            if node.kind == kind && node.op == op {
                return Some(id as usize);
            }
            pos = prev as usize;
        }
        None
    }

    fn insert(&mut self, key: usize, id: Id) {
        // One link per definition, up to the builder's limit of 384.
        self.trail.push((id as u16, self.heads[key], key as u8));
        self.heads[key] = self.len() as u16;
    }
}

impl<const T: bool> Builder<'_, '_, T> {
    pub(super) fn value(&mut self, kind: Kind, op: Op) -> Option<Id> {
        // This is only a filter. Even a collision on every operation
        // checks at most WINDOW definitions. Ordered operations bypass it.
        let key = match op {
            Op::Constant(x) => x as usize,
            Op::Binary(a, x, y) => x ^ (y << 2) ^ ((a as usize) * 7),
            Op::Divide(a, x, y) => x ^ (y << 2) ^ (a as usize),
            Op::Read(c, x) => c ^ x,
            Op::Not(x) | Op::ToFloat(x) => x,
            _ => return self.emit(kind, op),
        } & (BUCKETS - 1);
        if let Some(id) = self.available.find(key, &self.body.plan.nodes, kind, op) {
            return Some(id);
        }
        let id = self.emit(kind, op)?;
        self.available.insert(key, id);
        Some(id)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn collisions_and_scope_reuse_match_the_bounded_scan() {
        let mut table = Available::default();
        let mut nodes = Vec::new();
        let mut active = Vec::new();
        for i in 0..350 {
            if i % 11 == 10 {
                let scope = table.len().saturating_sub(7);
                table.truncate(scope);
                active.truncate(scope);
            }
            let kind = if i % 3 == 0 { Kind::Bit } else { Kind::Int };
            nodes.push(Node {
                kind,
                op: Op::Constant(i as i64 % 37),
            });
            active.push(i);
            table.insert(i % 37 % 2, i);
            for x in 0..37 {
                let op = Op::Constant(x as i64);
                let expected = active
                    .iter()
                    .rev()
                    .take(WINDOW)
                    .copied()
                    .find(|&id| nodes[id].kind == kind && nodes[id].op == op);
                assert_eq!(table.find(x % 2, &nodes, kind, op), expected);
            }
        }
    }
}
