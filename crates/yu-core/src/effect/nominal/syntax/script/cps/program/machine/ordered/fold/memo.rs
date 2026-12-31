//! Reuse only completed walks under the same immutable root, comparator
//! and depth budget. Direct mapping bounds both work and storage even
//! when every key collides. An empty slot and a cached miss are distinct.
use super::*;
use arrayvec::ArrayString;
use std::hash::Hasher;

type Slot<'a> = Option<(Key, Option<&'a V>)>;

pub(super) struct Memo<'a> {
    entries: Vec<Slot<'a>>,
    size: usize,
}

impl<'a> Memo<'a> {
    pub(super) fn new(len: usize, keys: i64) -> Self {
        // At most one slot per eight inputs, capped at 48 KiB on x86-64.
        let size = if len < 1024 || keys < 8 {
            0
        } else {
            1usize << (len / 8).ilog2().min(11)
        };
        Self {
            entries: Vec::new(),
            size,
        }
    }

    #[inline]
    pub(super) fn get(
        &mut self,
        query: Query<'_>,
        walk: impl FnOnce(Query<'_>) -> Option<Option<&'a V>>,
    ) -> Option<Option<&'a V>> {
        if self.size == 0 {
            return walk(query);
        }
        let (key, hash) = match &query {
            Query::Integer(n) => (Key::Integer(*n), *n as usize),
            Query::Text(s) => {
                // Never retain the input string or hash an unbounded prefix.
                let Ok(short) = ArrayString::from(*s) else {
                    return walk(query);
                };
                let mut h = rustc_hash::FxHasher::default();
                h.write(s.as_bytes());
                (Key::Text(short), h.finish() as usize)
            }
        };
        if self.entries.is_empty() {
            self.entries.resize(self.size, None);
        }
        let mask = self.size - 1;
        let slot = &mut self.entries[hash & mask];
        if let Some((stored, value)) = slot
            && *stored == key
        {
            return Some(*value);
        }
        let value = walk(query)?;
        *slot = Some((key, value));
        Some(value)
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Key {
    Integer(i64),
    Text(ArrayString<8>),
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn collisions_and_failed_walks_never_count_as_cached_absence() {
        let value = V::Small(37);
        let mut m = Memo::new(16384, 1000);
        assert!(m.get(Query::Integer(7), |_| None).is_none());
        assert!(matches!(
            m.get(Query::Integer(7), |_| Some(Some(&value))),
            Some(Some(_))
        ));
        assert!(matches!(
            m.get(Query::Integer(7), |_| panic!()),
            Some(Some(_))
        ));
        assert!(matches!(
            m.get(Query::Integer(7 - 2048), |_| Some(None)),
            Some(None)
        ));
        assert!(matches!(
            m.get(Query::Integer(7 - 2048), |_| panic!()),
            Some(None)
        ));
        assert!(m.get(Query::Integer(7), |_| None).is_none());
        assert!(matches!(
            m.get(Query::Text("青"), |_| Some(None)),
            Some(None)
        ));
        assert!(matches!(m.get(Query::Text("青"), |_| panic!()), Some(None)));
        let long = "青い水の中";
        assert!(matches!(
            m.get(Query::Text(long), |_| Some(None)),
            Some(None)
        ));
        assert!(m.get(Query::Text(long), |_| None).is_none());
    }
}
