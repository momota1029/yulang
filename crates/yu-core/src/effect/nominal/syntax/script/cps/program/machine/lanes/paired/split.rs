//! A read-only input paired with a nonnegative countdown. A successful
//! plan only needs the order of the two projections in the result.
use super::*;

pub(super) struct Entry {
    id: u32,
    positions: [usize; 3],
    swap: Option<bool>,
}

impl Cache {
    pub(super) fn split(
        &mut self,
        p: &Program,
        id: u32,
        positions: [usize; 3],
        xs: &V,
        count: i64,
    ) -> Option<V> {
        let count = usize::try_from(count).ok()?;
        let entry = if let Some(e) = self
            .splits
            .iter()
            .find(|e| e.id == id && e.positions == positions)
        {
            e
        } else {
            if self.splits.len() == 8 {
                return None;
            }
            self.splits.push(Entry {
                id,
                positions,
                swap: lower::split(p, id, positions),
            });
            self.splits.last()?
        };
        let swap = entry.swap?;
        let n = xs.len().ok()?;
        if n > i64::MAX as usize {
            return None;
        }
        // Split.views and Split.orientation. Both views use the ordinary
        // sharing policy. An empty suffix releases all invisible cells.
        let k = n.min(count);
        let left = xs.project(&Projection::Rest(0, n - k)).ok()?;
        let right = xs.project(&Projection::Rest(k, 0)).ok()?;
        Some(V::components(if swap {
            smallvec::smallvec![right, left]
        } else {
            smallvec::smallvec![left, right]
        }))
    }
}

#[cfg(test)]
mod tests;
