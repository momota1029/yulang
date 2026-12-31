//! §6.5, SequenceCenters.connected. Reopening a local scheme can
//! attach one element port to several distinct list receivers. Follow
//! those exact ports across whole views. Equal shapes of the items
//! alone also arise when two indexed reads supply a fresh union.
use super::*;

#[cfg(test)]
mod report;

impl Graph {
    pub(super) fn shared_centers(
        &self,
        shapes: &shape::Classes,
        established: &impl Fn(Id) -> bool,
    ) -> Vec<Id> {
        let views = self.lists.iter().filter_map(|(&id, &item)| {
            (self.list_sites.contains_key(&id)
                && !self.ports[id].explicit_item_reads_only()
                && !self.sequence_consumers.contains(&id))
            .then(|| (shapes.representative(id), item))
        });
        let origin = |i: Id| self.ports[i].item_origin != ItemOrigin::Unknown || established(i);
        #[cfg(test)]
        let evidence = report::begin(views.clone(), origin);
        // A star per receiver has the connectivity of all pairs without
        // allocating a quadratic table for frequently used captures.
        let mut first = PortMap::default();
        let mut links = PortMap::<ProductLinks>::default();
        for (receiver, item) in views {
            let from = *first.entry(receiver).or_insert(item);
            if from != item {
                links.entry(item).or_default().push(from);
                links.entry(from).or_default().push(item);
            }
        }
        let mut selected = Vec::new();
        let mut work = Vec::new();
        for &start in first.values() {
            let before = selected.len();
            work.push(start);
            while let Some(item) = work.pop() {
                if let Some(next) = links.remove(&item) {
                    work.extend(next);
                    if origin(item) {
                        selected.push(item);
                    }
                }
            }
            if selected.len() == before + 1 {
                selected.pop();
            }
        }
        #[cfg(test)]
        if let Some(evidence) = evidence {
            evidence.finish(&selected);
        }
        selected
    }
}
