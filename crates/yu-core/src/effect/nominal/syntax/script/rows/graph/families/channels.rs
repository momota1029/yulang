//! FamilyChannels.snapshot_exact. During shape preparation and callback
//! propagation the rows can change, but the value endpoints stay fixed.
use super::*;
use rustc_hash::FxHashMap;

fn channels(site: &Exchange<Id>) -> u8 {
    u8::from(site.payload.is_some()) | (u8::from(site.reply.is_some()) << 1)
}

impl Routes {
    pub(super) fn may_link_values(&self) -> bool {
        if self.arms.is_empty() {
            return false;
        }
        let mut live = self.requests.iter().filter_map(|(_, q)| {
            let bits = channels(q);
            (!q.consumed && bits != 0).then_some((q.key, bits))
        });
        // Avoid a table for one request, a small handler or an early hit.
        let Some(first) = live.next() else {
            return false;
        };
        let matches = |(key, bits): (Key, u8)| {
            self.arms
                .iter()
                .any(|arm| arm.key == key && channels(arm) & bits != 0)
        };
        if matches(first) {
            return true;
        }
        if self.arms.len() <= 2 || self.requests.len() <= 2 {
            return live.any(matches);
        }
        let mut index = FxHashMap::<Key, u8>::default();
        for arm in &self.arms {
            *index.entry(arm.key).or_default() |= channels(arm);
        }
        live.any(|(key, bits)| index.get(&key).is_some_and(|&found| found & bits != 0))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn site(key: Key, action: Option<Id>, bits: u8, port: Id) -> Exchange<Id> {
        Exchange {
            family: Arc::new(Family {
                name: "act".into(),
                arity: 2,
            }),
            key,
            action,
            consumed: false,
            payload: (bits & 1 != 0).then_some((0, port)),
            reply: (bits & 2 != 0).then_some((1, port)),
            callbacks: Box::default(),
        }
    }

    #[test]
    fn direct_and_indexed_channels_match_routing_at_a_common_row() {
        for padded in [false, true] {
            for key in [(1, 1), (1, 2), (2, 1)] {
                for request in 0..8 {
                    for arm in 0..4 {
                        let mut g = Graph::default();
                        let row = g.row();
                        let (x, y) = (g.port(), g.port());
                        if padded {
                            for i in 3..6 {
                                g.exchange(row, site((i, 0), None, 3, x));
                                g.exchange(row, site((i, 1), Some(row), 3, y));
                            }
                        }
                        let mut q = site((1, 1), None, request, x);
                        q.consumed = request & 4 != 0;
                        g.exchange(row, q);
                        // Two arms at the same key contribute independently.
                        g.exchange(row, site(key, Some(row), arm & 1, y));
                        g.exchange(row, site(key, Some(row), arm & 2, y));
                        assert!(!g.family_shapes());
                        g.product(x, Product::new(), true);
                        let save = g.family_shapes();
                        g.propagate();
                        let links = g.route_families();
                        assert_eq!(save, !links.is_empty());
                    }
                }
            }
        }
    }

    #[test]
    fn callback_rows_still_flow_and_can_expose_a_later_value_link() {
        for reply in [false, true] {
            let mut g = Graph::default();
            let (row, src, dst) = (g.row(), g.row(), g.row());
            let (x, y) = (g.port(), g.port());
            g.product(x, Product::new(), true);
            let mut q = site((1, 0), None, 0, x);
            q.callbacks = Box::new([(0, src)]);
            let mut h = site((1, 0), Some(row), 0, y);
            h.callbacks = Box::new([(0, dst)]);
            g.exchange(row, q);
            g.exchange(row, h);
            g.exchange(src, site((1, 1), None, 2, x));
            g.exchange(dst, site((1, 1), Some(dst), if reply { 2 } else { 1 }, y));
            assert_eq!(g.family_shapes(), reply);
            g.propagate();
            let links = g.route_families();
            assert_eq!(&g.rows[dst], &[src]);
            assert_eq!(links, if reply { vec![(y, x)] } else { vec![] });
        }
    }
}
