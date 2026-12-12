//! Ordered search for scalar entry signatures (Fresh.MonoSearch).
//! Callers own the SCC and client constraint solvers.

use super::Entry;

/// Find the first route accepted by both solvers, preserving its witness.
///
/// `calls` lists callee labels in occurrence order. `available` checks
/// whether a nonempty proper prefix has a common capture assignment.
/// It must hold on every prefix of a successful `attempt`. The prefix
/// is in source order since feasibility depends only on the demands.
/// No particular prefix witness is committed for later calls.
/// `attempt` must check **both** the client and all export demands.
///
/// The empty route is a full candidate when there are no calls. One
/// vector stores the current path, even if every candidate fails.
pub fn first<W>(
    calls: &[u64],
    mut available: impl FnMut(&[Entry]) -> bool,
    mut attempt: impl FnMut(&[Entry]) -> Option<W>,
) -> Option<(Vec<Entry>, W)> {
    use Entry::{BoolBool, BoolInt, IntBool, IntInt};

    let mut route = Vec::with_capacity(calls.len());
    loop {
        if let Some(&callee) = calls.get(route.len()) {
            if route.is_empty() || available(&route) {
                route.push(IntInt(callee));
                continue;
            }
        } else if let Some(witness) = attempt(&route) {
            return Some((route, witness));
        }

        // Carry into the previous occurrence only when the current
        // occurrence has exhausted the four signatures in Link.signatures.
        loop {
            let slot = route.last_mut()?;
            *slot = match *slot {
                IntInt(i) => IntBool(i),
                IntBool(i) => BoolInt(i),
                BoolInt(i) => BoolBool(i),
                BoolBool(_) => {
                    route.pop();
                    continue;
                }
            };
            break;
        }
    }
}
