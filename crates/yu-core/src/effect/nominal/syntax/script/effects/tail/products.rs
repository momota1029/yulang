//! Flatten a product parameter once. The body sees the original layout,
//! with private cells at scalar leaves. At a back edge, pair the layouts
//! and add all leaf moves to the same parallel copy as ordinary arguments.
use super::*;

impl Driver<'_> {
    pub(super) fn prepare_product(
        &mut self,
        value: &mut Data,
        left: &mut usize,
        depth: usize,
        fixed: bool,
    ) -> bool {
        // As with public types, do not expand a shared value exponentially.
        if *left == 0 || depth > 128 {
            return false;
        }
        *left -= 1;
        match value {
            Data::Record(_, fields) => {
                let mut entries: Vec<_> = Rc::make_mut(fields).iter_mut().collect();
                entries.sort_unstable_by_key(|(key, _)| *key);
                entries
                    .into_iter()
                    .all(|(_, item)| self.prepare_product(item, left, depth + 1, fixed))
            }
            Data::Tuple(items) => Rc::make_mut(items)
                .iter_mut()
                .all(|item| self.prepare_product(item, left, depth + 1, fixed)),
            Data::Scalar(t, e) if fixed => {
                *value = self.store(*t, e.clone());
                true
            }
            Data::Sequence(i) => {
                *value = Data::Sequence(self.copy_list(*i));
                true
            }
            Data::Inferred(e, _) | Data::Scalar(_, e) => {
                *value = self.inferred(e.clone());
                true
            }
            Data::Callback(_) | Data::Function(_) | Data::Partial(_) => true,
            _ => false,
        }
    }
}

// Only reuse a static callback when this is the very same capture.
// Comparing just the source body would mix distinct environments.
fn same_capture(a: &Data, b: &Data) -> bool {
    match (a, b) {
        (Data::Function(a), Data::Function(b)) => Rc::ptr_eq(a, b),
        (Data::Partial(a), Data::Partial(b)) => Rc::ptr_eq(a, b),
        _ => false,
    }
}

pub(super) fn collect(
    initial: &Data,
    actual: &Data,
    local: &Env,
    effects: &Effects,
    moves: &mut Vec<(Data, usize)>,
) -> bool {
    match (initial, actual) {
        (Data::Tuple(a), Data::Tuple(b)) => {
            a.len() == b.len()
                && a.iter()
                    .zip(b.iter())
                    .all(|(x, y)| collect(x, y, local, effects, moves))
        }
        (Data::Record(owner, a), Data::Record(other, b)) if owner == other => {
            a.len() == b.len()
                && a.iter().all(|(key, x)| {
                    b.get(key)
                        .is_some_and(|y| collect(x, y, local, effects, moves))
                })
        }
        (Data::Scalar(a, Expr::Read(i)), Data::Scalar(b, _)) if a == b => {
            collect_scalar(*i, actual, moves)
        }
        (Data::Inferred(Expr::Read(i), _), Data::Inferred(..) | Data::Scalar(..)) => {
            collect_scalar(*i, actual, moves)
        }
        (Data::Sequence(to), Data::Sequence(_)) => {
            moves.push((actual.clone(), *to));
            true
        }
        (Data::Callback(a), Data::Callback(b)) => {
            same_capture(&a.callee, &b.callee) && a.interchangeable(b, local, effects)
        }
        _ => same_capture(initial, actual),
    }
}

fn collect_scalar(i: usize, actual: &Data, moves: &mut Vec<(Data, usize)>) -> bool {
    // Expr::Read includes the implicit argument at index zero.
    let Some(slot) = i.checked_sub(1) else {
        return false;
    };
    moves.push((actual.clone(), slot));
    true
}
