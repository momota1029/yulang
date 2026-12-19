use super::{Flex, Reverse};

#[derive(Clone, Copy)]
pub(super) struct Claim {
    pub(super) at: usize,
    pub(super) flex: Flex,
}

// Within one priority, increasing cap/weight is the order in which
// shares saturate. Compare exact ratios and round only once, distributing
// the remaining units by largest fractional part, then by position.
pub(super) fn distribute(
    claims: &mut [Claim],
    mut room: u64,
    widths: &mut [u64],
    shrink: bool,
) -> u64 {
    if room == 0 || claims.is_empty() {
        return room;
    }
    let budget = room;
    let cap = |c: &Claim| c.flex.limit.map_or(budget, u64::from);
    let apply = |width: &mut u64, n| if shrink { *width -= n } else { *width += n };
    let ratio = |c: &Claim, d: &Claim| u128::from(cap(c)) * u128::from(d.flex.weight);
    claims.sort_unstable_by(|a, b| {
        b.flex
            .order
            .cmp(&a.flex.order)
            .then_with(|| ratio(a, b).cmp(&ratio(b, a)))
    });
    let mut rest = claims;
    while room != 0 && !rest.is_empty() {
        let n = rest.partition_point(|c| c.flex.order == rest[0].flex.order);
        let (group, next) = rest.split_at_mut(n);
        rest = next;
        let mut weights: u128 = group.iter().map(|c| u128::from(c.flex.weight)).sum();
        for i in 0..group.len() {
            let c = group[i];
            let limit = cap(&c);
            if u128::from(limit) * weights <= u128::from(room) * u128::from(c.flex.weight) {
                apply(&mut widths[c.at], limit);
                weights -= u128::from(c.flex.weight);
                room -= limit;
                continue;
            }
            let demand = room;
            let share = |c: &Claim| u128::from(demand) * u128::from(c.flex.weight);
            let active = &mut group[i..];
            for c in active.iter() {
                let n = (share(c) / weights) as u64;
                apply(&mut widths[c.at], n);
                room -= n;
            }
            if room != 0 {
                active.sort_unstable_by_key(|c| (Reverse(share(c) % weights), c.at));
                for c in &active[..room as usize] {
                    apply(&mut widths[c.at], 1);
                }
            }
            return 0;
        }
    }
    room
}
