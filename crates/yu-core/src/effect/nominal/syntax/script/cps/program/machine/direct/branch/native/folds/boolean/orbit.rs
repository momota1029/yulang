//! A total function on at most eight bits. Keep the original state
//! at time zero. A repeated state may follow a nonperiodic prefix.
use super::{BLOCKS, WIDTH};

pub(super) type Table = [[u64; BLOCKS]; WIDTH];

#[inline]
fn next(table: &Table, width: usize, state: u8) -> u8 {
    let block = usize::from(state / 64);
    let bit = state % 64;
    let mut out = 0;
    for (i, row) in table[..width].iter().enumerate() {
        out |= (((row[block] >> bit) & 1) as u8) << i;
    }
    out
}

#[inline(never)]
pub(super) fn run(table: &Table, width: usize, mut state: u8, count: usize) -> u8 {
    const STATES: usize = 1 << WIDTH;
    let mut seen = [u16::MAX; STATES];
    let mut history = [0u8; STATES];
    for i in 0..count {
        let first = &mut seen[usize::from(state)];
        if *first != u16::MAX {
            let j = usize::from(*first);
            // Orbit.lookup: at i the suffix starting at j repeats.
            return history[j + (count - i) % (i - j)];
        }
        // Orbit.collision bounds the number of distinct states.
        *first = i as u16;
        history[i] = state;
        state = next(table, width, state);
    }
    state
}
