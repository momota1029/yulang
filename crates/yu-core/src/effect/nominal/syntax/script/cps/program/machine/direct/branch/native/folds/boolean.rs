//! The truth table of a Boolean tuple is small enough to check exactly.
//! Each word evaluates 64 assignments together, including short circuits.
use super::*;
use series::{Action, WIDTH};

const LIMIT: usize = 96;
const SLOTS: usize = 24;
const BLOCKS: usize = (1usize << WIDTH).div_ceil(64);
const ALL: u64 = u64::MAX;
const TRUE: u16 = 1 << WIDTH;

#[inline(never)]
pub(super) fn run(p: &Program, pc: usize, seeds: &[V], count: usize) -> Option<V> {
    let Instr::Unpack(3, src, n) = *p.code.get(pc)? else {
        return None;
    };
    let n = n as usize;
    if !(2..=WIDTH).contains(&n) || seeds.len() != n || slot(src)? != 1 {
        return None;
    }
    let mut state = TRUE;
    for (i, v) in seeds.iter().enumerate() {
        let V::Bit(b) = v else { return None };
        state |= u16::from(*b) << i;
    }
    let mut table = [[0u64; BLOCKS]; WIDTH];
    for block in 0..blocks(n) {
        evaluate(p, pc + 1, n, block, &mut table)?;
    }
    let mut graph = Graph {
        rows: [0; WIDTH],
        n,
    };
    for (row, output) in graph.rows[..n].iter_mut().zip(table) {
        *row = predecessors(&output, n)?;
    }
    graph.repeat(&mut state, count)?;
    Some(V::components(
        (0..n).map(|i| V::Bit(state & (1 << i) != 0)).collect(),
    ))
}

fn blocks(n: usize) -> usize {
    (1usize << n).div_ceil(64)
}

// Bit j is input i at assignment 64*block + j. For fewer than six
// inputs the same small table repeats inside the word.
fn input(i: usize, block: usize) -> u64 {
    const LOW: [u64; 6] = [
        0xaaaa_aaaa_aaaa_aaaa,
        0xcccc_cccc_cccc_cccc,
        0xf0f0_f0f0_f0f0_f0f0,
        0xff00_ff00_ff00_ff00,
        0xffff_0000_ffff_0000,
        0xffff_ffff_0000_0000,
    ];
    if i < 6 {
        LOW[i]
    } else if block & (1 << (i - 6)) != 0 {
        ALL
    } else {
        0
    }
}

fn predecessors(output: &[u64; BLOCKS], n: usize) -> Option<u16> {
    let table = &output[..blocks(n)];
    if output[0] & 1 != 0 {
        return table.iter().all(|&word| word == ALL).then_some(TRUE);
    }
    // Singletons determine the only possible row. Test the whole table
    // too: conjunction and exclusive-or would otherwise pass this test.
    let mut row = 0;
    let mut expected = [0; BLOCKS];
    for i in 0..n {
        let assignment = 1usize << i;
        if (output[assignment / 64] >> (assignment % 64)) & 1 != 0 {
            row |= 1 << i;
            for (block, word) in expected[..table.len()].iter_mut().enumerate() {
                *word |= input(i, block);
            }
        }
    }
    (table == &expected[..table.len()]).then_some(row)
}

#[derive(Clone, Copy, Default)]
struct Cell {
    bits: u64,
    live: u64,
}

fn evaluate(
    p: &Program,
    start: usize,
    n: usize,
    block: usize,
    table: &mut [[u64; BLOCKS]; WIDTH],
) -> Option<()> {
    let mut cells = [Cell::default(); SLOTS];
    let bottom = 3 + n;
    for i in 0..n {
        cells[3 + i] = Cell {
            bits: input(i, block),
            live: ALL,
        };
    }
    let mut pending = [0u64; LIMIT];
    let mut active = ALL;
    for (offset, &op) in p.code.get(start..)?.iter().take(LIMIT).enumerate() {
        active |= pending[offset];
        let read = |x| match x {
            Src::Bit(b) => Some(if b { ALL } else { 0 }),
            _ => {
                let cell = cells.get(slot(x)? as usize)?;
                (active & !cell.live == 0).then_some(cell.bits)
            }
        };
        match op {
            Instr::Copy(dst, src) | Instr::Not(dst, src) => {
                let dst = dst as usize;
                if !(bottom..SLOTS).contains(&dst) || active & !cells[dst - 1].live != 0 {
                    return None;
                }
                let value = read(src)?;
                let bits = if matches!(op, Instr::Not(..)) {
                    !value
                } else {
                    value
                };
                let cell = &mut cells[dst];
                cell.bits = (cell.bits & !active) | (bits & active);
                cell.live |= active;
                // Machine::write truncates the frame on this path only.
                for cell in &mut cells[dst + 1..] {
                    cell.live &= !active;
                }
            }
            Instr::Unless(_, to) | Instr::Jump(to) => {
                let target = to.checked_sub(start)?;
                if target <= offset {
                    return None;
                }
                let follow = if let Instr::Unless(test, _) = op {
                    read(test)?
                } else {
                    0
                };
                *pending.get_mut(target)? |= active & !follow;
                active &= follow;
            }
            Instr::Build(dst, j) if active == ALL => {
                let Instr::Return(ret) = *p.code.get(start + offset + 1)? else {
                    return None;
                };
                let Product::Tuple(xs) = p.products[j as usize] else {
                    return None;
                };
                let xs = xs.slice(p);
                if xs.len() != n || slot(ret)? != dst {
                    return None;
                }
                for (out, &src) in table.iter_mut().zip(xs) {
                    out[block] = read(src)?;
                }
                return Some(());
            }
            _ => return None,
        }
    }
    None
}

// One bit per predecessor. TRUE is a permanent source with a self-loop.
struct Graph {
    rows: [u16; WIDTH],
    n: usize,
}

impl Action for Graph {
    type State = u16;

    fn apply(&mut self, x: &mut u16) -> Option<()> {
        let old = *x;
        *x = TRUE;
        for (i, &row) in self.rows[..self.n].iter().enumerate() {
            *x |= u16::from(row & old != 0) << i;
        }
        Some(())
    }

    fn square(&mut self) -> Option<()> {
        let old = self.rows;
        for row in &mut self.rows[..self.n] {
            let mut paths = *row & !TRUE;
            *row &= TRUE;
            while paths != 0 {
                *row |= old[paths.trailing_zeros() as usize];
                paths &= paths - 1;
            }
        }
        Some(())
    }
}

#[cfg(test)]
mod tests;
