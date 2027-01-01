//! The truth table of a Boolean tuple is small enough to check exactly.
//! Each word evaluates 64 assignments together, including short circuits.
use super::*;
use series::{Action, WIDTH};

mod orbit;
use orbit::Table;

const _: () = assert!(WIDTH <= u8::BITS as usize);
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
    let mut seed = 0u8;
    for (i, v) in seeds.iter().enumerate() {
        let V::Bit(b) = v else { return None };
        seed |= u8::from(*b) << i;
    }
    let mut table = Table::default();
    for block in 0..blocks(n) {
        evaluate(p, pc + 1, n, block, &mut table)?;
    }
    let mut graph = Graph {
        rows: [0; WIDTH],
        n,
    };
    let mut state = TRUE | u16::from(seed);
    for (row, output) in graph.rows[..n].iter_mut().zip(&table) {
        let Some(edges) = predecessors(output, n) else {
            // One nonlinear output requires the joint table for *all*
            // coordinates. Never feed newly written bits into this step.
            return Some(tuple(u16::from(orbit::run(&table, n, seed, count)), n));
        };
        *row = edges;
    }
    graph.repeat(&mut state, count)?;
    Some(tuple(state, n))
}

fn tuple(state: u16, n: usize) -> V {
    V::components((0..n).map(|i| V::Bit(state & (1 << i) != 0)).collect())
}

pub(super) fn scalar(p: &Program, pc: usize, seed: bool, count: usize) -> Option<V> {
    let mut table = Table::default();
    evaluate(p, pc, 1, 0, &mut table)?;
    // The low bits are f(false) and f(true). Only negation has period two.
    let result = match table[0][0] & 3 {
        _ if count == 0 => seed,
        0 => false,
        1 => seed ^ (count & 1 != 0),
        2 => seed,
        _ => true,
    };
    Some(V::Bit(result))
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

fn evaluate(p: &Program, start: usize, n: usize, block: usize, table: &mut Table) -> Option<()> {
    let mut cells = [Cell::default(); SLOTS];
    // For a scalar the first parameter lives at 1. Slot 2 holds
    // the range index and is deliberately absent from every table.
    let scalar = n == 1;
    let bottom = if scalar { 3 } else { 3 + n };
    for i in 0..n {
        cells[if scalar { 1 } else { 3 + i }] = Cell {
            bits: input(i, block),
            live: ALL,
        };
    }
    let mut returned = 0;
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
            Instr::Copy(dst, src)
            | Instr::Not(dst, src)
            | Instr::Binary(dst, Arithmetic::Eq, src, _) => {
                let dst = dst as usize;
                if !(bottom..SLOTS).contains(&dst)
                    || (dst > bottom && active & !cells[dst - 1].live != 0)
                {
                    return None;
                }
                let value = read(src)?;
                let bits = match op {
                    Instr::Not(..) => !value,
                    Instr::Binary(_, Arithmetic::Eq, _, rhs) => !(value ^ read(rhs)?),
                    _ => value,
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
            // Different arms can return different tuples. Each input
            // contributes at exactly one exit, including tail returns.
            Instr::Build(dst, j) if !scalar => {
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
                    out[block] |= read(src)? & active;
                }
                returned |= active;
                active = 0;
            }
            Instr::Return(src) if scalar => {
                table[0][block] |= read(src)? & active;
                returned |= active;
                active = 0;
            }
            // The Return after a Build was checked as part of the pair.
            Instr::Return(_) if active == 0 => {}
            _ => return None,
        }
        if returned == ALL {
            return Some(());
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
