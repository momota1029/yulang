//! Reduce over complete file lines or a split string. Resolve the callback once per block,
//! borrow fields from the block and keep exact integer results in words.
//! The first uncommitted row and the remaining suffix still belong to Step.
use super::*;
use crate::recursive::branch::{lists::TextBlock, primitive};
use direct::Word;
use primitive::Op;

mod aggregate;
mod lower;
mod output;
use output::Piece;
#[cfg(test)]
mod tests;

impl<const TRACE: bool> Machine<'_, TRACE> {
    pub(super) fn fold_lines(
        &mut self,
        callee: &V,
        block: value::Block,
        dst: usize,
        position: u32,
        exit: usize,
    ) {
        let index = self.base + position as usize;
        if self.debugging || block.len() < 16 || !matches!(self.regs[index], V::Small(0)) {
            return;
        }
        // RegisterCalls.checks_crossing. Only inert inputs and outputs
        // cross the call boundary. An intermediate closure stays local,
        // and a send or suspension cannot be lowered. On a miss the
        // original protected callback is still in the caller's register.
        let (id, up) = match callee.numeric_view() {
            Some(V::Function(id)) => (*id, &[][..]),
            Some(V::Closure(id, c)) if c.captures.len() <= 16 => (*id, c.captures.as_slice()),
            _ => return,
        };
        let (initial, pair) = match &self.regs[dst] {
            V::Small(x) => ([*x, 0], false),
            v => match numbers(v) {
                Some(xs) => (xs, true),
                None => return,
            },
        };
        let Some(mut plan) = lower::compile(self, id, up, initial, pair) else {
            return;
        };
        let state = &mut self.regs[..self.base];
        let done = match &block {
            value::Block::Lines(file) => {
                let Some(rows) = file.rows() else { return };
                let scanned = plan.aggregate(file, state);
                #[cfg(test)]
                {
                    self.report.grouped_steps += scanned;
                }
                // A scan miss may still be a legal sign, long number or
                // Unicode boundary. Retry the same row with the general plan.
                if scanned == block.len() {
                    scanned
                } else {
                    scanned + plan.run(rows.skip(scanned), state)
                }
            }
            value::Block::Split(fields) => plan.run(fields.rows(), state),
        };
        if done == 0 {
            return;
        }
        #[cfg(test)]
        {
            self.report.reduced += done;
        }
        let a = V::Small(plan.words[0]);
        self.regs[dst] = if pair {
            V::components(smallvec::smallvec![a, V::Small(plan.words[1])])
        } else {
            a
        };
        if done == block.len() {
            self.pc = exit;
        } else {
            self.regs[index] = V::Small(done as i64);
        }
    }
}

fn numbers(v: &V) -> Option<[i64; 2]> {
    let V::Tuple(fields, false) = v else {
        return None;
    };
    let [V::Small(x), V::Small(y)] = fields.as_slice() else {
        return None;
    };
    Some([*x, *y])
}

struct Plan<'a> {
    code: Vec<Action>,
    words: Vec<i64>,
    texts: Vec<&'a str>,
    fields: Vec<Columns<'a>>,
    outputs: Vec<Vec<Piece>>,
}

// A row can branch on an early column and never read the rest.
// Keep each split independent. The scan advances only to the largest
// index requested so far and earlier columns remain addressable.
#[derive(Default)]
struct Columns<'a> {
    seen: Vec<&'a str>,
    rest: Option<&'a str>,
    byte: u8,
}

impl<'a> Columns<'a> {
    fn start(&mut self, text: &'a str, sep: &str) {
        self.seen.clear();
        // In ASCII only CR LF can straddle a byte boundary.
        if let [byte] = sep.as_bytes()
            && !matches!(*byte, b'\r' | b'\n')
            && text.len() <= 128
            && text.is_ascii()
        {
            self.byte = *byte;
            self.rest = Some(text);
        } else {
            self.rest = None;
            if !primitive::split_with(text, sep, |field| self.seen.push(field)) {
                self.seen.push(text);
            }
        }
    }

    fn get(&mut self, i: usize) -> Option<&'a str> {
        while i >= self.seen.len() {
            let rest = self.rest.take()?;
            // Like split_with, scan short ASCII fields directly.
            // Both sides of each non-CR/LF delimiter are boundaries.
            if let Some(at) = rest.as_bytes().iter().position(|&b| b == self.byte) {
                self.seen.push(&rest[..at]);
                self.rest = Some(&rest[at + 1..]);
            } else {
                self.seen.push(rest);
            }
        }
        self.seen.get(i).copied()
    }
}

#[derive(Clone, Copy)]
enum Action {
    Partition(usize, usize, usize),
    Split(usize, usize, usize),
    Field(usize, usize, usize),
    Trim(usize, Op, usize),
    Decimal(usize, usize),
    Same(usize, usize, usize),
    Binary(usize, Arithmetic, usize, usize),
    Divide(usize, real::IntegerDivision, usize, usize),
    Emit(usize),
    Unless(usize, usize),
    Lookup(usize, usize, usize),
    Finish([usize; 2], Option<Update>),
    Retry,
}

#[derive(Clone, Copy)]
struct Update {
    cell: usize,
    index: usize,
    fields: [usize; 2],
}

impl<'a> Plan<'a> {
    fn run(&mut self, rows: impl Iterator<Item = &'a str>, state: &mut [V]) -> usize {
        rows.take_while(|row| self.step(row, state).is_some())
            .count()
    }

    fn step(&mut self, row: &'a str, state: &mut [V]) -> Option<()> {
        self.evaluate(row, state).map(|_| ())
    }

    // A fold commits at Finish and a map selects a sequence of output
    // pieces at Emit. Both evaluate only the chosen branch.
    fn evaluate(&mut self, row: &'a str, state: &mut [V]) -> Option<usize> {
        let w = &mut self.words;
        let s = &mut self.texts;
        s[0] = row;
        let mut pc = 0;
        loop {
            let op = self.code[pc];
            pc += 1;
            match op {
                Action::Partition(x, sep, dst) => {
                    let (left, right) = primitive::partition(s[x], s[sep])?;
                    s[dst] = left;
                    s[dst + 1] = right;
                }
                Action::Split(x, sep, dst) => self.fields[dst].start(s[x], s[sep]),
                Action::Field(src, key, dst) => {
                    s[dst] = self.fields[src].get(usize::try_from(w[key]).ok()?)?;
                }
                Action::Trim(x, op, dst) => s[dst] = primitive::trim(s[x], op),
                Action::Decimal(x, dst) => {
                    let (true, n) = primitive::decimal_word(s[x])? else {
                        return None;
                    };
                    w[dst] = n;
                }
                Action::Same(x, y, dst) => w[dst] = i64::from(s[x] == s[y]),
                Action::Binary(x, op, y, dst) => {
                    w[dst] = match Word::Int(w[x]).binary(op, Word::Int(w[y]))? {
                        Word::Int(n) => n,
                        Word::Bit(b) => i64::from(b),
                        _ => return None,
                    };
                }
                Action::Divide(x, op, y, dst) => w[dst] = op.checked(w[x], w[y])?,
                Action::Emit(out) => return Some(out),
                Action::Unless(x, to) => {
                    if w[x] == 0 {
                        pc = to;
                    }
                }
                Action::Lookup(cell, i, dst) => {
                    let V::List(0, data) = state.get(cell)? else {
                        return None;
                    };
                    let value::Sequence::Flat(items, _) = &**data else {
                        return None;
                    };
                    let [a, b] = numbers(items.get(usize::try_from(w[i]).ok()?)?)?;
                    w[dst] = a;
                    w[dst + 1] = b;
                }
                Action::Finish([x, y], update) => {
                    // Commit only after the last checked operation, including
                    // arithmetic *after* the source-level store.
                    if let Some(write) = update {
                        write.commit(state, w)?;
                    }
                    let next = [w[x], w[y]];
                    w[..2].copy_from_slice(&next);
                    return Some(0);
                }
                Action::Retry => return None,
            }
        }
    }
}

impl Update {
    fn commit(self, state: &mut [V], w: &[i64]) -> Option<()> {
        let i = usize::try_from(w[self.index]).ok()?;
        let V::List(0, data) = state.get_mut(self.cell)? else {
            return None;
        };
        let value::Sequence::Flat(items, _) = &**data else {
            return None;
        };
        numbers(items.get(i)?)?;
        // A saved value may share either the outer list or just this pair.
        let value::Sequence::Flat(items, has) = Rc::make_mut(data) else {
            unreachable!()
        };
        let V::Tuple(fields, _) = &mut items[i] else {
            unreachable!()
        };
        let pair = Rc::make_mut(fields);
        pair[0] = V::Small(w[self.fields[0]]);
        pair[1] = V::Small(w[self.fields[1]]);
        has.invalidate(&items[i]);
        Some(())
    }
}
