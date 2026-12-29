//! Two read-only cursors and an initially empty output. A pure
//! function supplies its own decisions for empty inputs and comparisons.
//! No order of the inputs or convention for equal heads is assumed.
use super::*;
use std::cmp::Ordering;

mod builder;
mod divide;
mod lower;
mod split;
mod words;

#[derive(Default)]
pub(super) struct Cache {
    pairs: Vec<EntryPlan>,
    splits: Vec<split::Entry>,
    trees: Vec<divide::Entry>,
}

impl<const TRACE: bool> Machine<'_, TRACE> {
    pub(in super::super) fn direct_lists(&mut self) -> Run<()> {
        if let [V::Function(id), a, b] = &self.regs[self.base..]
            && let Some((first, n, xs)) = match (a, b) {
                (V::Small(n), v @ V::List(..)) => Some((true, *n, v)),
                (v @ V::List(..), V::Small(n)) => Some((false, *n, v)),
                _ => None,
            }
            && n >= 16
            && let Ok(n) = usize::try_from(n)
            && self
                .calls
                .last()
                .is_some_and(|r| r.root == *id && r.local.1 == 0)
            && self.p.functions[*id as usize].pc == self.pc
            && let Some(result) = self
                .lanes
                .get_or_insert_with(Default::default)
                .paired
                .divide(self.p, *id, first, xs, n, self.depth - self.used)
        {
            #[cfg(test)]
            {
                self.report.reduced += 1;
            }
            return self.returned(result);
        }
        if let [V::Function(id), args @ ..] = &self.regs[self.base..]
            && args.len() == 3
            && let Some(empty) = args.iter().position(|v| matches!(v, V::Empty))
            && args
                .iter()
                .enumerate()
                .all(|(i, v)| i == empty || matches!(v, V::Small(_) | V::List(..)) && !v.mobile())
            && self
                .calls
                .last()
                .is_some_and(|r| r.root == *id && r.local.1 == 0)
            && self.p.functions[*id as usize].pc == self.pc
            && let Some(result) = if args.iter().filter(|x| matches!(x, V::Small(_))).count() == 2 {
                builder::run(self.p, &self.constants, *id, empty, args)
            } else {
                self.lanes
                    .get_or_insert_with(Default::default)
                    .paired
                    .run(self.p, *id, empty, args)
            }
        {
            #[cfg(test)]
            {
                self.report.reduced += 1;
            }
            return self.returned(result);
        }
        #[cfg(all(feature = "jit", target_pointer_width = "64"))]
        return self.list_cycle(true);
        #[cfg(not(all(feature = "jit", target_pointer_width = "64")))]
        Ok(())
    }
}

struct EntryPlan {
    id: u32,
    output: usize,
    plan: Option<Plan>,
}

impl Cache {
    fn run(&mut self, p: &Program, id: u32, output: usize, args: &[V]) -> Option<V> {
        let (a, b) = inputs(output);
        match (&args[a], &args[b]) {
            (xs @ V::List(..), V::Small(n)) => return self.split(p, id, [a, b, output], xs, *n),
            (V::Small(n), xs @ V::List(..)) => return self.split(p, id, [b, a, output], xs, *n),
            (V::List(..), V::List(..)) => (),
            _ => return None,
        }
        let entry =
            if let Some(entry) = self.pairs.iter().find(|e| e.id == id && e.output == output) {
                entry
            } else {
                if self.pairs.len() == 8 {
                    return None;
                }
                self.pairs.push(EntryPlan {
                    id,
                    output,
                    plan: lower::plan(p, id, output),
                });
                self.pairs.last()?
            };
        let plan = entry.plan.as_ref()?;
        plan.run([Cursor::new(&args[a])?, Cursor::new(&args[b])?])
    }
}

fn inputs(out: usize) -> (usize, usize) {
    ((out + 1) % 3, (out + 2) % 3)
}

struct Plan {
    pair: [Action; 3],
    single: [Action; 2],
    done: Action,
}

#[derive(Clone, Copy)]
enum Action {
    Step {
        emit: Option<usize>,
        advance: [bool; 2],
    },
    Finish(Option<usize>),
}

impl Plan {
    fn run(&self, inputs: [Cursor; 2]) -> Option<V> {
        // Cursors.bounded. Every step consumes at least one item, so
        // the output including a final suffix fits in the initial sum.
        let size = inputs[0].remaining().checked_add(inputs[1].remaining())?;
        if size > MAX_CELLS {
            return None;
        }
        let mut out = Vec::with_capacity(size);
        if let (Source::Words(a), Source::Words(b)) = (&inputs[0].src, &inputs[1].src)
            && let Some(choice) = words::Choice::read(self)
        {
            let a = a.get(a.len().checked_sub(inputs[0].remaining())?..)?;
            let b = b.get(b.len().checked_sub(inputs[1].remaining())?..)?;
            choice.append(a, b, &mut out);
        } else {
            self.append(inputs, &mut out)?;
        }
        debug_assert!(out.len() <= size);
        Some(output(out))
    }

    fn append(&self, mut inputs: [Cursor; 2], out: &mut Vec<i64>) -> Option<()> {
        loop {
            let action = match (inputs[0].head, inputs[1].head) {
                (Some(a), Some(b)) => self.pair[(a.cmp(&b) as i8 + 1) as usize],
                (Some(_), None) => self.single[0],
                (None, Some(_)) => self.single[1],
                (None, None) => self.done,
            };
            match action {
                Action::Step { emit, advance } => {
                    if let Some(i) = emit {
                        out.push(inputs[i].head?);
                    }
                    if advance[0] {
                        inputs[0].advance()?;
                    }
                    if advance[1] {
                        inputs[1].advance()?;
                    }
                }
                Action::Finish(side) => {
                    if let Some(i) = side {
                        while let Some(x) = inputs[i].head {
                            out.push(x);
                            inputs[i].advance()?;
                        }
                    }
                    return Some(());
                }
            }
        }
    }
}

fn output(out: Vec<i64>) -> V {
    if out.is_empty() {
        V::Empty
    } else {
        V::packed(Base::Int, out, None)
    }
}

struct Cursor<'a> {
    src: Source<'a>,
    next: usize,
    end: usize,
    head: Option<i64>,
}

impl<'a> Cursor<'a> {
    fn words(data: &'a [i64]) -> Self {
        Self {
            src: Source::Words(data),
            next: usize::from(!data.is_empty()),
            end: data.len(),
            head: data.first().copied(),
        }
    }

    fn new(input: &'a V) -> Option<Self> {
        if let V::List(0, seq) = input
            && let value::Sequence::One(V::Small(n), _) = &**seq
        {
            return Some(Self::words(std::slice::from_ref(n)));
        }
        let (src, end) = Source::from(input)?;
        let mut cursor = Self {
            src,
            next: 0,
            end,
            head: None,
        };
        cursor.advance()?;
        Some(cursor)
    }

    fn remaining(&self) -> usize {
        self.end - self.next + usize::from(self.head.is_some())
    }

    #[inline]
    fn advance(&mut self) -> Option<()> {
        self.head = if self.next == self.end {
            None
        } else {
            let Word::Int(x) = self.src.word(self.next)? else {
                return None;
            };
            self.next += 1;
            Some(x)
        };
        Some(())
    }
}

#[cfg(test)]
mod tests;
