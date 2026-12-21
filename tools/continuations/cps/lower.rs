//! Each source address has one entry. A potentially suspending operand
//! gets an explicit return label with the slots used after that operand.
use super::{Key, Op, Primitive, Term, route};
use std::collections::{BTreeMap, BTreeSet};
use yu_core::effect::nominal::syntax::script::cps::Input;

pub struct Code<'a> {
    pub source: &'a [Op],
    pub blocks: Vec<Block>,
    pub joins: Vec<Join>,
    pub keys: Vec<Key>,
    pub directory: route::Directory,
    pub small_ints: bool,
    pub known: super::elide::known::Plan,
}

pub(super) const DIRECT_LIMIT: u8 = 32;

#[derive(Clone, Copy, PartialEq)]
pub enum Analysis {
    Guarded,
    Boundaries,
    Calls,
    Packed,
    Known,
    Selected,
    Effectful,
    Multi,
}

pub struct Block {
    pub entry: Entry,
    pub free: Vec<usize>,
    pub wall_live: Vec<usize>,
    height: Option<u8>,
    pub binary: Option<Primitive>,
}

#[derive(Clone, Copy)]
pub enum Entry {
    Direct,
    Value,
    Force(usize),
    Then {
        input: usize,
        join: usize,
    },
    Install {
        slot: usize,
        body: usize,
        ret: usize,
        arm: usize,
    },
    Mask(usize),
}

pub struct Join {
    pub single_effect: bool,
    pub action: Action,
    pub live: Vec<usize>,
}

#[derive(Clone, Copy)]
pub enum Finish {
    Pair,
    Record(usize),
    Binary(Primitive),
    Call,
    Unprotected,
    Select { table: usize, unprotected: bool },
}

#[derive(Clone, Copy)]
pub enum Action {
    Apply(usize),
    Bind(usize),
    Choose(usize, usize),
    Left(Finish, usize),
    Project(bool),
    Field(usize),
    Tag(usize),
    Send { slot: usize, route: route::Route },
}

// Child, number of new bindings, mask of those that are already values.
// Only the source dialect guarantees evaluated lambda parameters.
fn children(op: &Op, strict: bool) -> Vec<(usize, u32, u64)> {
    use Op::*;
    match *op {
        Lit(_) | EmptyRecord | Var(_) => vec![],
        Lam(x) => vec![(x, 1, u64::from(strict))],
        App(x, y) | Pair(x, y) | Record(_, x, y) => vec![(x, 0, 0), (y, 0, 0)],
        LetE(x, y) => vec![(x, 0, 0), (y, 1, 1)],
        Branch(x, y, z) => vec![(x, 0, 0), (y, 0, 0), (z, 0, 0)],
        Handler(_, x, y, z) => vec![(x, 0, 0), (y, 1, 1), (z, 2, 3)],
        Fst(x) | Snd(x) | Field(_, x) | Variant(_, x) | Request(_, x) | Boundary(_, x) => {
            vec![(x, 0, 0)]
        }
    }
}

// A shared cell may have several parents. Only their intersection is safe.
// Older bindings beyond this mask conservatively use the CPS entry.
fn strictness(ops: &[Op], strict_calls: bool) -> Vec<u64> {
    let mut known = vec![u64::MAX; ops.len()];
    *known.last_mut().unwrap() = 0;
    for (pc, op) in ops.iter().enumerate().rev() {
        for (child, n, strict) in children(op, strict_calls) {
            known[child] &= (known[pc] << n) | strict;
        }
    }
    known
}

fn free(blocks: &[Block], edges: &[(usize, u32, u64)]) -> Vec<usize> {
    let mut slots = BTreeSet::new();
    for &(child, n, _) in edges {
        slots.extend(
            blocks[child]
                .free
                .iter()
                .filter_map(|d| d.checked_sub(n as usize)),
        );
    }
    slots.into_iter().collect()
}

impl<'a> Code<'a> {
    pub fn lower(term: &'a Term, selective: bool) -> Self {
        Self::build(term, selective, None, Analysis::Guarded)
    }

    pub fn from_input(input: &'a Input, selective: bool) -> Self {
        Self::with_analysis(input, selective, Analysis::Multi)
    }

    pub fn with_analysis(input: &'a Input, selective: bool, analysis: Analysis) -> Self {
        Self::build(&input.graph, selective, Some(&input.binaries), analysis)
    }

    fn build(
        term: &'a Term,
        selective: bool,
        annotations: Option<&[(usize, Primitive)]>,
        analysis: Analysis,
    ) -> Self {
        use Op::*;
        let strict = annotations.is_some();
        let mut binaries = annotations.unwrap_or_default().iter().copied().peekable();
        let source = term.cells();
        let known = strictness(source, strict);
        let mut blocks: Vec<Block> = Vec::with_capacity(source.len());
        let mut joins = Vec::new();
        let mut parents = vec![0u8; source.len()];
        let mut keys = Vec::new();
        let mut slots = BTreeMap::new();
        let mut intern = |key: Key| {
            *slots.entry(key).or_insert_with(|| {
                keys.push(key);
                keys.len() - 1
            })
        };
        for (pc, op) in source.iter().enumerate() {
            let edges = children(op, strict);
            let binary = binaries.next_if(|&(i, _)| i == pc).map(|(_, op)| op);
            debug_assert!(binary.is_none() || matches!(op, Pair(..)));
            for &(child, ..) in &edges {
                parents[child] = parents[child].saturating_add(1);
            }
            let vars = match *op {
                Var(i) => vec![i],
                _ => free(&blocks, &edges),
            };
            // Keep native recursion bounded. A large pure expression is
            // split into several direct regions joined by the trampoline.
            let height = if !selective {
                None
            } else {
                match *op {
                    Lit(_) | Lam(_) | EmptyRecord => Some(1),
                    Var(i) => (i < 64 && known[pc] & (1 << i) != 0).then_some(1),
                    App(..) | Handler(..) | Request(..) | Boundary(..) => None,
                    _ => edges
                        .iter()
                        .try_fold(0u8, |h, &(i, _, _)| Some(h.max(blocks[i].height? + 1)))
                        .filter(|&h| h <= DIRECT_LIMIT),
                }
            };
            let entry = if height.is_some() {
                Entry::Direct
            } else {
                match *op {
                    Var(i) => Entry::Force(i),
                    Lit(_) | Lam(_) | EmptyRecord => Entry::Value,
                    Boundary(_, x) => Entry::Mask(x),
                    Handler(k, body, ret, arm) => Entry::Install {
                        slot: intern(k),
                        body,
                        ret,
                        arm,
                    },
                    _ => {
                        let action = match *op {
                            App(_, y) if strict => Action::Left(Finish::Call, y),
                            App(_, y) => Action::Apply(y),
                            LetE(_, y) => Action::Bind(y),
                            Branch(_, y, z) => Action::Choose(y, z),
                            Pair(_, y) => {
                                Action::Left(binary.map_or(Finish::Pair, Finish::Binary), y)
                            }
                            Record(i, _, y) => Action::Left(Finish::Record(i), y),
                            Fst(_) => Action::Project(false),
                            Snd(_) => Action::Project(true),
                            Field(i, _) => Action::Field(i),
                            Variant(i, _) => Action::Tag(i),
                            Request(k, _) => Action::Send {
                                slot: intern(k),
                                route: route::Route::Outer(0),
                            },
                            _ => unreachable!(),
                        };
                        let join = joins.len();
                        joins.push(Join {
                            single_effect: false,
                            action,
                            live: free(&blocks, &edges[1..]),
                        });
                        Entry::Then {
                            input: edges[0].0,
                            join,
                        }
                    }
                }
            };
            let wall_live = if matches!(entry, Entry::Install { .. }) {
                free(&blocks, &edges[1..])
            } else {
                Vec::new()
            };
            blocks.push(Block {
                entry,
                free: vars,
                height,
                binary,
                wall_live,
            });
        }
        debug_assert!(binaries.next().is_none());
        let mut known = super::elide::plan(
            source,
            &mut blocks,
            &mut joins,
            &parents,
            analysis,
            selective,
        );
        let directory = route::plan(&blocks, &mut joins, keys.len(), &parents, &mut known);
        Self {
            directory,
            known,
            small_ints: selective
                && matches!(
                    analysis,
                    Analysis::Packed
                        | Analysis::Known
                        | Analysis::Selected
                        | Analysis::Effectful
                        | Analysis::Multi
                ),
            source,
            blocks,
            joins,
            keys,
        }
    }
}

// Reassemble enclosing regions after a call has become direct. Compact
// labels in source order before route inference assigns frame offsets.
pub(super) fn promote(
    pc: usize,
    blocks: &mut [Block],
    joins: &mut [Join],
    kept: &mut usize,
    call_height: Option<u8>,
) {
    let Entry::Then { input, join } = blocks[pc].entry else {
        return;
    };
    let height = || {
        let child = |i: usize| blocks[i].height;
        let h = match joins[join].action {
            Action::Left(Finish::Call | Finish::Unprotected | Finish::Select { .. }, _) => {
                return call_height;
            }
            Action::Bind(y) | Action::Left(_, y) => child(input)?.max(child(y)?),
            Action::Choose(y, n) => child(input)?.max(child(y)?).max(child(n)?),
            _ => return None,
        };
        Some(h + 1)
    };
    let block_entry = if let Some(h) = height().filter(|&h| h <= DIRECT_LIMIT) {
        blocks[pc].height = Some(h);
        Entry::Direct
    } else {
        let label = *kept;
        *kept += 1;
        if label != join {
            joins.swap(label, join);
        }
        Entry::Then { input, join: label }
    };
    blocks[pc].entry = block_entry;
}
