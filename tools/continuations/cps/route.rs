//! Infer the handler positions still known when each CPS label runs.
//! Heights count actual frames. A shallow capture can replace everything
//! up to and including the handler, leaving the frames above it intact.
use super::lower::{Action, Block, Entry, Finish, Join};

#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Route {
    Local(usize), // distance from the current top
    Outer(usize), // known prefix to skip before consulting the caller
}

pub struct Directory {
    pub column: Vec<Option<usize>>,
    pub width: usize,
}

impl Directory {
    fn register(&mut self, slot: usize) {
        if self.column[slot].is_none() {
            self.column[slot] = Some(self.width);
            self.width += 1;
        }
    }
}

pub fn plan(
    blocks: &[Block],
    joins: &mut [Join],
    keys: usize,
    parents: &[u8],
    known: &mut super::elide::known::Plan,
) -> Directory {
    let effects = summarize(blocks, joins);
    let mut head = vec![0; keys];
    let mut seen = vec![false; blocks.len()];
    let mut todo = Vec::new();
    let mut directory = Directory {
        column: vec![None; keys],
        width: 0,
    };

    // Deferred arguments, closures, arms and masked bodies each start a
    // fresh tree. Children precede their parents in the checked Term.
    for root in (0..blocks.len()).rev() {
        if seen[root] {
            continue;
        }
        todo.push(Task::Enter(root, Scope::default()));
        while let Some(task) = todo.pop() {
            let (pc, mut here) = match task {
                Task::Leave(slot, old) => {
                    head[slot] = old;
                    continue;
                }
                Task::Enter(pc, scope) => (pc, scope),
            };
            if std::mem::replace(&mut seen[pc], true) {
                continue;
            }
            if parents[pc] > 1 {
                // One label for all uses. Do not assume any one parent.
                here.floor = here.depth;
            }
            match blocks[pc].entry {
                Entry::Install { slot, body, .. } => {
                    let inner = here.push();
                    todo.push(Task::Leave(slot, head[slot]));
                    head[slot] = inner.depth;
                    todo.push(Task::Enter(body, inner));
                }
                Entry::Then { input, join } => {
                    if !matches!(blocks[input].entry, Entry::Direct) {
                        todo.push(Task::Enter(input, here.push()));
                    }
                    let next = here.after(effects[input], &head);
                    match &mut joins[join].action {
                        Action::Bind(body) => todo.push(Task::Enter(*body, next)),
                        Action::Choose(y, n) => {
                            todo.push(Task::Enter(*y, next));
                            todo.push(Task::Enter(*n, next));
                        }
                        Action::Left(tag, right) => {
                            if let Finish::Select { table, .. } = tag {
                                // Finish has been popped. Either operand may
                                // already have consumed a nearby handler.
                                let ready = next.after(effects[*right], &head);
                                known.link(*table, ready.depth - ready.floor, |slot| {
                                    // Even a local first send may be followed
                                    // by a dynamic send after shallow capture.
                                    directory.register(slot);
                                    ready.route(head[slot])
                                });
                            }
                            // A suspending right operand sees Finish.
                            if !matches!(blocks[*right].entry, Entry::Direct) {
                                todo.push(Task::Enter(*right, next.push()));
                            }
                        }
                        Action::Send { slot, route } => {
                            *route = next.route(head[*slot]);
                            if matches!(*route, Route::Outer(_)) {
                                directory.register(*slot);
                            }
                        }
                        Action::Apply(_)
                        | Action::Project(_)
                        | Action::Field(_)
                        | Action::Tag(_) => (),
                    }
                }
                Entry::Direct | Entry::Value | Entry::Force(_) | Entry::Mask(_) => (),
            }
        }
    }
    directory
}

enum Task {
    Enter(usize, Scope),
    Leave(usize, usize),
}

#[derive(Clone, Copy, Default)]
struct Scope {
    depth: usize,
    // Only the open interval above this height is still reliable.
    floor: usize,
}

impl Scope {
    fn route(self, height: usize) -> Route {
        if height > self.floor {
            Route::Local(self.depth - height)
        } else {
            Route::Outer(self.depth - self.floor)
        }
    }

    fn push(self) -> Self {
        Self {
            depth: self.depth + 1,
            ..self
        }
    }

    fn after(self, effect: Effect, head: &[usize]) -> Self {
        let floor = match effect {
            Effect::Pure => self.floor,
            Effect::One(key) => self.floor.max(head[key]),
            Effect::Unknown => self.depth,
        };
        Self { floor, ..self }
    }
}

#[derive(Clone, Copy)]
enum Effect {
    Pure,
    One(usize),
    Unknown,
}

impl Effect {
    fn union(self, other: Self) -> Self {
        match (self, other) {
            (Self::Pure, x) | (x, Self::Pure) => x,
            (Self::One(a), Self::One(b)) if a == b => self,
            _ => Self::Unknown,
        }
    }
}

// A conservative bound on requests before returning to the next label.
// Constructing a closure does not run its body. Forcing a thunk may send
// anything, even when the argument is syntactically under a handler.
fn summarize(blocks: &[Block], joins: &mut [Join]) -> Vec<Effect> {
    use Effect::*;
    let mut effects: Vec<Effect> = Vec::with_capacity(blocks.len());
    for block in blocks {
        effects.push(match block.entry {
            Entry::Direct | Entry::Value => Pure,
            Entry::Force(_) | Entry::Mask(_) | Entry::Install { .. } => Unknown,
            Entry::Then { input, join } => {
                let next = match joins[join].action {
                    Action::Apply(_) | Action::Left(Finish::Call | Finish::Unprotected | Finish::Select { .. }, _) => {
                        Unknown
                    }
                    Action::Bind(y) | Action::Left(_, y) => effects[y],
                    Action::Choose(y, n) => effects[y].union(effects[n]),
                    Action::Project(_) | Action::Field(_) | Action::Tag(_) => Pure,
                    Action::Send { slot, .. } => One(slot),
                };
                // At resumption the input has already returned. Only the
                // remaining action can cause another capture at this label.
                joins[join].single_effect = matches!(next, One(_));
                effects[input].union(next)
            }
        });
    }
    effects
}
