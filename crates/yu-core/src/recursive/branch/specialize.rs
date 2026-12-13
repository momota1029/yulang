//! Traverse each straight-line region in expression order. A conditional
//! leaves one mask for the pending join and restores its operand height.
//! The same traversal checks serialized code, without copying the stack.
use super::{
    Base, Entry, Executable, Image, Instruction as I, Signature, Union,
    image::{Body, KINDS, SWITCH},
    infer::Function,
};

pub(super) fn link(
    code: Vec<(Vec<I>, usize)>,
    rows: Vec<Function>,
    signatures: &[Signature],
) -> Executable {
    let mut check = Check::default();
    let mut cuts = super::compact::Cuts::default();
    let bodies = code
        .into_iter()
        .zip(rows)
        .enumerate()
        .map(|(i, ((code, invocations), row))| {
            check.has_stop = false;
            let entries = KINDS.map(|a| {
                let returns = signatures[i].apply(Union::atom(a))?;
                let mut calls = Vec::with_capacity(invocations);
                let ty = check
                    .scan::<false>(&code, a, |slot, arg| {
                        let target = row.calls[slot].target;
                        calls.push(4 * target + arg.unique().unwrap_or(SWITCH));
                        signatures[target].apply(arg)
                    })
                    .expect("resolved call and valid frame for each inferred input");
                debug_assert!(ty.subset(returns));
                Some(Entry { returns, calls })
            });
            let mut body = Body { code, entries };
            if check.has_stop {
                cuts.prune(&mut body);
            }
            body
        })
        .collect();
    Executable(Image { bodies })
}

#[derive(Default)]
pub(super) struct Check {
    has_stop: bool,
    stack: Vec<Union>,
    branches: Vec<Branch>,
}

struct Branch {
    base: usize,
    boundary: usize,
    yes: Option<Union>,
}

impl Check {
    fn pop(&mut self) -> Option<Union> {
        let base = self.branches.last().map_or(1, |b| b.base);
        if self.stack.len() <= base {
            return None;
        }
        self.stack.pop()
    }

    fn need(&mut self, ty: Base) -> Option<()> {
        self.pop()?.subset(Union::atom(ty)).then_some(())
    }

    fn merge(&mut self, pc: usize) -> Option<()> {
        while let Some(branch) = self.branches.last() {
            if branch.boundary > pc {
                break;
            }
            if branch.boundary != pc || self.stack.len() != branch.base + 1 {
                return None;
            }
            let top = self.stack.last_mut()?;
            *top = top.join(branch.yes?);
            self.branches.pop();
        }
        Some(())
    }

    pub(super) fn scan<const COMPACT: bool>(
        &mut self,
        code: &[I],
        input: Base,
        mut call: impl FnMut(usize, Union) -> Option<Union>,
    ) -> Option<Union> {
        self.stack.clear();
        self.branches.clear();
        self.stack.push(Union::atom(input));
        for (pc, op) in code.iter().enumerate() {
            self.merge(pc)?;
            let out = match *op {
                I::Push(ref v) => Union::atom(v.kind()),
                I::Action(ref action) => action.result,
                I::Load(i) => *self.stack.get(i)?,
                I::Invoke(slot) => call(slot, self.pop()?)?,
                I::Op(op) => {
                    let (arg, result) = op.types();
                    self.need(arg)?;
                    self.need(arg)?;
                    Union::atom(result)
                }
                I::Display => {
                    self.pop()?;
                    Union::atom(Base::Str)
                }
                I::Stop => {
                    self.need(Base::Str)?;
                    self.has_stop = true;
                    // The compact body no longer consumes pending operands
                    // of this arm. No normal control path reads them.
                    if COMPACT {
                        self.stack
                            .truncate(self.branches.last().map_or(1, |b| b.base));
                    }
                    Union::NEVER
                }
                I::JumpUnless(otherwise) => {
                    self.need(Base::Bool)?;
                    if otherwise <= pc + 1 || otherwise >= code.len() {
                        return None;
                    }
                    self.branches.push(Branch {
                        base: self.stack.len(),
                        boundary: otherwise,
                        yes: None,
                    });
                    continue;
                }
                I::Jump(end) => {
                    let branch = self.branches.last_mut()?;
                    if branch.yes.is_some()
                        || branch.boundary != pc + 1
                        || end <= pc + 1
                        || end >= code.len()
                        || self.stack.len() != branch.base + 1
                    {
                        return None;
                    }
                    branch.yes = self.stack.pop();
                    branch.boundary = end;
                    continue;
                }
                I::Return => {
                    if pc + 1 != code.len() || !self.branches.is_empty() {
                        return None;
                    }
                    return self.pop();
                }
            };
            self.stack.push(out);
        }
        None
    }
}
