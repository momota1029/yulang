//! Traverse each straight-line region in expression order. A conditional
//! leaves one mask for the pending join and restores its operand height.
//! The same traversal checks serialized code, without copying the stack.
use super::{
    Base, Executable, Image, Instruction as I, Union,
    image::{Body, BodyTable, Entries, KINDS, Layouts, SWITCH},
    infer::{Function, Profile},
    mask::Mask,
    short::Short,
};

mod reuse;
#[cfg(feature = "syntax")]
pub(super) mod straight;
pub(crate) use reuse::Cache;

pub(super) fn link(
    code: Vec<(Vec<I>, usize)>,
    rows: Vec<Function>,
    signatures: &[Profile],
    layouts: Layouts,
    public: usize,
    cache: Option<(&Cache, &mut Cache)>,
) -> Result<Executable, super::Diagnostic> {
    let mut check: Check = Check::default();
    check.globals.reserve(signatures.len() - public);
    for (i, sig) in signatures.iter().enumerate().skip(public) {
        check.globals.push(
            sig.apply(Union::atom(Base::Bool))
                .ok_or(super::Diagnostic {
                    function: i,
                    error: super::Error::Inconsistent,
                })?,
        );
    }
    let mut cuts = super::compact::Cuts::default();
    let mut recent = super::image::RecentCalls::default();
    let mut build = |i: usize, code: Vec<I>, invocations: usize, row: Function| {
        check.has_stop = false;
        let mut specialize = |a| {
            let returns = signatures[i].apply(Union::atom(a))?;
            let mut calls = recent.operands(invocations);
            let ty = check
                .scan::<false>(&layouts, &code, a, |slot, arg| {
                    let target = row.calls[slot].target;
                    calls.push(super::STRIDE * target + arg.unique().unwrap_or(SWITCH));
                    signatures[target].apply(arg)
                })
                .expect("resolved call and valid frame for each inferred input");
            debug_assert!(ty.subset(&returns));
            Some(returns.entry(calls))
        };
        let entries = if i < public {
            KINDS.map(specialize).into()
        } else if let Some(lower) = row.fixed {
            // Fixed::lower has already checked the operand domains
            // and selected every opcode. There are no calls or stops.
            // Loading an external image still verifies every body.
            debug_assert!(row.calls.is_empty() && invocations == 0);
            debug_assert!(
                specialize(Base::Bool).is_some_and(|entry| entry.returns == lower
                    && entry.nominal.is_none()
                    && entry.calls.is_empty())
            );
            Entries::scalar(lower)
        } else {
            // Private initializers have exactly one input kind.
            let entry = specialize(Base::Bool);
            if check.has_stop {
                Entries::boolean(entry)
            } else {
                recent.intern(entry)
            }
        };
        let mut body = Body { code, entries };
        if check.has_stop {
            cuts.prune(&mut body);
        }
        body
    };
    let inputs = code.into_iter().zip(rows).enumerate();
    // Only a cache can retain a body beyond the lifetime of its image.
    let bodies = match cache {
        None => BodyTable::from(
            inputs
                .map(|(i, ((code, n), row))| build(i, code, n, row))
                .collect::<Vec<_>>(),
        ),
        Some((old, next)) => BodyTable::from(
            inputs
                .map(|(i, ((code, n), row))| {
                    let key = reuse::Key::read(i, public, signatures, &row, n, &code);
                    let body = if let Some(body) = key.as_ref().and_then(|k| old.get(i, k, &code)) {
                        next.reused += 1;
                        body.clone()
                    } else {
                        next.generated += 1;
                        std::sync::Arc::new(build(i, code, n, row))
                    };
                    next.entries.push(key.map(|key| reuse::Saved {
                        key,
                        body: body.clone(),
                    }));
                    body
                })
                .collect::<Vec<_>>(),
        ),
    };
    let image = Image {
        bodies,
        layouts,
        initializers: signatures.len() - public,
    };
    publish(image)
}

// Independent initializers have no call operands to specialize. The
// inferred raw masks already give the complete Boolean entries. Retain
// the usual stop pruning and check each final body before publication.
pub(super) fn scalars(
    code: Vec<Vec<I>>,
    returns: &[Union],
    stops: Vec<usize>,
) -> Result<Executable, super::Diagnostic> {
    let mut cuts = super::compact::Cuts::default();
    let mut stops = stops.into_iter().peekable();
    debug_assert_eq!(code.len(), returns.len());
    let mut bodies = Vec::with_capacity(code.len());
    for (i, code) in code.into_iter().enumerate() {
        let lower = returns[i];
        let entries = if i == 0 {
            KINDS
                .map(|_| Some(Mask::Scalar(lower).entry(Vec::new())))
                .into()
        } else {
            Entries::scalar(lower)
        };
        let mut body = Body { code, entries };
        if stops.next_if_eq(&i).is_some() {
            cuts.prune(&mut body);
        }
        // RegisterCalls.ordered_leaf. Every private body has one Bool
        // entry and no calls by construction. Its whole reachable graph
        // is this body, with i - 1 earlier initializers available.
        if i > 0 && !super::image::available(&body.code, i - 1) {
            return Err(super::Diagnostic {
                function: i,
                error: super::Error::Inconsistent,
            });
        }
        bodies.push(body);
    }
    let image = Image {
        bodies: BodyTable::from(bodies),
        layouts: Layouts::new(),
        initializers: returns.len() - 1,
    };
    debug_assert!(image.ordered().is_ok());
    Ok(Executable(image))
}

fn publish(image: Image) -> Result<Executable, super::Diagnostic> {
    image.ordered().map_err(|e| super::Diagnostic {
        function: e.function,
        error: super::Error::Inconsistent,
    })?;
    Ok(Executable(image))
}

#[derive(Default)]
pub(super) struct Check<G = Vec<Mask>> {
    pub(super) globals: G,
    shared: std::collections::HashMap<super::ListSpan, Union>,
    has_stop: bool,
    stack: Vec<Mask>,
    // Cache by the last slot, truncating whenever that slot can change.
    // No storage is allocated for bodies without list reads.
    lists: Vec<Option<(usize, Union)>>,
    branches: Vec<Branch>,
}

struct Branch {
    base: usize,
    boundary: usize,
    yes: Option<Mask>,
}

// The scalar prefix needs only one byte per operand. Use the same
// instruction shapes and domains for that prefix and for nominal values.
// Only the representation of the branch join differs.
impl<T: From<Union> + Into<Mask>> Short<T> {
    #[inline]
    fn operands(code: &[I], input: Base, capture: impl Fn(usize) -> Option<T>) -> Option<Self> {
        Self::read(code, |op, _| match op {
            I::Push(v) => Some(T::from(Union::atom(v.kind()))),
            I::Capture(i) => capture(*i),
            I::Load(0) => Some(T::from(Union::atom(input))),
            _ => None,
        })
    }

    #[inline]
    fn checked(self, join: impl FnOnce(T, T) -> Option<T>) -> Option<T> {
        let require = |x: T, ty| {
            x.into()
                .scalar()?
                .is_subtype_of(Union::atom(ty))
                .then_some(())
        };
        match self {
            Self::Atom(x) => Some(x),
            Self::Binary(a, op, b) => {
                let (arg, result) = op.types();
                require(b, arg)?;
                require(a, arg)?;
                Some(T::from(Union::atom(result)))
            }
            Self::Select(test, yes, no) => {
                require(test, Base::Bool)?;
                join(no, yes)
            }
        }
    }
}

impl Check<Vec<Union>> {
    #[inline]
    pub(super) fn scalar_result(&mut self, layouts: &Layouts, code: &[I]) -> Option<Union> {
        if let Some(short) = Short::operands(code, Base::Bool, |i| self.globals.get(i).copied()) {
            return short.checked(|no, yes| Some(no.join(yes)));
        }
        self.scalar_stack(layouts, code)
    }

    #[inline(never)]
    fn scalar_stack(&mut self, layouts: &Layouts, code: &[I]) -> Option<Union> {
        self.scan_with::<true>(layouts, code, Base::Bool, |_, _| None, Self::capture)?
            .scalar()
    }
}

impl<T: Clone + Into<Mask>> Check<Vec<T>> {
    fn capture(&self, i: usize) -> Option<Mask> {
        self.globals.get(i).cloned().map(Into::into)
    }

    fn pop(&mut self) -> Option<Mask> {
        let base = self.branches.last().map_or(1, |b| b.base);
        if self.stack.len() <= base {
            return None;
        }
        self.drop_top()
    }

    fn drop_top(&mut self) -> Option<Mask> {
        let v = self.stack.pop()?;
        self.lists.truncate(self.stack.len());
        Some(v)
    }

    fn elements(&mut self, span: super::ListSpan) -> Option<Union> {
        if span.count == 0 {
            return Some(Union::NEVER);
        }
        let cells = span.slots(&self.stack)?;
        let end = span.start + cells.len();
        if self.lists.len() < end {
            self.lists.resize(end, None);
        }
        let cache = &mut self.lists[end - 1];
        if let Some((start, ty)) = *cache
            && start == span.start
        {
            return Some(ty);
        }
        let mut ty = Union::NEVER;
        for cell in cells {
            let Mask::Scalar(u) = cell else { return None };
            ty = ty.join(*u);
        }
        *cache = Some((span.start, ty));
        Some(ty)
    }

    fn need(&mut self, ty: Base) -> Option<()> {
        Self::require(self.pop()?, ty)
    }

    fn require(mask: Mask, ty: Base) -> Option<()> {
        mask.scalar()?.is_subtype_of(Union::atom(ty)).then_some(())
    }

    fn merge(&mut self, pc: usize) -> Option<()> {
        while let Some(branch) = self.branches.last() {
            if branch.boundary > pc {
                break;
            }
            if branch.boundary != pc || self.stack.len() != branch.base + 1 {
                return None;
            }
            self.lists.truncate(branch.base);
            let top = self.stack.last_mut()?;
            top.join(branch.yes.as_ref()?)?;
            self.branches.pop();
        }
        Some(())
    }

    pub(super) fn scan<const COMPACT: bool>(
        &mut self,
        layouts: &Layouts,
        code: &[I],
        input: Base,
        call: impl FnMut(usize, Union) -> Option<Mask>,
    ) -> Option<Mask> {
        // These bodies have neither calls nor Stop. The stack holds
        // exactly the input below their operands. For a selection, merge
        // the true arm into the false arm just like merge at the Return.
        if let Some(short) = Short::operands(code, input, |i| self.capture(i)) {
            return short.checked(|mut no, yes| {
                no.join(&yes)?;
                Some(no)
            });
        }
        self.scan_with::<COMPACT>(layouts, code, input, call, Self::capture)
    }

    fn scan_with<const COMPACT: bool>(
        &mut self,
        layouts: &Layouts,
        code: &[I],
        input: Base,
        mut call: impl FnMut(usize, Union) -> Option<Mask>,
        capture: impl Fn(&Self, usize) -> Option<Mask>,
    ) -> Option<Mask> {
        self.stack.clear();
        self.lists.clear();
        self.branches.clear();
        self.stack.push(Mask::Scalar(Union::atom(input)));
        for (pc, op) in code.iter().enumerate() {
            self.merge(pc)?;
            let out = match *op {
                I::Push(ref v) => Mask::Scalar(Union::atom(v.kind())),
                I::Action(ref action) => Mask::Scalar(action.result),
                I::Load(i) => self.stack.get(i)?.clone(),
                I::Capture(i) => capture(self, i)?,
                I::CapturedIndex(span) => {
                    self.need(Base::Int)?;
                    let elements = if let Some(&ty) = self.shared.get(&span) {
                        ty
                    } else {
                        let mut ty = Union::NEVER;
                        for cell in span.slots(&self.globals)? {
                            ty = ty.join(cell.clone().into().scalar()?);
                        }
                        self.shared.insert(span, ty);
                        ty
                    };
                    Mask::Scalar(elements)
                }
                I::Invoke(slot) => call(slot, self.pop()?.scalar()?)?,
                I::Make { owner, tag } => Mask::make(layouts, owner, tag, self.pop()?.scalar()?)?,
                I::Dispatch {
                    owner,
                    start,
                    count,
                } => self
                    .pop()?
                    .dispatch(layouts, owner, start, count, &mut call)?,
                I::Cast(to) => Mask::Scalar(self.pop()?.scalar()?.converted(to)?),
                I::Op(op) => {
                    let (arg, result) = op.types();
                    self.need(arg)?;
                    self.need(arg)?;
                    Mask::Scalar(Union::atom(result))
                }
                I::Index(span) => {
                    self.need(Base::Int)?;
                    Mask::Scalar(self.elements(span)?)
                }
                I::Format(ref spec) if spec.integer() => {
                    self.need(Base::Int)?;
                    Mask::Scalar(Union::atom(Base::Str))
                }
                I::Display | I::Format(_) => {
                    self.pop()?.scalar()?;
                    Mask::Scalar(Union::atom(Base::Str))
                }
                I::Stop => {
                    self.need(Base::Str)?;
                    self.has_stop = true;
                    // The compact body no longer consumes pending operands
                    // of this arm. No normal control path reads them.
                    if COMPACT {
                        self.stack
                            .truncate(self.branches.last().map_or(1, |b| b.base));
                        self.lists.truncate(self.stack.len());
                    }
                    Mask::Scalar(Union::NEVER)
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
                    self.lists.truncate(self.stack.len());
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

#[cfg(test)]
mod short_scans {
    use super::super::{Nominal, Value};
    use super::*;

    #[test]
    fn short_scans_agree_with_the_stack_on_every_input_kind() {
        let layouts = Layouts::default();
        let mut check: Check = Check::default();
        check.globals.push(Mask::Scalar(Union::NEVER));
        check.globals.push(Mask::Named(Nominal {
            owner: 17,
            columns: vec![Union::ALL],
        }));
        for code in [
            [I::Push(Value::Num(8.into())), I::Return],
            [I::Push(Value::Bit(false)), I::Return],
            [I::Capture(0), I::Return],
            [I::Capture(1), I::Return],
            [I::Capture(2), I::Return],
            [I::Load(0), I::Return],
            [I::Load(1), I::Return],
            [I::Return, I::Return],
        ] {
            for input in KINDS {
                let scan = check.scan::<true>(&layouts, &code, input, |_, _| unreachable!());
                let stack = check.scan_with::<true>(
                    &layouts,
                    &code,
                    input,
                    |_, _| unreachable!(),
                    |c, i| c.globals.get(i).cloned(),
                );
                assert_eq!(
                    scan.map(|m| m.entry(vec![])),
                    stack.map(|m| m.entry(vec![]))
                );
            }
        }
    }

    #[test]
    fn scalar_prefix_matches_the_stack_for_raw_masks_and_missing_operands() {
        use super::super::{Arithmetic, Op};
        let mut check: Check<Vec<Union>> = Check::default();
        check
            .globals
            .extend((0..=Union::ALL.mask_index()).map(Union::from_mask_index));
        let layouts = Layouts::new();
        let indices = (0..=check.globals.len()).chain([usize::MAX]);
        let mut compare = |code: &[I]| {
            let expected = check.scalar_stack(&layouts, code);
            assert_eq!(check.scalar_result(&layouts, code), expected, "{code:?}");
        };
        for x in indices.clone() {
            compare(&[I::Capture(x), I::Return]);
            for y in indices.clone() {
                for op in [
                    Op::Add,
                    Op::Div,
                    Op::Rational(Arithmetic::Sub),
                    Op::Real(Arithmetic::Less),
                    Op::TextEq,
                    Op::Append,
                ] {
                    compare(&[I::Capture(x), I::Capture(y), I::Op(op), I::Return]);
                }
                for test in [I::Load(0), I::Push(Value::Bit(true)), I::Capture(y)] {
                    compare(&[
                        test,
                        I::JumpUnless(4),
                        I::Capture(x),
                        I::Jump(5),
                        I::Capture(y),
                        I::Return,
                    ]);
                }
            }
        }
    }

    #[test]
    fn binary_and_select_match_the_stack_including_dead_and_named_arms() {
        use super::super::Op;
        let mut check: Check = Check::default();
        check
            .globals
            .extend((0..=Union::ALL.mask_index()).map(|n| Mask::Scalar(Union::from_mask_index(n))));
        for owner in [1, 2] {
            check.globals.push(Mask::Named(Nominal {
                owner,
                columns: vec![Union::ALL],
            }));
        }
        let layouts = Layouts::new();
        let compare = |check: &mut Check, code: &[I]| {
            let short = check.scan::<true>(&layouts, code, Base::Bool, |_, _| unreachable!());
            let stack = check.scan_with::<true>(
                &layouts,
                code,
                Base::Bool,
                |_, _| unreachable!(),
                |c, i| c.globals.get(i).cloned(),
            );
            assert_eq!(
                short.map(|m| m.entry(vec![])),
                stack.map(|m| m.entry(vec![])),
                "{code:?}"
            );
        };
        // Include the first unavailable slot and a literal on each side.
        let end = check.globals.len();
        for x in 0..=end {
            for y in 0..=end {
                for op in [
                    Op::Add,
                    Op::Div,
                    Op::TextEq,
                    Op::Append,
                    Op::Real(super::super::Arithmetic::Less),
                ] {
                    compare(
                        &mut check,
                        &[I::Capture(x), I::Capture(y), I::Op(op), I::Return],
                    );
                }
                compare(
                    &mut check,
                    &[
                        I::Load(0),
                        I::JumpUnless(4),
                        I::Capture(x),
                        I::Jump(5),
                        I::Capture(y),
                        I::Return,
                    ],
                );
                compare(
                    &mut check,
                    &[
                        I::Capture(x),
                        I::JumpUnless(4),
                        I::Capture(y),
                        I::Jump(5),
                        I::Push(Value::Bit(false)),
                        I::Return,
                    ],
                );
            }
        }
        // Noncanonical targets must still reach the full validator.
        for (otherwise, end) in [(3, 5), (4, 4), (4, 6)] {
            compare(
                &mut check,
                &[
                    I::Load(0),
                    I::JumpUnless(otherwise),
                    I::Push(Value::Bit(true)),
                    I::Jump(end),
                    I::Load(0),
                    I::Return,
                ],
            );
        }
    }
}
