//! A for body can finish silently, update one scalar at its last
//! instruction, or yield a bit marking where the VM must take over.
use super::*;

#[derive(Clone, Copy, PartialEq)]
pub(in super::super::super) enum Action {
    Check,
    Update(Src),
    First,
}

#[derive(Clone, Copy)]
pub(super) struct Site {
    pub first: usize,
    pub end: usize,
    action: Action,
    silent_exit: bool,
}

pub(in super::super::super) fn prepare<'a, const TRACE: bool>(
    p: &'a Program,
    pc: usize,
    item: u32,
    end: usize,
    globals: &'a [Option<V>],
    outer: &'a [V],
) -> Option<(Action, traversal::Bound<'a>)> {
    let first = item as usize;
    if !(1..=SLOTS).contains(&first) {
        return None;
    }
    // Only a binding outside this loop can designate one cell for
    // the entire traversal. Machine::cell still resolves the live
    // delimiter at entry. No cell address survives this invocation.
    let invariant = |r| match r {
        Src::Local(k) => (k as usize) < outer.len(),
        Src::Global(_) | Src::Up(_) => true,
        _ => false,
    };
    // This scan only picks the calling convention to try. Every
    // reachable exit still goes through loop_result.
    let action = p
        .code
        .get(pc..end)?
        .iter()
        .take(LIMIT)
        .enumerate()
        .find_map(|(i, &op)| match op {
            Instr::Store(r, _, path)
                if invariant(r)
                    && p.updates[path as usize].is_empty()
                    && matches!(p.code.get(pc + i + 1), Some(Instr::Leave(Src::Unit))) =>
            {
                Some(Action::Update(r))
            }
            Instr::Store(..) | Instr::Send(..) => Some(Action::First),
            _ => None,
        })
        .unwrap_or(Action::Check);
    // The very first cell read must be the accumulator. Check before
    // allocating a builder for a traversal that cannot bind it.
    if let Some(&Instr::Load(_, r)) = p.code.get(pc)
        && action != Action::Update(r)
    {
        return None;
    }
    let up: &[V] = match outer.first() {
        Some(V::Closure(_, f)) if f.guard.is_none() => &f.captures,
        _ => &[],
    };
    let index = u8::from(action != Action::First);
    // The loop item follows the outer frame, not the function arguments.
    let mut locals = Vec::with_capacity(first + 1);
    locals.resize(first, Name::Empty);
    locals.push(Name::Value(index));
    let mut b = Builder::with_locals(p, index as usize + 1, Some(up), TRACE, locals);
    b.check = Some(Site {
        first,
        end,
        action,
        silent_exit: false,
    });
    b.traversal = Some(traversal::Context {
        globals,
        outer,
        item: index,
        second: None,
        reduction: None,
        select: false,
        prepend: None,
        prefix_base: None,
    });
    let code = b.lower(pc)?;
    // With a store, send or stop on every lowered path, searching for
    // the first marked item can never skip even one iteration.
    if action == Action::First && !b.check?.silent_exit {
        return None;
    }
    if code.tuple || code.outputs.len() != 1 {
        return None;
    }
    Some((
        action,
        traversal::Bound {
            plan: Guarded {
                code,
                inputs: b.inputs.into_boxed_slice(),
            },
            values: b.borrowed,
            projections: &p.projections,
            prefix_base: None,
            prepend: false,
        },
    ))
}

impl Builder<'_> {
    pub(super) fn load_cell(&self, r: Src) -> Option<Name> {
        (self.check?.action == Action::Update(r)).then_some(Name::Value(0))
    }

    pub(super) fn loop_result(&mut self, pc: usize, op: Instr) -> Option<Output> {
        let site = self.check?;
        let slot = match (site.action, op) {
            (Action::First, _) => {
                let bit = self.slot()?;
                let silent = matches!(op, Instr::Leave(_));
                self.check.as_mut()?.silent_exit |= silent;
                self.ops.push(Op::Bit(bit, !silent));
                bit
            }
            (_, Instr::Leave(Src::Unit)) => 0,
            (Action::Update(cell), Instr::Store(r, x, path))
                if r == cell
                    && self.p.updates.get(path as usize)?.is_empty()
                    && pc + 1 < site.end
                    && matches!(self.p.code[pc + 1], Instr::Leave(Src::Unit)) =>
            {
                self.read(x)?.index()?
            }
            _ => return None,
        };
        Some(Output {
            tuple: false,
            positions: smallvec![slot],
        })
    }
}
