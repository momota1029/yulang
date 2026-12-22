//! A return, Leave and program exit discard a window in different
//! ways. Propagate the actual exit backwards without conflating them.
use super::*;
use Instr::*;

pub(super) fn propagate(p: &mut Program) {
    // Branch targets are stable. A forward successor has already
    // been normalized, so we can read the answer from the code itself.
    for pc in (0..p.code.len().saturating_sub(1)).rev() {
        let op = p.code[pc];
        let next = p.code[pc + 1];
        if let Jump(to) = op
            && to > pc
            // The jump over the last out-of-line definition has
            // the one-past-the-end offset as its target.
            && let Some(&exit @ (Return(_) | Leave(_) | End)) = p.code.get(to)
        {
            p.code[pc] = exit;
            continue;
        }
        let use_slot = match next {
            Return(x) | Leave(x) => x,
            End => Src::Unit,
            _ => continue,
        };
        match op {
            Call { dest, .. } if matches!(next, Return(Src::Local(i)) if i==dest) => {
                if let Call { tail, .. } = &mut p.code[pc] {
                    *tail = true;
                }
            }
            Copy(dst, x) if use_slot == Src::Local(dst) => {
                p.code[pc] = if matches!(next, Return(_)) {
                    Return(x)
                } else {
                    Leave(x)
                };
            }
            _ => {
                if let Some(dst) = pure_result(p, op)
                    && preserved(use_slot, dst)
                {
                    p.code[pc] = next;
                }
            }
        }
    }
}

// The required value lives below the truncated part of the window,
// or does not depend on the window. An upvalue needs the environment.
fn preserved(x: Src, dst: u32) -> bool {
    match x {
        Src::Local(i) | Src::Take(i) | Src::Shot(i) => i < dst,
        Src::Up(_) | Src::CapturedShot(_) | Src::Peer(_) => dst > 0,
        _ => true,
    }
}

// Effects in the arguments have already run. Retain reads of globals
// (which might not be initialized), conversions and spread validation.
fn pure_result(p: &Program, op: Instr) -> Option<u32> {
    let ready = |x: Src| !matches!(x, Src::Global(_));
    match op {
        Copy(dst, x) if ready(x) => Some(dst),
        Tag(dst, _, x) if x.is_none_or(ready) => Some(dst),
        Closure(dst, _, args) if args.slice(p).iter().copied().all(ready) => Some(dst),
        Build(dst, id) => {
            let pure = match &p.products[id as usize] {
                Product::Text(_) => false,
                Product::Tuple(args) | Product::Struct(_, args) => {
                    args.slice(p).iter().copied().all(ready)
                }
                Product::List(items) => items.iter().all(|&(v, spread)| !spread && ready(v)),
                Product::Record(items) => items.iter().all(|(name, v)| name.is_some() && ready(*v)),
            };
            pure.then_some(dst)
        }
        _ => None,
    }
}
