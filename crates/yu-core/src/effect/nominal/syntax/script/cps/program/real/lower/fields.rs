//! Resolve a fold's initial tuple pattern without executing either stage.
//! The first stage may only unpack the tuple and close the next function.
//! The second sees fields by number, including repeated or reordered uses.
use super::*;

pub(in super::super::super) fn carry<const TRACE: bool>(
    p: &Program,
    id: u32,
    up: &[V],
    fields: usize,
) -> Option<Guarded> {
    let f = p.functions.get(id as usize)?;
    if f.strict != Some(id) || f.records != 0 || !f.lists.is_empty() || fields + 1 > SLOTS {
        return None;
    }
    let Instr::Unpack(start, Src::Local(1), n) = *p.code.get(f.pc)? else {
        return None;
    };
    if n as usize != fields || start as usize != f.arity + 1 {
        return None;
    }
    let mut b = Builder::new(p, fields + 1, Some(up), TRACE);
    let item = Name::Value(fields as u8);
    b.locals.clear();
    // Local 1 (the original tuple) cannot stand for a numeric operand.
    b.locals.extend([Name::Empty, Name::Empty]);
    match (f.arity, f.next) {
        (2, None) => b.locals.push(item),
        (1, Some(_)) => (),
        _ => return None,
    }
    b.locals.extend((0..n).map(|i| Name::Value(i as u8)));
    let mut pc = f.pc + 1;
    if let Some(next) = f.next {
        if let Instr::Jump(target) = *p.code.get(pc)? {
            if target <= pc {
                return None;
            }
            pc = target;
        }
        let Instr::Closure(dst, target, args) = *p.code.get(pc)? else {
            return None;
        };
        let body = p.functions.get(next as usize)?;
        if target != next
            || body.arity != 1
            || !body.numeric
            || body.records != 0
            || !body.lists.is_empty()
            || args.count as usize > LIMIT
            || !matches!(p.code.get(pc+1), Some(Instr::Return(Src::Local(i))) if *i == dst)
        {
            return None;
        }
        let mut captures = SmallVec::<[Name; 4]>::new();
        for &src in args.slice(p) {
            // A captured self is not a numeric input or an eligible callee.
            captures.push(if src == Src::Local(0) {
                Name::Empty
            } else {
                b.read(src)?
            });
        }
        let closed = b.environment(next, &captures)?;
        b.locals.clear();
        b.locals.extend([closed, item]);
        pc = body.pc;
    }
    let code = b.lower(pc)?;
    if !code.tuple || code.outputs.len() != fields {
        return None;
    }
    Some(Guarded {
        code,
        inputs: b.inputs.into_boxed_slice(),
    })
}
