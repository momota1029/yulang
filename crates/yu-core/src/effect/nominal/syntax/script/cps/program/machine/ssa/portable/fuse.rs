//! Fold single-entry pieces of a structured branch before resolving labels.
//! The slots and the operations on each taken edge keep their SSA order.
use super::{Code, Op, Plan};
use Code::*;

/// An integer comparison in one arm of a short circuit can supply the
/// result of its join directly. Keep the guard even on pure comparisons:
/// only the selected arm has to supply valid operands.
pub(super) fn guarded(plan: &Plan, code: &[(u16, Code)], dest: usize, op: Code) -> Option<Code> {
    let Phi(test, yes, no) = op else {
        return None;
    };
    let [.., (branch, If(predicate, otherwise)), second, third] = code else {
        return None;
    };
    if test != *predicate || row_prefix(code) {
        return None;
    }
    let (cmp, jump, and) = match (second, third) {
        (cmp, jump @ (_, Jump(_))) if no == test && yes == cmp.0 => (cmp, jump, true),
        (jump @ (_, Jump(_)), cmp) if yes == test && no == cmp.0 => (cmp, jump, false),
        _ => return None,
    };
    // The intervening nodes can include input and constant definitions.
    // Require this branch's own Else, End and first parameter. The arm's
    // local comparison cannot escape except via parameters of this join.
    let Jump(end) = jump.1 else { return None };
    if *otherwise as usize != jump.0 as usize + 1 || end as usize != dest || *branch >= jump.0 {
        return None;
    }
    for node in &plan.nodes[dest + 1..] {
        match node.op {
            Op::Constant(_) => continue,
            Op::Phi(_, a, b) if a == cmp.0 as usize || b == cmp.0 as usize => return None,
            Op::Phi(..) => continue,
            _ => break,
        }
    }
    Some(match (and, cmp.1) {
        (true, Less(a, b) | Greater(b, a)) => AndLess(test, a, b),
        (false, Less(a, b) | Greater(b, a)) => OrLess(test, a, b),
        (true, Eq(a, b)) => AndEq(test, a, b),
        (false, Eq(a, b)) => OrEq(test, a, b),
        _ => return None,
    })
}

/// A branch can read its immediately preceding comparison without
/// another dispatch. Keep writing the predicate for later join parameters.
fn branch(previous: (u16, Code), dest: usize, op: Code) -> Option<Code> {
    let (id, cmp) = previous;
    // No target or resumption can enter between adjacent definitions
    // unless the first one is itself a delimiter.
    if id as usize + 1 != dest {
        return None;
    }
    Some(match (cmp, op) {
        (Less(x, y) | Greater(y, x), If(t, f)) if t == id => LessIf(x, y, f),
        (Eq(x, y), If(t, f)) if t == id => EqIf(x, y, f),
        (Less(x, y) | Greater(y, x), Unless(t, f)) if t == id => LessUnless(x, y, f),
        (Eq(x, y), Unless(t, f)) if t == id => EqUnless(x, y, f),
        (Eq(x, y), BreakIf(t, n)) if t == id => EqBreak(x, y, n),
        _ => return None,
    })
}

// The row kernel matches the original stream including the branch and jump.
fn row_prefix(code: &[(u16, Code)]) -> bool {
    matches!(
        code,
        [(_, Mul(..)), (_, Add(..)), (_, Read(..)), (_, Read(..)), ..]
    )
}

/// Targets are SSA indices until this pass. Map elided definitions to
/// the next executable operation, including the one-past-the-end exit.
pub(super) fn resolve(plan: &Plan, code: &mut Vec<(u16, Code)>) -> Option<()> {
    let pair = row_prefix(code);
    // The plan builder caps all definitions, including non-executable
    // nodes. Fill each label once without growing a second instruction list.
    let mut table = [0u16; super::MAX_NODES + 1];
    let labels = table.get_mut(..=plan.nodes.len())?;
    let mut next = 0;
    let mut n = 0;
    for i in 0..code.len() {
        let (id, op) = code[i];
        if !pair {
            if let Jump(target) = op
                && target as usize == id as usize + 2
            {
                continue;
            }
            if n > 0
                && matches!(op, If(..) | Unless(..) | BreakIf(..))
                && let Some(fused) = branch(code[n - 1], id as usize, op)
            {
                code[n - 1].1 = fused;
                continue;
            }
        }
        while next <= id as usize {
            labels[next] = n as u16;
            next += 1;
        }
        code[n] = (id, op);
        n += 1;
    }
    code.truncate(n);
    labels[next..].fill(n as u16);
    for (_, op) in code {
        if let If(_, target)
        | Unless(_, target)
        | Jump(target)
        | Back(_, _, target)
        | LessIf(_, _, target)
        | LessUnless(_, _, target)
        | EqIf(_, _, target)
        | EqUnless(_, _, target) = op
        {
            *target = *labels.get(*target as usize)?;
        }
    }
    Some(())
}

#[cfg(test)]
mod tests;
