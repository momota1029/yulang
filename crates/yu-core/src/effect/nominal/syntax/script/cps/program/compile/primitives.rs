//! Select strict calls and fully applied primitive operations. The
//! forwarding relation has at most one successor per function. Removing
//! each link on the first visit also ends a path that enters a cycle.
use super::*;

fn forwards(p: &Program, f: &Function) -> Option<usize> {
    if !matches!(f.entry, Entry::Code)
        || f.charged
        || f.delayed | f.records | f.erased != 0
        || f.next.is_some()
        || !f.lists.is_empty()
        || !matches!(f.depth, Depth::Closed | Depth::Open(_))
    {
        return None;
    }
    let &Instr::Call {
        function: Src::Function(id),
        args,
        tail: true,
        edge: Edge::Ordinary,
        ..
    } = p.code.get(f.pc)?
    else {
        return None;
    };
    let target = id as usize;
    (f.arity == p.functions[target].arity
        && args
            .slice(p)
            .iter()
            .copied()
            .eq((1..=f.arity as u32).map(Src::Local)))
    .then_some(target)
}

fn transparent(p: &Program, f: &Function, op: Builtin) -> bool {
    // Scalar values cannot carry a closure or resumption across a guard.
    p.parents.is_empty()
        || (0..f.arity).all(|i| {
            matches!(p.permissions[f.grants + i], Permission::Glob)
                || matches!(op, Builtin::Native(x) if !x.list_input(i))
        })
}

pub(super) fn select(p: &mut Program) {
    for (id, f) in p.functions.iter_mut().enumerate() {
        if (1..=4).contains(&f.arity)
            && matches!(f.entry, Entry::Code)
            && !f.charged
            && f.delayed | f.erased == 0
            && matches!(f.depth, Depth::Closed | Depth::Open(_))
        {
            f.strict = Some(id as u32);
        }
    }
    let mut targets = p
        .functions
        .iter()
        .map(|f| match f.entry {
            Entry::Primitive(op) => Some((op, 0u32)),
            _ => None,
        })
        .collect::<Vec<_>>();
    let mut links = p
        .functions
        .iter()
        .map(|f| forwards(p, f))
        .collect::<Vec<_>>();
    let mut path = Vec::new();
    for mut id in 0..links.len() {
        while let Some(next) = links[id].take() {
            path.push(id);
            id = next;
        }
        let mut target = targets[id];
        let mut strict = p.functions[id].strict;
        while let Some(i) = path.pop() {
            target = target
                .filter(|&(op, _)| transparent(p, &p.functions[i], op))
                .map(|(op, depth)| (op, depth + 1));
            targets[i] = target;
            // RegisterCalls.through_windows. Keep the original entry
            // for partial, protected and depth-counted applications.
            if let Some(entry) = &mut p.functions[i].strict {
                *entry = strict.unwrap_or(*entry);
            }
            strict = p.functions[i].strict;
        }
    }
    // Keep the original entries for partial applications and values
    // called under a dynamically installed protection.
    for instr in &mut p.code {
        if let Instr::Call {
            dest,
            function: Src::Function(id),
            args,
            edge: Edge::Ordinary,
            ..
        } = *instr
            && let Some((op, depth)) = targets[id as usize]
            && args.count as usize == op.arity()
        {
            *instr = Instr::Primitive(dest, op, args, depth);
        }
    }
    scalar_entries(p);
}

// A backward pass suffices for acyclic scalar regions. A dynamic
// callee is checked at the call, after resolving any partial application.
// A nullary entry can be the suspended argument of a strict call.
fn scalar_entries(p: &mut Program) {
    let eligible = |id: u32, f: &Function| {
        (f.strict == Some(id)
            || (f.arity == 0
                && !f.charged
                && matches!(f.entry, Entry::Code)
                && matches!(f.depth, Depth::Closed | Depth::Open(_))))
            && f.next.is_none()
    };
    let mut ok = vec![false; p.code.len() + 1];
    for (pc, &op) in p.code.iter().enumerate().rev() {
        ok[pc] = match op {
            Instr::Return(_) => true,
            Instr::Closure(_, id, _) => eligible(id, &p.functions[id as usize]) && ok[pc + 1],
            Instr::Call {
                dest,
                function: Src::Function(_) | Src::Local(_) | Src::Up(_),
                tail,
                edge: Edge::Ordinary,
                ..
            } => {
                ok[pc + 1]
                    && (!tail
                        || matches!(p.code.get(pc+1), Some(&Instr::Return(Src::Local(i))) if i == dest))
            }
            Instr::Copy(..)
            | Instr::Project(..)
            | Instr::Argument(..)
            | Instr::Not(..)
            | Instr::Binary(..)
            | Instr::Widen(..)
            | Instr::Width(..)
            | Instr::SelectWidths(..)
            | Instr::Cast(..) => ok[pc + 1],
            Instr::Jump(to) => to > pc && ok[to],
            Instr::Unless(_, to) => to > pc && ok[to] && ok[pc + 1],
            // The private interpreter stops *before* an abort. A
            // successful arm of the same test can still finish here.
            Instr::Primitive(_, Builtin::Abort, ..) => true,
            Instr::Build(dst, index) => {
                matches!(p.products[index as usize], Product::Tuple(_))
                    && matches!(p.code.get(pc+1), Some(&Instr::Return(Src::Local(i))) if i == dst)
            }
            _ => false,
        };
    }
    for (id, f) in p.functions.iter_mut().enumerate() {
        f.numeric = eligible(id as u32, f) && ok[f.pc];
    }
}
