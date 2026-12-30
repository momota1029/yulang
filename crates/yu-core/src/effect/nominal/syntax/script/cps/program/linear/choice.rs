//! A test may choose a different immediate transfer on each path.
//! Both paths must establish linear use independently. A continuation
//! used as a predicate, saved as data or returned is not an immediate use.
use super::*;

// Only arms of the previously verified single-force handler can share
// its delayed-argument grant. The dynamic check also verifies entry
// against the current root in the shared case.
pub(in super::super) fn branch_grant(p: &Program, table: usize) -> Option<usize> {
    let owner = p.handlers.get(table)?.owner?;
    let f = p.functions.get(owner)?;
    if !matches!(f.entry, Entry::Handle(i) if i == table)
        || !matches!(f.depth, Depth::Closed | Depth::Open(_) | Depth::Shared)
    {
        return None;
    }
    Some(f.grants + f.delayed.trailing_zeros() as usize)
}

pub(in super::super) fn branch(p: &Program, table: usize, key: usize) -> Option<Choice> {
    let grant = branch_grant(p, table)?;
    let handler = &p.handlers[table];
    let owner = handler.owner?;
    let action = grant - p.functions[owner].grants;
    let arm = handler.arms.iter().find(|a| a.operation == key)?;
    if !arm.keep || arm.transfer.is_some() {
        return None;
    }
    let (mut builder, input) = Builder::arm(p, owner, action);
    let Exit::Split {
        test,
        yes,
        no,
        locals,
    } = builder.exit::<true>(arm.pc, input, None)?
    else {
        return None;
    };
    // The copies retain the prefix's temporary numbers and remaining
    // fuel. A second split or non-tail call rejects the entire choice.
    let path = |pc| {
        let mut b = builder.clone();
        let end = b.exit::<true>(pc, locals.clone(), None)?;
        let transfer = b.finish(end, owner, action, grant)?;
        (!transfer.retained).then_some(transfer)
    };
    Some(Choice {
        test,
        yes: path(yes)?,
        no: path(no)?,
        prefix: builder.operations,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn selected(arm: &str) -> Option<Choice> {
        let source = format!(
            r#"act out:
    our give: int -> ()
my numbers n =
    for i in 0..<n: out::give (i*3)
my total(x: [out] _, s: int) = catch x:
    out::give v, k -> {arm}
    _ -> s
say: total(numbers 10, 0)"#
        );
        let p = Prelude::standard()
            .unwrap()
            .compile_cps_program_at(source.into(), None)
            .unwrap();
        p.0.handlers.iter().enumerate().find_map(|(table, h)| {
            h.arms
                .iter()
                .find_map(|arm| branch(&p.0, table, arm.operation))
        })
    }

    #[test]
    fn each_exit_resumes_exactly_once() {
        let c = selected("if v < 3: total(k (), s+v) else: total(k (), s-v)").unwrap();
        assert!(matches!(c.test, Input::Temporary(0)));
        assert!(matches!(
            c.prefix.as_slice(),
            [Eval::Binary(Arithmetic::Less, ..)]
        ));
        assert_eq!(c.yes.owner, c.no.owner);
        assert_eq!(c.yes.grant, c.no.grant);
        for (t, op) in [(&c.yes, Arithmetic::Add), (&c.no, Arithmetic::Sub)] {
            assert!(!t.retained);
            assert!(matches!(t.args[1], Input::Temporary(1)));
            assert!(matches!(t.operations.as_slice(), [
                Eval::Binary(Arithmetic::Less, ..),
                Eval::Binary(actual, Input::Owner(Src::Local(2)), Input::Payload)
            ] if *actual == op));
        }
    }

    #[test]
    fn a_missing_or_repeated_resume_on_one_path_rejects_both() {
        assert!(selected("if v < 3: total(k (), s+v) else: s").is_none());
        assert!(
            selected("if v < 3: total(k (), s+v) else: total(k (), s)+total(k (), s)").is_none()
        );
    }
}
