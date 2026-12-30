//! Each leaf either resumes once through the same owner, or returns
//! directly without touching the continuation. A split must leave at
//! least one live path for the caller of the operation.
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
    let end = builder.exit::<true>(arm.pc, input, None)?;
    Tree {
        owner,
        action,
        grant,
        splits: 8,
    }
    .choice(builder, end)
}

struct Tree {
    owner: usize,
    action: usize,
    grant: usize,
    splits: usize,
}

impl Tree {
    fn choice(&mut self, builder: Builder<'_>, end: Exit) -> Option<Choice> {
        let Exit::Split {
            test,
            yes,
            no,
            locals,
        } = end
        else {
            return None;
        };
        // Builder fuel limits a single path. Share a separate budget
        // across siblings to bound re-visits of a common suffix.
        self.splits = self.splits.checked_sub(1)?;
        let yes = self.path(builder.clone(), yes, locals.clone())?;
        let no = self.path(builder.clone(), no, locals)?;
        if matches!((&yes, &no), (Path::Stop { .. }, Path::Stop { .. })) {
            return None;
        }
        Some(Choice {
            test,
            yes,
            no,
            prefix: builder.operations,
        })
    }

    fn path(&mut self, mut b: Builder<'_>, pc: usize, locals: Slots) -> Option<Path> {
        // Keep the full prefix so temporary numbers retain their meaning.
        // Lowering emits only the suffix introduced on the selected path.
        let end = b.exit::<true>(pc, locals, None)?;
        Some(match end {
            Exit::Split { .. } => Path::Branch(Box::new(self.choice(b, end)?)),
            Exit::Return(result) => Path::Stop {
                operations: b.operations,
                result,
            },
            Exit::Call(..) => {
                let transfer = b.finish(end, self.owner, self.action, self.grant)?;
                if transfer.retained {
                    return None;
                }
                Path::Resume(transfer)
            }
        })
    }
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
        let (Path::Resume(yes), Path::Resume(no)) = (&c.yes, &c.no) else {
            panic!("both arms resume")
        };
        assert_eq!(yes.owner, no.owner);
        assert_eq!(yes.grant, no.grant);
        for (t, op) in [(yes, Arithmetic::Add), (no, Arithmetic::Sub)] {
            assert!(!t.retained);
            assert!(matches!(t.args[1], Input::Temporary(1)));
            assert!(matches!(t.operations.as_slice(), [
                Eval::Binary(Arithmetic::Less, ..),
                Eval::Binary(actual, Input::Owner(Src::Local(2)), Input::Payload)
            ] if *actual == op));
        }
    }

    #[test]
    fn a_direct_return_can_end_either_path() {
        let c = selected("if v < 3: total(k (), s+v) else: s").unwrap();
        assert!(matches!(c.yes, Path::Resume(_)));
        assert!(matches!(
            c.no,
            Path::Stop {
                result: Input::Owner(Src::Local(2)),
                ..
            }
        ));
        let c = selected("if v < 3: s+v else: total(k (), s-v)").unwrap();
        assert!(matches!(
            c.yes,
            Path::Stop {
                result: Input::Temporary(1),
                ..
            }
        ));
        assert!(matches!(c.no, Path::Resume(_)));
    }

    #[test]
    fn nested_paths_keep_their_prefix_temporary_numbers() {
        let c = selected("if v < 3: s else: if v < 7: total(k (), s+v) else: s-v").unwrap();
        let Path::Branch(inner) = c.no else {
            panic!("the second test is nested")
        };
        assert_eq!(inner.prefix.len(), 2);
        assert!(matches!(inner.test, Input::Temporary(1)));
        assert!(matches!(inner.yes, Path::Resume(_)));
        assert!(matches!(
            inner.no,
            Path::Stop {
                result: Input::Temporary(2),
                ..
            }
        ));
    }

    #[test]
    fn a_repeated_resume_on_one_path_rejects_both() {
        assert!(
            selected("if v < 3: total(k (), s+v) else: total(k (), s)+total(k (), s)").is_none()
        );
    }
}
