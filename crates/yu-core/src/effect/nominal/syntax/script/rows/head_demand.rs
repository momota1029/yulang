//! HeadDemand.Job.early_exact. Only discard a private header if the
//! first external read must suspend on this exact declaration. A lexical
//! edge is a cheap hint, never evidence that a reference resolves to it.
use super::*;

// Follow Source::block_statements only to the first mandatory read.
// A plain initializer runs in the incoming scope, before its name binds.
fn first_expression(block: &Node) -> Option<Node> {
    use bindings::{LocalStep, ValuePattern};
    let stmt = block
        .children()
        .find(|s| s.kind() != K::BlockStatementSeparator)?;
    if stmt.kind() != K::Statement {
        return None;
    }
    match LocalStep::read(&stmt).ok()? {
        LocalStep::Expr(expr) => Some(expr),
        LocalStep::Value(_, ValuePattern::Check(pattern), rhs) => {
            bindings::plain_local(&pattern, &pattern.first_child()?)?;
            Some(rhs)
        }
        _ => None,
    }
}

pub(super) fn missing(
    d: &Driver<'_>,
    group: &[Rc<Definition>],
    schedule: &Schedule,
    owner: usize,
) -> Option<usize> {
    let &target = schedule.edges[owner].first()?;
    if target == owner
        || group[target].inferred.get().is_some()
        || d.selections.is_some()
        || d.retain_operands()
        || schedule.observed.is_some()
    {
        return None;
    }
    let f = &group[owner];
    if f.result.is_some() || f.scheme.is_some() || f.local_loop.is_some() || !f.clauses.is_empty() {
        return None;
    }
    let first;
    let call = match f.body.kind() {
        K::OperatorChain => &f.body,
        K::IndentedStatementBlock if !schedule.shape_only => {
            first = first_expression(&f.body)?;
            if first.kind() != K::OperatorChain {
                return None;
            }
            &first
        }
        _ => return None,
    };
    let mut parts = call.children();
    let head = parts.next()?;
    if head.kind() != K::IdentifierExpression {
        return None;
    }
    let name = plain_identifier(&head)?;
    if matches!(name, "true" | "false")
        || head.next_sibling().is_none()
        || !parts.all(|t| {
            matches!(
                t.kind(),
                K::MlArgument | K::CallTail | K::ColonApplicationTail
            )
        })
    {
        return None;
    }

    // Check shadowing and the same duplicate-binder guard as bind_parameter.
    let mut bound = rustc_hash::FxHashSet::default();
    if let Some(receiver) = &f.receiver {
        if !receiver.owner.is_empty()
            || !receiver.inherited.is_empty()
            || d.attached.layouts.contains_key(&receiver.owner)
        {
            return None;
        }
        bound.insert(receiver.name.as_str());
    }
    for p in &f.params {
        if matches!(p, Param::Unit) {
            continue;
        }
        let id = p.plain_binder()?;
        if id != "_" && !bound.insert(id) {
            return None;
        }
    }
    if bound.contains(name)
        || d.link
            .is_some_and(|l| !matches!(l.imports_reference(f.position, name, &head), Ok(false)))
        || d.local_constructor(f.position, name, &head).ok()?.is_some()
    {
        return None;
    }

    // A failed speculative lookup must not set the uninitialized-slot
    // flag on a later ordinary attempt.
    let before = d.missed_slot.get();
    let entry = d.global_entry(f.position, name, &head);
    d.missed_slot.set(before);
    let (value @ Data::Function(actual), key) = entry.ok()?? else {
        return None;
    };
    if !Rc::ptr_eq(actual, &group[target])
        || key.is_some_and(|k| d.stored.values.contains_key(k))
        || d.stored.binding(value).is_some()
    {
        return None;
    }
    #[cfg(test)]
    {
        tests::EARLY.update(|n| n + 1);
        if tests::EAGER.get() {
            return None;
        }
    }
    Some(target)
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::cell::Cell;

    thread_local! {
        pub(super) static EAGER: Cell<bool> = const { Cell::new(false) };
        pub(super) static EARLY: Cell<usize> = const { Cell::new(0) };
    }

    #[test]
    fn the_first_read_blocks_before_actuals_then_resumes() {
        let lib = Prelude::standard().unwrap();
        let src = r#"my seed = {say "seed"; 1+2}
my inner x = x+seed
our demand x = inner (x+1)
say (demand 5)"#;
        EARLY.take();
        let script = lib.compile_script(src.into()).unwrap();
        assert!(EARLY.take() > 0);
        let mut out = Vec::new();
        script.run(&mut out, 100).unwrap();
        assert_eq!(out, b"seed\n9\n");
    }

    #[test]
    fn direct_waits_preserve_types_and_diagnostics_on_resumption() {
        let lib = Prelude::standard().unwrap();
        for (declaration, call, ok) in [
            ("demand x = inner x", "demand 5", true),
            ("demand x =\n    my y = inner x\n    y", "demand 5", true),
            ("demand x =\n    inner x\n    x", "demand 5", true),
            (
                "demand x =\n    my y = inner x\n    y",
                r#"demand "bad""#,
                false,
            ),
            ("demand x = inner: x+1", "demand 5", true),
            ("demand x = inner (x+1)", r#"demand "bad""#, false),
            ("demand x = inner x", r#"demand "bad""#, false),
        ] {
            let src: Arc<str> = format!(
                "my seed = {{say 4; 1+2}}\nmy inner x = x+seed\nour {declaration}\nsay ({call})"
            )
            .into();
            EARLY.take();
            let shared = lib.check_at(src.clone(), None, true);
            assert!(EARLY.take() > 0, "{src}: {shared:?}");
            EAGER.set(true);
            let eager = lib.check_at(src.clone(), None, true);
            EAGER.set(false);
            assert_eq!(format!("{shared:?}"), format!("{eager:?}"), "{src}");
            assert_eq!(shared.is_ok(), ok, "{src}: {shared:?}");
        }
    }

    #[test]
    fn annotated_and_shadowed_heads_stay_on_the_ordinary_path() {
        let lib = Prelude::standard().unwrap();
        for declaration in [
            "demand (x:int) = inner x",
            "demand inner = inner 1",
            "demand inner =\n    my y = inner 1\n    y",
            "demand x =\n    my z = x\n    inner z",
        ] {
            let src: Arc<str> =
                format!("my seed = {{say 4; 1+2}}\nmy inner x = x+seed\nour {declaration}\nsay 0")
                    .into();
            EARLY.take();
            lib.check_at(src.clone(), None, true).unwrap();
            assert_eq!(EARLY.take(), 0, "{src}");
        }
    }
}
