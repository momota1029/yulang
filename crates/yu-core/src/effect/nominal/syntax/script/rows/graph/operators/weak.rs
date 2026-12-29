//! WeakOperators.checked. A module can commit a primitive bound on a
//! stored operator while some of the incoming wrapper ports are open.
use super::*;
use std::{cell::RefCell, fmt::Write};

thread_local! {
    static REPORTS: RefCell<Option<Vec<(Arithmetic, Bound, Option<Bound>)>>> =
        const { RefCell::new(None) };
}

pub(super) fn record(g: &Graph, id: Id, op: Arithmetic, lower: Bound, chosen: Option<Bound>) {
    if g.weak_operators.contains(&id) && !lower.unit && !lower.range {
        REPORTS.with_borrow_mut(|r| {
            if let Some(log) = r {
                log.push((op, lower, chosen));
            }
        });
    }
}

#[test]
fn check_weak_operators() {
    let lib = Prelude::standard().unwrap();
    let mut text = String::from("import Yulang.WeakOperators\nopen Yulang.WeakOperators\n");
    for (body, call, want) in [
        ("x.a-y", "h {a:6,b:4} 3", Some(Base::Float)),
        ("x.a*y", "h {a:6} 3.0", Some(Base::Float)),
        ("x.a/y", "h {a:6} 3", Some(Base::Float)),
        ("x.a+y", r#"h {a:"c"} "d""#, Some(Base::Str)),
        ("x.a+y", "1", None),
    ] {
        let src = format!("my make n=\\x y -> {body}\nmy g=make 0\nmy h p q=g p q\n{call}");
        REPORTS.set(Some(Vec::new()));
        let ok = lib.inspect_script(src.clone().into()).is_ok();
        let reports = REPORTS.take().unwrap();
        assert_eq!(ok, want.is_some(), "{src}");
        assert!(!reports.is_empty(), "{src}");
        for (idx, (op, lower, chosen)) in reports.into_iter().enumerate() {
            assert_eq!(chosen, want.map(Bound::scalar), "{src}");
            let kind = match op {
                Arithmetic::Add => ".add",
                Arithmetic::Eq => ".eq",
                Arithmetic::Sub | Arithmetic::Mul | Arithmetic::Div => ".number",
            };
            let tags = lower
                .scalars
                .atoms()
                .map(|b| format!(".{}", b.name()))
                .collect::<Vec<_>>()
                .join(",");
            let answer = chosen.map_or("none".to_string(), |d| {
                format!("(some .{})", d.scalars.sole_atom().unwrap().name())
            });
            let check = format!("example : check {kind} [{tags}]");
            writeln!(text, "{check} {answer} = true := by decide +kernel").unwrap();
            if idx == 0 {
                let other = if chosen.is_some() {
                    "none"
                } else {
                    "(some .float)"
                };
                writeln!(text, "{check} {other} = false := by decide +kernel").unwrap();
            }
        }
    }
    if let Ok(path) = std::env::var("YULANG_WEAK_OPERATORS") {
        std::fs::write(path, text).unwrap();
    }
}
