//! Check the option-prefix depth, declared depth and writer seen by
//! the real list checker. The theorem assumes the writer certifies that
//! no payload is present, independently of the tag sequence.
use super::*;
use std::{cell::RefCell, collections::BTreeSet, fmt::Write};

type Prefix = (usize, usize, bool, bool);
thread_local! {
    static PREFIXES: RefCell<Option<BTreeSet<Prefix>>> = const {RefCell::new(None)};
}

pub(super) fn observe(observed: usize, demanded: usize, clear: bool, accepted: bool) {
    PREFIXES.with_borrow_mut(|cases| {
        if let Some(cases) = cases {
            cases.insert((observed, demanded, clear, accepted));
        }
    });
}

#[test]
fn check_optional_rows() {
    let lib = Prelude::standard().unwrap();
    let mut all = BTreeSet::new();
    for (n, items) in [
        (1, "[nil]"),
        (2, "[nil]"),
        (2, "[nil,just nil]"),
        (3, "[nil]"),
        (3, "[just nil,nil]"),
        (3, "[nil,just nil,just (just nil)]"),
    ] {
        let ty = format!("{}B{}", "(opt ".repeat(n), ")".repeat(n));
        let src = format!("enum B=red int|blue\nmy v:list {ty}={items}\nv");
        PREFIXES.set(Some(BTreeSet::new()));
        let program = lib.compile_script(src.clone().into()).unwrap();
        let cases = PREFIXES.take().unwrap();
        assert!(!cases.is_empty(), "{src}");
        all.extend(cases);
        let expected = lib.compile_script(items.into()).unwrap();
        assert_eq!(
            program.run(&mut Vec::new(), 512).unwrap(),
            expected.run(&mut Vec::new(), 512).unwrap(),
            "{src}"
        );
    }
    let mut output = String::from("import Yulang.OptionalRows\nopen Yulang.OptionalRows.Replay\n");
    let mut altered = false;
    for (seen, needed, clear, accepted) in all {
        assert!(accepted && clear && seen > 0 && seen <= needed);
        writeln!(
            output,
            "example : check {seen} {needed} {clear} = {accepted} := by decide +kernel"
        )
        .unwrap();
        if !altered && seen < needed {
            for args in [
                format!("{seen} {needed} false"),
                format!("{seen} 0 true"),
                format!("{needed} {seen} true"),
            ] {
                writeln!(
                    output,
                    "example : check {args} = false := by decide +kernel"
                )
                .unwrap();
            }
            altered = true;
        }
    }
    assert!(altered);
    if let Ok(path) = std::env::var("YULANG_OPTIONAL_ROWS") {
        std::fs::write(path, output).unwrap();
    }
}
