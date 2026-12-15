#![cfg(feature = "syntax")]
//! §1.2. Documentation belongs to syntax, including in nested declarations.
use yu_core::effect::nominal::syntax::{Cause, Prelude};

#[test]
fn docs_keep_the_original_offsets_and_do_not_change_a_scheme() {
    let lib = Prelude::standard().unwrap();
    let src = "---
catch out loop junction
---
-- 日本語
our id x = -- identity
    x
our twice f x = f (f x) -- redo
";
    let (_, expected) = lib
        .inspect_script("our id x = x\nour twice f x = f (f x)".into())
        .unwrap();
    assert_eq!(lib.inspect_script(src.into()).unwrap().1, expected);
    let missing = format!("{src}missing");
    let err = lib.compile_script(missing.into()).err().unwrap();
    assert_eq!(err.cause, Cause::Unknown("missing".into()));
    assert_eq!(err.range, src.len()..src.len() + 7);
}

#[test]
fn docs_inside_blocks_do_not_leave_empty_statements() {
    let src = "act ask:
    -- A request
    our get: () -> int
struct item:
    -- A field
    n: int
{
    -- A local
    my x = item {n: 7}
    catch ask::get(): ask::get(), k -> k x.n
}";
    let script = Prelude::standard()
        .unwrap()
        .compile_script(src.into())
        .unwrap();
    assert_eq!(script.run(&mut Vec::new(), 64).unwrap(), ["7"]);
}

#[test]
fn custom_preludes_and_literal_text() {
    Prelude::load("-- Options\npub enum opt 'a = nil | just 'a\npub use opt::*".into()).unwrap();
    let mut out = Vec::new();
    Prelude::standard()
        .unwrap()
        .compile_script("print \"-- literal\"".into())
        .unwrap()
        .run(&mut out, 64)
        .unwrap();
    assert_eq!(out, b"-- literal");
}
