//! §2.2, §4.6, §5.4. Inspect the declaration even in the absence of a call.
use super::*;

const BOX: &str = "act tick 'a:
    pub ping: 'a -> 'a

type box 'e 'a with:
    struct self:
        run: () -> [tick 'a; 'e] ()
    pub b.handle(f: 'a -> 'a): ['e] () =
        my loop(x: [_] _) = catch x:
            tick::ping v, k -> loop:k:f v
        loop:b.run()";
const HANDLE: (&str, &str) = (
    "box.handle",
    "box('e, 'a) -> ('a -> ['e1] 'a) -> ['e, 'e1] ()",
);

#[test]
fn methods_share_the_receiver_variables_and_check_unused_definitions() {
    check(BOX, &[HANDLE]);
    let src = "type box 'a with:
    struct self:
        value: 'a
    pub b.map (f: 'a -> 'a) = f b.value";
    check(src, &[("box.map", "box 'a -> ('a -> ['e] 'a) -> ['e] 'a")]);
    let bad = src.replace("f b.value", "missing_name");
    assert!(
        matches!(Prelude::standard().unwrap().compile_script(bad.into()).err().unwrap().cause,Cause::Unknown(n) if n=="missing_name")
    );
}

#[test]
fn a_stored_request_keeps_its_reply_and_residual_across_a_call() {
    let src = format!(
        r"act extra:
    pub log: () -> ()
{BOX}

my send () =
    my v = tick::ping 4
    say v
    extra::log()
our make () = box {{run:send}}
my exec (b:box 'e 'a) = b.handle (\x -> x+1)
our run () =
    my b = box {{run:send}}
    exec b
catch run(): extra::log(), k -> ()"
    );
    check(
        &src,
        &[
            HANDLE,
            ("make", "() -> box('[extra, out], int)"),
            ("run", "() -> [extra, out] ()"),
        ],
    );
    let mut out = Vec::new();
    assert_eq!(compile(&src).run(&mut out, 256).unwrap(), ["()"]);
    assert_eq!(out, b"5\n");
    let unused = src.split("catch run()").next().unwrap();
    for bad in [
        unused.replace("x+1", "not x"),
        unused.replace("extra::log()", "true"),
    ] {
        assert!(
            Prelude::standard()
                .unwrap()
                .compile_script(bad.into())
                .is_err(),
            "{unused}"
        );
    }
}

#[test]
fn scoped_effects_are_resolved_at_the_declaration() {
    let src = format!("mod nested:\n    {}", BOX.replace('\n', "\n    "));
    check(
        &src,
        &[(
            "nested::box.handle",
            "nested::box('e, 'a) -> ('a -> ['e1] 'a) -> ['e, 'e1] ()",
        )],
    );
    let distinct = "mod nested:
    act ask:
        pub get: () -> int
    pub get () = catch ask::get(): ask::get(), k -> k 41
mod other:
    act ask:
        pub get: () -> bool
    pub get () = catch ask::get(): ask::get(), k -> k true
if other::get(): nested::get()+1 else: 0";
    assert_eq!(compile(distinct).run(&mut Vec::new(), 256).unwrap(), ["42"]);
    let outside = "mod nested:
    act ask:
        pub get: () -> int
ask::get()";
    assert!(
        matches!(Prelude::standard().unwrap().compile_script(outside.into()).err().unwrap().cause,Cause::Unknown(n) if n=="ask")
    );
}

#[test]
fn list_fields_keep_the_invariant_element_at_construction_and_projection() {
    let decl = "role First 'a:
    our a.first: int
struct bag { items: list int } with:
    impl First:
        our b.first = b.items[0]";
    let src = format!(
        "{decl}
our read (b:bag) = b.items
my b = bag {{items:[1,2]}}
(read b, b.first)"
    );
    check(&src, &[("read", "bag -> list int")]);
    assert_eq!(
        compile(&src).run(&mut Vec::new(), 64).unwrap(),
        ["([1, 2], 1)"]
    );
    let bad = format!("{decl}\nour bad () = bag {{items:[\"no\"]}}");
    assert_eq!(
        Prelude::standard()
            .unwrap()
            .compile_script(bad.into())
            .err()
            .unwrap()
            .cause,
        Cause::InconsistentTypes
    );
}
