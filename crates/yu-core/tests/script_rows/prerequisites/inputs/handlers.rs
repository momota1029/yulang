//! §§5.2–3, 6.3. A handler can return a receiver, or one of the
//! inputs that decides which dictionary to use for that receiver.
use super::*;

const BOTH: &str = "my value flag=catch (if flag: b::get() else: 6):
    b::get(), k -> keyed {key:3,inner:cell {v:7}}
    x -> keyed {key:x,inner:cell {v:x}}
our read flag=(value flag).pick 1
(catch read true: a::get(), k -> k 4 + k 5)
(catch read false: a::get(), k -> k 4 + k 5)";

#[test]
fn both_handler_exits_preserve_their_own_key_and_receiver() {
    let src = format!("{KEYED}\n{BOTH}");
    check(&src, &[("read", "bool -> [a] int")]);
    assert_eq!(
        compile(&src).run(&mut Vec::new(), 64).unwrap(),
        ["29", "33"]
    );
    for bad in ["true", "1.5"] {
        let invalid = src.replace("key:x,", &format!("key:{bad},"));
        assert!(matches!(
            reject(invalid),
            Cause::InconsistentTypes | Cause::Unknown(_)
        ));
    }
}

#[test]
fn numeric_selection_joins_every_arm_before_choosing_the_dictionary() {
    let body = BOTH.replace("a::get()", "b::get()").replace("v:x", "v:2");
    let mixed = body.replace("key:x", "key:1.5");
    let scalar = mixed
        .replace("keyed {key:3,inner:cell {v:7}}", "3")
        .replace("keyed {key:1.5,inner:cell {v:2}}", "1.5")
        .replace("(value flag).pick 1", "(cell {v:7}).pick (value flag)");
    let repeated = FLOAT_KEY.replace("key:'k,", "key:'k,other:'k,");
    for (defs, program, expected) in [
        (FLOAT_KEY, mixed, ["29.0", "16.0"]),
        (FLOAT_KEY, scalar, ["29.0", "26.0"]),
        (
            &repeated,
            body.replace("key:", "other:1.5,key:"),
            ["29.0", "25.0"],
        ),
    ] {
        let src = format!("{defs}\n{program}");
        check(&src, &[("read", "bool -> [b] float")]);
        assert_eq!(compile(&src).run(&mut Vec::new(), 64).unwrap(), expected);
    }
}

#[test]
fn the_first_resumed_receiver_survives_a_second_shot() {
    let src = [
        KEYED,
        "
my value n=catch (keyed {key:b::get(),inner:cell {v:n}}):
    b::get(), k -> {my l=k 3; my r=k 5; l.pick 1 + r.pick 1}
    x -> x.pick 1
our read n=value n
my go (x: [a] _) = catch x: a::get(), k -> go (k 4) + go (k 5)
go (read 7)",
    ]
    .concat();
    // Four paths with independent answers, all with the same two keys.
    assert_eq!(compile(&src).run(&mut Vec::new(), 64).unwrap(), ["124"]);
}

#[test]
fn a_bare_resumption_forwards_the_second_field_request() {
    let src = [
        KEYED,
        "
my go (x:[b] _) = catch x:
    b::get(),k -> k 3
my value n = keyed {key:b::get(),inner:cell {v:b::get()+n}}
our read n=(go (value n)).pick 1
my again (x:[a,b] _) = catch x:
    a::get(), k -> again (k 4) + again (k 5)
    b::get(), k -> again (k 7)
again (read 2)",
    ]
    .concat();
    check(&src, &[("read", "int -> [a, b] int")]);
    assert_eq!(compile(&src).run(&mut Vec::new(), 64).unwrap(), ["33"]);
}

#[test]
fn reinstallation_can_split_a_shared_field_and_replace_a_constant() {
    let src = [
        KEYED,
        "
my h (a:[b] _) = catch a:
    b::get(), k -> {my p=h (k 3); keyed {key:p.key+1, inner:p.inner}}
    x -> keyed {key:x,inner:cell {v:x}}
our read ()=(h (b::get()+b::get())).pick 1
catch read (): a::get(), k -> k 4 + k 5",
    ]
    .concat();
    for (src, value) in [
        (src.clone(), "37"),
        (
            src.replace("key:p.key+1", "key:4")
                .replace("key:x,", "key:3,"),
            "29",
        ),
        (
            src.replace(
                "{my p=h (k 3); keyed {key:p.key+1, inner:p.inner}}",
                "h (k 3)",
            ),
            "33",
        ),
    ] {
        check(&src, &[("read", "() -> [a] int")]);
        assert_eq!(compile(&src).run(&mut Vec::new(), 64).unwrap(), [value]);
    }
}
