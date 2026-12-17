//! A numeric projection fixes the member, never the width of a later client.
use super::*;

const F: &str = "role F 'a:
    type v
    type e
    our a.f: [e] v
impl F int {type v=int; type e=[ask]; our x.f=ask::get()}
impl F float {type v=int; type e=[]; our x.f=99}
";

#[test]
fn independently_open_widths_and_a_declared_field_order() {
    for (body, ty, result) in [
        (
            "(first (1,), first (\"x\",2), first (true,2,3))",
            "() -> (int, str, bool)",
            "(1, \"x\", true)",
        ),
        (
            "(first (true,2,3), first (\"x\",2), first (1,))",
            "() -> (bool, str, int)",
            "(true, \"x\", 1)",
        ),
        ("first (duo \"value\" 3)", "() -> str", "\"value\""),
        ("first (first ((1, 2), 3))", "() -> int", "1"),
    ] {
        let src = format!(
            "struct duo 'x 'y ('y,'x)
our first p=p.0
our read ()={body}
read ()"
        );
        let (_, types) = Prelude::standard()
            .unwrap()
            .inspect_script(src.as_str().into())
            .unwrap();
        assert_eq!(
            types,
            [("first".into(), None), ("read".into(), Some(ty.into()))],
            "{src}"
        );
        assert_eq!(compile(&src).run(&mut Vec::new(), 128).unwrap(), [result]);
    }
}

#[test]
fn latent_only_on_selected_sibling_but_both_arguments_are_evaluated() {
    let src = format!(
        "{EFFECTS}my call p x=p.0 x
my first p=p.0
our chosen ()=call (fetch,send) 1
our swapped ()=call (send,fetch,fetch) 1
our eager ()=first (1,ask::get())
outside (chosen ())
catch swapped (): log::emit(),_ -> 3
outside (eager ())"
    );
    check(
        &src,
        &[
            ("chosen", "() -> [ask] int"),
            ("swapped", "() -> [log] int"),
            ("eager", "() -> [ask] int"),
        ],
    );
    assert_eq!(
        compile(&src).run(&mut Vec::new(), 128).unwrap(),
        ["2", "3", "2"]
    );
}

#[test]
fn dictionary_selection_waits_for_the_sibling_join() {
    for fun in [
        "my dict p=(if true: p.0 else: p.1).f",
        "my pick p=if true: p.0 else: p.1\nmy dict p=(pick p).f",
    ] {
        let src = format!(
            "{EFFECTS}{F}{fun}
our a ()=dict (1,2.0)
our b ()=dict (1,2)
(a(), outside (b()))"
        );
        check(&src, &[("a", "() -> int"), ("b", "() -> [ask] int")]);
        assert_eq!(
            compile(&src).run(&mut Vec::new(), 128).unwrap(),
            ["(99, 2)"]
        );
    }
}

#[test]
fn reject_unexecuted_ill_typed_clients() {
    let prelude = Prelude::standard().unwrap();
    for body in [
        "our bad (): str = first (1,2)",
        "our bad (): [] int = (first (1,2.0)).f",
        "our bad (): [] int = first (fetch,send) 1",
        "our bad ()=second (1,)",
        "our bad ()=first 1",
        "our bad ()=first [1]",
        "our bad ()=first ()",
        "our bad ()=first (\\x -> x)",
        "our bad ()=first {x:1,}",
        "struct s {x:int}\nour bad ()=first (s {x:1,})",
        "enum s = v int\nour bad ()=first (s::v 1)",
    ] {
        let src = format!("{EFFECTS}{F}my first p=p.0\nmy second p=p.1\n{body}");
        let err = prelude
            .compile_script(src.as_str().into())
            .err()
            .unwrap_or_else(|| panic!("{body}"));
        assert_eq!(err.cause, Cause::InconsistentTypes, "{body}");
    }
}

#[test]
fn a_local_prefix_forgets_only_its_unfed_private_formal() {
    let defs = "my keep a p=p.0\nmy own p={my q=keep 0; q p}";
    let src = format!(
        "{EFFECTS}{defs}
our read ()=(own (1,), own (true,2), own (\"x\",3,2))
our selected ()=own (fetch,send) 1
read()
outside (selected ())"
    );
    check(
        &src,
        &[
            ("read", "() -> (int, bool, str)"),
            ("selected", "() -> [ask] int"),
        ],
    );
    assert_eq!(
        compile(&src).run(&mut Vec::new(), 128).unwrap(),
        ["(1, true, \"x\")", "2"]
    );

    // The local name is unused in the last case. Its supplied receiver
    // remains a real obligation on the enclosing function's parameter.
    for body in [
        format!("{defs}\nour bad (): str=own (1,2)"),
        format!("{defs}\nour bad (): [] int=own (fetch,send) 1"),
        "my keep a p=a.0\nmy own p={my q=keep p; 1}\nour bad ()=own 1".to_owned(),
    ] {
        reject(&format!("{EFFECTS}{body}"));
    }
}

fn reject(src: &str) {
    let e = Prelude::standard()
        .unwrap()
        .compile_script(src.into())
        .err()
        .unwrap_or_else(|| panic!("{src}"));
    assert_eq!(e.cause, Cause::InconsistentTypes, "{src}");
}

#[test]
fn a_weak_projection_keeps_the_same_slots_across_components() {
    let defs = format!("{EFFECTS}{F}my id x=x\nmy first p=p.0\nmy q=id first\nmy own p=q p");
    for (first, second, ask, log) in [
        ("fetch", "send", "read", "other"),
        ("send", "fetch", "other", "read"),
    ] {
        let src = format!(
            "{defs}
our read ()=own ({first},{second}) 1
our other ()=own ({second},{first}) 1
outside ({ask} ())
catch {log} (): log::emit(),_ -> 4"
        );
        check(
            &src,
            &[
                ("read", "() -> [ask, log] int"),
                ("other", "() -> [ask, log] int"),
            ],
        );
        assert_eq!(compile(&src).run(&mut Vec::new(), 128).unwrap(), ["2", "4"]);
    }
    for body in [
        "our bad (): str=own (1,2)",
        "our bad (): [] int=own (fetch,send) 1",
        "our bad (): [] int=(own (1,2.0)).f",
    ] {
        reject(&format!("{defs}\n{body}"));
    }
}
