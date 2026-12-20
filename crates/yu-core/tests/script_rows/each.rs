//! §3c, §5.8, §6.3. Keep the iteration constraint across each use
//! of a scheme and the lexical escape separate from caller effects.
use super::*;

const ENUMERATE: &str = "'a -> [nondet] 'b where 'a: Fold(item = 'b)";
const COLLECT: &str = "'a -> list 'b where 'a: Fold(item = 'b)";

#[test]
fn a_library_body_and_an_independent_loop_have_the_same_open_scheme() {
    let source = "our library xs = each xs
our visit xs = sub::sub:
    for x in xs:
        if nondet::branch(): sub::return x
    nondet::reject()
our collect xs = (visit xs).list
our repeat xs = (library xs, library xs)
our nested xs = (each (each xs)).list";
    check(
        source,
        &[
            ("library", ENUMERATE),
            ("visit", ENUMERATE),
            ("collect", COLLECT),
            (
                "repeat",
                "'a -> [nondet] ('b, 'b) where 'a: Fold(item = 'b)",
            ),
            (
                "nested",
                "'a -> list 'b where 'a: Fold(item = 'c), 'c: Fold(item = 'b)",
            ),
        ],
    );
    let script = compile(&format!(
        "{source}\ncollect [3,1,3]\ncollect (1..3)\ncollect []"
    ));
    assert_eq!(
        script.run(&mut Vec::new(), 128).unwrap(),
        ["[3, 1, 3]", "[1, 2, 3]", "[]"]
    );
}

#[test]
fn a_join_cannot_drop_a_receiver_waiting_for_its_item() {
    // Inside the argument, the inner item and ys both feed the
    // outer iteration. Neither one alone determines that receiver.
    let same = "'a -> 'b -> list 'c where 'a: Fold(item = 'd), ('b | 'd): Fold(item = 'c)";
    check(
        "our f xs ys = (each (if nondet::branch(): each xs else: ys)).list",
        &[("f", same)],
    );
    check(
        "our f xs ys = nondet::list:
    my source = if nondet::branch(): each xs else: ys
    each source",
        &[("f", same)],
    );
    // A strict binding outside the handler still runs before it.
    check(
        "our f xs ys =
    my source = if nondet::branch(): each xs else: ys
    (each source).list",
        &[(
            "f",
            "'a -> 'b -> [nondet] list 'c where 'a: Fold(item = 'd), ('b | 'd): Fold(item = 'c)",
        )],
    );
    check(
        "our repeated xs = (each (each xs), each (each xs))",
        &[(
            "repeated",
            "'a -> [nondet] ('b, 'b) where 'a: Fold(item = 'c), 'c: Fold(item = 'b)",
        )],
    );
}

#[test]
fn shared_input_variables_coalesce_fold_requests_before_reopening() {
    let src = "our both b xs ys = (each (if b: xs else: ys), each xs)
our all xs ys = (both true xs ys).list
our pick () = all [1,2] [3,4]
pick()";
    check(
        src,
        &[
            (
                "both",
                "bool -> 'a -> 'b -> [nondet] ('c, 'c) where ('a | 'b): Fold(item = 'c)",
            ),
            (
                "all",
                "'a -> 'b -> list ('c, 'c) where ('a | 'b): Fold(item = 'c)",
            ),
            ("pick", "() -> list (int, int)"),
        ],
    );
    assert_eq!(
        compile(src).run(&mut Vec::new(), 128).unwrap(),
        ["[(1, 1), (1, 2), (2, 1), (2, 2)]"]
    );
    rejects(
        "our both b xs ys = (each (if b: xs else: ys), each xs)
our pick (xs: list int) (ys: list float) = (both true xs ys).list",
    );
    check(
        "our ar b xs ys zs = (each (if b: xs else: ys), each (if b: ys else: zs))",
        &[(
            "ar",
            "bool -> 'a -> 'b -> 'c -> [nondet] ('d, 'd) where ('a | 'b | 'c): Fold(item = 'd)",
        )],
    );
}

#[test]
fn instantiation_selects_the_list_or_range_item_only_when_known() {
    let src = "our all xs = (each xs).list
our again xs = all (all xs)
our ints () = again [2,1]
our bits () = again [true,false]
our first x = again [1,x]
our between n = again (1..<n)
our typed (xs:list int) = all xs
ints()
bits()
first true
between 4
typed [2,3]";
    check(
        src,
        &[
            ("all", COLLECT),
            ("again", COLLECT),
            ("ints", "() -> list int"),
            ("bits", "() -> list bool"),
            ("first", "'a -> list ('a | int)"),
            ("between", "int -> list int"),
            ("typed", "list int -> list int"),
        ],
    );
    assert_eq!(
        compile(src).run(&mut Vec::new(), 128).unwrap(),
        [
            "[2, 1]",
            "[true, false]",
            "[1, true]",
            "[1, 2, 3]",
            "[2, 3]"
        ]
    );
    rejects("our f (xs: list int) = (each xs).list\nour bad (xs: list float) = f xs");
}

#[test]
fn a_caller_branch_and_the_iterators_own_branches_have_different_permissions() {
    use yu_core::effect::infer::Row;
    let src = "our via f = (each (f ())).list
our inside (f: _ -> [nondet] _) = (each (f ())).list
our choose () = if nondet::branch(): [1,2] else: [2,3]
our a () = via choose
our b () = inside choose
our argument (xs:[nondet] _) = (each xs).list
b()";
    check(
        src,
        &[
            (
                "via",
                "(() -> ['e] 'a) -> ['e] list 'b where 'a: Fold(item = 'b)",
            ),
            (
                "inside",
                "(() -> ['e[nondet]] 'a) -> ['e] list 'b where 'a: Fold(item = 'b)",
            ),
            ("choose", "() -> [nondet] array int"),
            ("a", "() -> [nondet] list int"),
            ("b", "() -> list int"),
            (
                "argument",
                "'a [nondet, 'r] -> ['r] list 'b where 'a: Fold(item = 'b)",
            ),
        ],
    );
    let script = compile(src);
    assert_eq!(script.run(&mut Vec::new(), 128).unwrap(), ["[1, 2, 2, 3]"]);
    let schemes = script.schemes();
    let row = schemes[2]
        .1
        .activate(&[], &[Row::new()])
        .unwrap()
        .steps
        .remove(0);
    assert_eq!(row.len(), 1);
    let mut outer = row.iter().next().unwrap().clone();
    outer.weight = vec![-1, 1];
    let both = row.iter().cloned().chain([outer.clone()]).collect::<Row>();
    let kept = Row::from([outer]);
    for (i, expect) in [(0, &both), (1, &kept)] {
        let activation = schemes[i]
            .1
            .activate(std::slice::from_ref(&both), &[Row::new()])
            .unwrap();
        assert_eq!(&activation.steps[0], expect);
    }
    let activation = schemes[5].1.activate(&[], &[both]).unwrap();
    assert_eq!(activation.steps, [kept]);
}

#[test]
fn return_and_fallthrough_contribute_independent_lower_bounds() {
    let src = "our choose x = sub:
    if x: return 1
    false
our nested x = sub:
    my y = sub: return x
    return y
choose true
choose false
nested true";
    check(
        src,
        &[("choose", "bool -> int | bool"), ("nested", "'a -> 'a")],
    );
    assert_eq!(
        compile(src).run(&mut Vec::new(), 128).unwrap(),
        ["1", "false", "true"]
    );
    rejects("our bad x: int = sub:\n    if x: return 1\n    false");
}

fn rejects(source: &str) {
    let err = Prelude::standard()
        .unwrap()
        .compile_script(source.into())
        .err()
        .unwrap();
    assert_eq!(err.cause, Cause::InconsistentTypes);
}
