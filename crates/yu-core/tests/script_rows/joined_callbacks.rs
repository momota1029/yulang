//! §5.4–5.5c. A computation argument can still be pending when
//! its partial application is stored in a record or a default.
use super::*;

#[test]
fn projection_preserves_an_opened_computation_permission() {
    let defs = "act ask:
    our get: () -> int
my choose x (a: [ask] _) = a
our hold x = {run:(choose x),}
our move b x = if b: hold x else: ({})
our copy x = {..(hold x), extra:2}";
    check(
        defs,
        &[
            ("hold", "any -> {run: 'a ['r[ask]] -> ['r] 'a}"),
            ("move", "bool -> any -> {}"),
            ("copy", "any -> {extra: int, run: 'a ['r[ask]] -> ['r] 'a}"),
        ],
    );
    check(
        &defs.replace("[ask]", "[_]"),
        &[
            ("hold", "any -> {run: 'a ['r[_]] -> ['r] 'a}"),
            ("move", "bool -> any -> {}"),
            ("copy", "any -> {extra: int, run: 'a ['r[_]] -> ['r] 'a}"),
        ],
    );
}

#[test]
fn select_the_callback_before_forcing_its_argument() {
    let defs = "act ask:
    our get: () -> int
my one x (v: [ask] _) = 1
my two x (v: [ask] _) = 2
my make b = if b: ({run:(one 0),}) else: ({})
my read {run=(two 0)} = run (ask::get())
our both b = read (make b)";
    let calls = "
catch (both true): ask::get(), k -> 77
catch (both false): ask::get(), k -> 77";
    // An unknown callback in 'read' can be strict, so the inferred row
    // must still allow the request even when both concrete functions skip it.
    check(defs, &[("both", "bool -> [ask] int")]);
    for call in ["run (ask::get())", "run(ask::get())", "ask::get() | run"] {
        let body = defs.replace("run (ask::get())", call);
        for (source, expected) in [
            (body.clone(), ["1", "2"]),
            (body.replace("(v: [ask] _) = 2", "v = 2"), ["1", "77"]),
            (body.replace("(v: [ask] _) = 1", "v = 1"), ["77", "2"]),
            (body.replace("= 2\n", "= v\n"), ["1", "77"]),
        ] {
            let src = source + calls;
            assert_eq!(
                compile(&src).run(&mut Vec::new(), 128).unwrap(),
                expected,
                "{src}"
            );
        }
    }
}
