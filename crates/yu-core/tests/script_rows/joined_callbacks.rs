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
