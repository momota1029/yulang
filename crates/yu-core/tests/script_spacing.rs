#![cfg(feature = "syntax")]
//! §1.5 and §3.3. Spacing groups operators before numeric binding powers.
use yu_core::effect::nominal::syntax::{Cause, Prelude};

fn run(src: &str) -> Vec<String> {
    let script = Prelude::standard()
        .unwrap()
        .compile_script(src.into())
        .unwrap_or_else(|e| panic!("{src}: {e:?}"));
    script.run(&mut Vec::new(), 256).unwrap()
}

#[test]
fn adjacent_infix_beats_a_separated_operator_on_either_side() {
    assert_eq!(
        run("1+2 * 3+4\n1+2*3+4\n1 + 2 * 3 + 4\n1+ 2 * 3\n1 +2 * 3"),
        ["21", "11", "11", "7", "7"]
    );
    assert_eq!(
        run("1/*gap*/+2 * 3\n1+/*gap*/2 * 3\n1+2 *\n    3+4"),
        ["7", "7", "21"]
    );
    assert_eq!(run("10-3-1\n10 - 3-1\n10 - 3 - 1"), ["6", "8", "6"]);
}

#[test]
fn a_separated_prefix_admits_a_tight_comparison() {
    assert_eq!(
        run("not 1==2\nnot 2==2\nif not 1==2: 7 else: 8"),
        ["true", "false", "7"]
    );
    for src in ["not 1 == 2", "not(1)==2"] {
        let diagnostic = Prelude::standard()
            .unwrap()
            .compile_script(src.into())
            .err()
            .unwrap();
        assert_eq!(diagnostic.cause, Cause::InconsistentTypes, "{src}");
    }
}

#[test]
fn arguments_are_independent_of_the_enclosing_operator() {
    assert_eq!(
        run("my f x = x * 10\n2 + f 1+2\n2 + f 1 + 2\n2 + f(1+2)"),
        ["32", "14", "32"]
    );
}

#[test]
fn a_separated_sign_negates_the_whole_adjacent_expression() {
    assert_eq!(
        run("- 1+2; -1+2; - 1 + 2; -(1 + 2); - 1.5+2.0"),
        ["-3", "1", "1", "-3", "-3.5"]
    );
    assert_eq!(run("my neg x = -x\nneg 2\nneg 0.25"), ["-2", "-0.25"]);
}
