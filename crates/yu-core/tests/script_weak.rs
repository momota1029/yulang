#![cfg(feature = "syntax")]
//! §4.7. A common type may be a union. Rejection needs a conflicting use.
use yu_core::effect::nominal::syntax::{Cause, Diagnostic, Prelude, script::Script};
use yu_core::recursive::branch::Error;

const COMPUTED: &str = "my id2 = (\\f -> f) (\\x -> x)\n";

fn compile(src: &str) -> Result<Script, Diagnostic> {
    Prelude::standard().unwrap().compile_script(src.into())
}

fn run(src: &str) -> Vec<String> {
    compile(src)
        .unwrap_or_else(|e| panic!("{src}: {e:?}"))
        .run(&mut Vec::new(), 100)
        .unwrap()
}

fn conflict(src: &str) {
    assert_eq!(
        compile(src).err().unwrap().cause,
        Cause::Branch(Error::Inconsistent),
        "{src}"
    );
}

#[test]
fn generalization_depends_on_the_rhs_and_survives_aliases() {
    let body = "if id2 true: (id2 1) + 1 else: 0";
    for value in [
        "my id2 = \\x -> x\n",
        "my id2 = ((\\x -> x))\n",
        "my f x=x\nmy id2=f\n",
    ] {
        assert_eq!(run(&format!("{value}{body}")), ["2"]);
    }
    conflict(&format!("{COMPUTED}{body}"));
    for body in [
        "my g=id2\nif g true: id2 1 + 1 else: 0",
        "my f a = id2 a\nif f true: f 1 + 1 else: 0",
        "my f g a = g a\nif f id2 true: f id2 1 + 1 else: 0",
        "my n:int = id2 4\nmy b:bool = id2 true\nn",
        "my b:bool = id2 true\nmy n:int = id2 4\nn",
    ] {
        conflict(&format!("{COMPUTED}{body}"));
    }
}

#[test]
fn compatible_bounds_do_not_force_equal_runtime_tags() {
    for (body, expected) in [
        ("id2 true\nid2 1", vec!["true", "1"]),
        ("my n:float=id2 1\nmy b:float=id2 1.5\nn+b", vec!["2.5"]),
        ("my n=1\nmy a=id2 n\nmy b=id2 true\nn+1", vec!["2"]),
        ("id2 (id2 2) + 1", vec!["3"]),
        (
            "my $a=0\nmy x=id2 ({&a=1;2})\nmy y=id2 ({&a=3;4})\n($a,x+y)",
            vec!["(3, 6)"],
        ),
    ] {
        assert_eq!(run(&format!("{COMPUTED}{body}")), expected);
    }
}

#[test]
fn partial_results_share_later_arguments_but_separate_allocations_do_not() {
    conflict(
        "my keep x y z=z\nmy p=keep 1\nmy a=p true\nmy b=p false\nif a true: b 42 + 1 else: 0",
    );
    assert_eq!(run("my pick x y=x\nmy p=pick 1\np true + p \"a\""), ["2"]);
    assert_eq!(
        run(&format!(
            "{COMPUTED}my f=(\\g -> g) (\\x -> x)\nif id2 true: f 1 + 1 else: 0"
        )),
        ["2"]
    );
}

#[test]
fn product_projections_link_by_position_and_field_name() {
    conflict(&format!(
        "{COMPUTED}my (a,b)=id2 (true,1)\nmy (c,d)=id2 (2,false)\nif a: c+1 else: 0"
    ));
    conflict(&format!(
        "{COMPUTED}my a=id2 {{x:true,y:1}}\nmy b=id2 {{y:false,x:2}}\nif a.x: b.x+1 else: 0"
    ));
    assert_eq!(
        run(&format!(
            "{COMPUTED}my a=id2 {{x:true,y:1}}\nmy b=id2 {{y:40,x:false}}\nif a.x: b.y+2 else: 0"
        )),
        ["42"]
    );
    assert_eq!(
        run(&format!(
            "{COMPUTED}my (a,b)=id2 (true,1)\nmy (c,d)=id2 (false,40)\nif a: d+2 else: 0"
        )),
        ["42"]
    );
}

#[test]
fn a_partially_applied_handler_keeps_one_weak_result_and_argument() {
    let head = "act ask:\n    our get: () -> int\nmy h(n: int, x: [ask] _) = catch x: ask::get(), k -> k n\n";
    assert_eq!(
        run(&format!("{head}if h 1 true: h 1 41 + 1 else: 0")),
        ["42"]
    );
    assert_eq!(
        run(&format!("{head}my p = h 1\np true\n41 | p")),
        ["true", "41"]
    );
    conflict(&format!(
        "{head}my p = h 1\nmy q = p\nif p true: (41 | q) + 1 else: 0"
    ));
}
