#![cfg(feature = "syntax")]
//! ScriptTail.parallel, including back edges reached only after resuming.
use yu_core::effect::nominal::syntax::{Prelude, script::Script};

fn compile(src: &str) -> Script {
    Prelude::standard()
        .unwrap()
        .compile_script(src.into())
        .unwrap_or_else(|e| panic!("{src}: {e:?}"))
}

fn roots(src: &str) -> Vec<String> {
    compile(src).run(&mut Vec::new(), 16).unwrap()
}

#[test]
fn swap_arguments_before_rebinding() {
    let src = |n| format!("my swap n x y = if n==0: x else: swap (n-1) y x\nswap {n} 3 4");
    assert_eq!(roots(&src(10001)), ["4"]);
    assert_eq!(roots(&src(10000)), ["3"]);
    assert_eq!(
        compile(&src(1)).control_words(),
        compile(&src(10001)).control_words()
    );
}

#[test]
fn recursive_generator_is_lazy_and_keeps_its_current_argument() {
    let (handler, _) = include_str!("../../../examples/playground/msplit.yu")
        .split_once("my digit")
        .unwrap();
    let src = format!(
        "{handler}
my naturals n () = if search::pick(): n else: naturals (n+1) ()
my first=msplit(naturals 41 ())
my second=case first:
    :none -> :none
    :some (_,rest) -> msplit(rest())
case first:
    :none -> []
    :some (x,_) -> [x]
case second:
    :none -> []
    :some (x,_) -> [x]"
    );
    assert_eq!(roots(&src), ["[41]", "[42]"]);
}

#[test]
fn spelling_a_parameter_like_the_function_does_not_create_a_loop() {
    assert_eq!(
        roots(
            r"my apply apply = apply 41
apply (\x -> x+1)"
        ),
        ["42"]
    );
}
