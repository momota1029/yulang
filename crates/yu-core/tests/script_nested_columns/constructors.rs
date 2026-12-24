//! Nominal tests in the list matrix share the length guard, argument
//! layout and the scope of the selected alternative with ordinary arms.
use super::*;
use yu_core::effect::nominal::syntax::Cause;

fn output(source: &str) -> String {
    let mut out = Vec::new();
    compile(source).run(&mut out, 100).unwrap();
    String::from_utf8(out).unwrap()
}

#[test]
fn list_elements_are_matched_as_constructors_at_run_time() {
    let source = r#"my values = ["","1","2"].map: \s -> s.to_int
case values:
    [nil,just a,just b] -> say: (a,b)
    _ -> say 0
case [just 4,just 3,nil]:
    [opt::just a,..middle,opt::nil] -> say: (a,middle)
    _ -> say 1
case [just (just "abc"),just nil,nil]:
    [just (just x),just nil,nil] -> say x
    _ -> say 2"#;
    assert_eq!(output(source), "(1, 2)\n(4, [just 3])\nabc\n");
}

#[test]
fn aliases_bind_the_selected_constructor_as_well_as_its_argument() {
    let source = r#"case [nil,just 7]:
    [nil as x,(just n) as item] -> say: (x,n,item)
    _ -> say 0
case [just 4]:
    [just n as x] -> say: (n,x)
    _ -> say 0"#;
    assert_eq!(output(source), "(nil, 7, just 7)\n(4, just 4)\n");
}

#[test]
fn constructor_partitions_cover_the_same_positions_only() {
    let source = r#"my head xs = case xs:
    [] -> -1
    [nil,..] -> 0
    [just n,..] -> n
my tail xs = case xs:
    [] -> 1
    [..,nil] -> 2
    [..,just true] -> 3
    [..,just false] -> 4
say: (head [],head [nil],head [just 2,nil])
say: (tail [],tail [just true,nil],tail [nil,just false],tail [just true])"#;
    assert_eq!(output(source), "(-1, 0, 2)\n(1, 2, 4, 3)\n");
}

#[test]
fn short_circuiting_guards_do_not_force_missed_payloads_or_retry_a_choice() {
    let source = r#"case [nil,nil]:
    [just x,..] if {say 9; true} -> say x
    _ -> say 0
case [just (1,2)]:
    [just (x,_)] | [just (_,x)] if {say x; x == 2} -> say 9
    _ -> say 0
case [nil,just 7]:
    [just x,nil] | [nil,just x] -> say x
    _ -> say 9"#;
    assert_eq!(output(source), "0\n1\n0\n7\n");
}

#[test]
fn optional_list_patterns_distinguish_empty_present_and_missing() {
    let source = r#"my value xs = case xs:
    [] -> 0
    [nil,..] -> 1
    [just [],..] -> 2
    [just [x,..],..] -> x
say: (value [],value [nil],value [just []],value [just [17]])
say: (value ([] + []),value ([nil] + [nil]))
case [just [1,2],just [],nil]:
    [just [n,..tail],just [],nil] -> say: (n,tail)
    _ -> say 0"#;
    assert_eq!(output(source), "(0, 1, 2, 17)\n(0, 1)\n(1, [2])\n");
}

#[test]
fn no_witness_is_taken_from_a_guard_another_width_or_a_different_position() {
    let lib = Prelude::standard().unwrap();
    for arms in [
        "[] -> 0, [nil,..] -> 1",
        "[] -> 0, [nil,..] -> 1, [just 1,..] -> 2",
        "[] -> 0, [nil,..] -> 1, [just x,..] if true -> x",
        "[] -> 0, [nil,..] -> 1, [..,just x] -> x",
        "[] -> 0, [nil,..] -> 1, [just x,_,..] -> x",
        "[] -> 0, [nil,..] -> 1, [just [],..] -> 2",
    ] {
        let src = format!("our f xs = case xs: {arms}");
        for issue in [
            lib.inspect_script(src.as_str().into()).err(),
            lib.compile_script(src.as_str().into()).err(),
        ] {
            assert_eq!(
                issue.unwrap_or_else(|| panic!("{src}")).cause,
                Cause::NonExhaustiveCase,
                "{src}"
            );
        }
    }
}

#[test]
fn projected_pattern_errors_precede_optimization_of_an_empty_input() {
    let lib = Prelude::standard().unwrap();
    for (pattern, cause) in [
        ("[just x] | [nil]", Cause::AlternativeBindings),
        ("[just x,just x]", Cause::Duplicate("x".into())),
        ("[opt::nil x]", Cause::Arity),
    ] {
        let src = format!("case []: {pattern} -> 1, _ -> 0");
        assert_eq!(
            lib.compile_script(src.as_str().into())
                .err()
                .unwrap_or_else(|| panic!("{src}"))
                .cause,
            cause,
            "{src}"
        );
    }
}
