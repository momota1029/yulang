//! DispatchRegisters. Even when the payload was supplied as an
//! integer, lookup uses the whole solved type at the consuming port.
use super::*;

const GENERIC: &str = "impl F rat {type v=int; type e=[]; our x.f=58}
struct cell 't {a:'t,b:'t}
struct leaf 't {x:'t}
impl F (leaf 't) where F('t,v='v,e='e):
    type v='v
    type e='e
    our y.f=y.x.f";

fn evaluate(program: &str, row: &str, number: &str) {
    let src = format!("{EFFECT}\n{GENERIC}\n{program}\ncatch read (): ask::get(),_ -> 42");
    check(&src, &[("read", &format!("() -> {row}int"))]);
    assert_eq!(
        compile(&src).run(&mut Vec::new(), 64).unwrap(),
        [number],
        "{src}"
    );
}

#[test]
fn unknown_registers_and_dictionary_frames_preserve_the_selected_key() {
    for (other, row, n) in [("1.0", "", "99"), ("1/2", "", "58"), ("1", "[ask] ", "42")] {
        evaluate(
            &format!("my get {{a={other}}}=a+a\nour read ()=(get {{a:1,}}).f"),
            row,
            n,
        );
        for input in [
            "(get {a:1,})".into(),
            format!("((cell {{a:(1,true),b:({other},true)}}).a.0)"),
        ] {
            for expr in [
                format!("(leaf {{x:{input}}}).f"),
                format!("{{my $x={input}; $x.f}}"),
            ] {
                evaluate(
                    &format!("my get {{a={other}}}=a\nour read ()={expr}"),
                    row,
                    n,
                );
            }
        }
    }
}

#[test]
fn copied_slots_convert_the_current_payload_at_the_use() {
    for (expr, expected) in [
        ("(twice {a:1,}).f", "2.0"),
        ("(leaf {x:(get {a:1,})}).f", "1.0"),
        ("{my $x=get {a:1,}; &x=7; $x.f}", "7.0"),
    ] {
        let effect = EFFECT.replace(
            "type v=int; type e=[]; our x.f=99",
            "type v=float; type e=[]; our x.f=x",
        );
        let src = format!(
            "{effect}\n{GENERIC}\nmy get {{a=1.0}}=a\nmy twice {{a=1.0}}=a+a\nour read ()={expr}\nread ()"
        );
        check(&src, &[("read", "() -> float")]);
        assert_eq!(
            compile(&src).run(&mut Vec::new(), 64).unwrap(),
            [expected],
            "{src}"
        );
    }
}

#[test]
fn the_initial_argument_and_back_edge_use_one_formal_key() {
    for (delta, n) in [("1.0", "99"), ("1/1", "58")] {
        for i in [0, 2] {
            evaluate(
                &format!("my go n=if n==0:n.f else: go ((n-2)+{delta})\nour read ()=go {i}"),
                "",
                n,
            );
            // A different, integer result still selects the int dictionary.
            evaluate(
                &format!("my go n=if n==0:1 else: go ((n-2)+{delta})\nour read ()=(go {i}).f"),
                "[ask] ",
                "42",
            );
        }
    }
}

#[test]
fn a_closed_call_uses_the_fixed_receiver_or_fixed_key_at_the_consumer() {
    let declarations = "impl F bool {type v=int; type e=[]; our x.f=101}
impl F str {type v=int; type e=[]; our x.f=102}
role Pick 'a 'k:
    type v
    type e
    our a.pick: 'k -> [e] v
struct c {n:int} with:
    impl Pick int:
        type v=int
        type e=[ask]
        our p.pick _=ask::get()
    impl Pick float:
        type v=int
        type e=[]
        our p.pick _=99";
    for (result, step, row, n) in [
        ("n", "1", "[ask] ", "42"),
        ("n", "1.0", "", "99"),
        ("true", "1", "", "101"),
        ("\"z\"", "1", "", "102"),
    ] {
        let go = format!("{declarations}\nmy go n = if n==0:{result} else: go ((n-2)+{step})");
        for i in [0, 2] {
            evaluate(&format!("{go}\nour read ()=(go {i}).f"), row, n);
            if result == "n" {
                evaluate(
                    &format!("{go}\nour read ()=(c {{n:0}}).pick (go {i})"),
                    row,
                    n,
                );
            }
        }
    }
}

#[test]
fn recursive_arithmetic_does_not_turn_an_open_upper_bound_into_int() {
    for cap in ["int", "rat", "float"] {
        for effect in ["[]", "[ask]"] {
            let program = format!(
                "impl F bool {{type v=int; type e=[]; our x.f=1}}
my go n = if n==0:n else: go ((n-2)+1)
struct w 't {{x:'t}}
impl F (w 't) where F('t,v={cap}):
    type v=int
    type e={effect}
    our p.f=(go p.x.f).f
our read ()=(w {{x:true}}).f"
            );
            if cap == "int" && effect == "[ask]" {
                evaluate(&program, "[ask] ", "42");
            } else {
                assert_eq!(
                    reject(format!(
                        "{EFFECT}\n{GENERIC}\n{program}\ncatch read (): ask::get(),_ -> 42"
                    )),
                    Cause::InconsistentTypes,
                    "{program}"
                );
            }
        }
    }
}

#[test]
fn a_case_or_list_projection_still_uses_its_own_demand() {
    let f = "impl F bool {type v=int; type e=[]; our x.f=1}";
    for expr in [
        "(case true.f: x -> x)",
        "[true.f][0]",
        "[true.f,1][0]",
        "(case [true.f]: [a,..] -> a, [] -> 1)",
    ] {
        evaluate(&format!("{f}\nour read ()=({expr}).f"), "[ask] ", "42");
    }
}
