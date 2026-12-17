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
