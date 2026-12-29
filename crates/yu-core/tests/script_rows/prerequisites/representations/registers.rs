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
                let cause = if cap == "int" {
                    Cause::UndeclaredEffect("ask".into())
                } else {
                    Cause::InconsistentTypes
                };
                assert_eq!(
                    reject(format!(
                        "{EFFECT}\n{GENERIC}\n{program}\ncatch read (): ask::get(),_ -> 42"
                    )),
                    cause,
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

fn total(helper: &str, step: &str, xs: &str, start: &str) -> String {
    format!(
        "{helper}
my rep(n, xs, acc) = if n == 0: acc else: rep(n-1, xs, {step})
rep(3, {xs}, {start})"
    )
}

#[test]
fn a_back_edge_accepts_payloads_whose_tag_was_lost_in_a_projection() {
    let tuple = "my p (x,y) = y";
    let list = "my p xs = case xs:
    [] -> 1
    [y, ..ys] -> y * p ys";
    let record = "my p r = r.a";
    for (helper, wrap) in [(tuple, "(1,{})"), (list, "[1,{}]"), (record, "{a:{},b:1}")] {
        for (value, start, expected) in [
            // No wider key exists, so the entry supplies the only one.
            ("2", "0", "6"),
            // The entry is already converted, the back edge is not.
            ("2", "0.5", "6.5"),
            ("2.5", "0.0", "7.5"),
            ("2", "1/3", "19/3"),
            // The key is wider than the literal at the entry.
            ("2.5", "0", "7.5"),
        ] {
            let xs = wrap.replace("{}", value);
            for step in ["acc + p xs", "p xs + acc"] {
                let src = total(helper, step, &xs, start);
                assert_eq!(
                    compile(&src).run(&mut Vec::new(), 64).unwrap(),
                    [expected],
                    "{src}"
                );
            }
        }
    }
    // Another member of the recursive group can own the frame.
    let src = "my p (x,y) = y
my f(n, xs, acc) = if n == 0: acc else: g(n-1, xs, acc + p xs)
my g(n, xs, acc) = if n == 0: acc else: f(n-1, xs, acc + p xs)
f(3, (1,2), 0)";
    assert_eq!(compile(src).run(&mut Vec::new(), 64).unwrap(), ["6"]);
}

#[test]
fn a_reused_frame_neither_converts_a_payload_nor_hides_a_mismatch() {
    // A float key is enough to dispatch. Showing the payload is not a use.
    for (n, expected) in [(0, "0.5"), (1, "2")] {
        let src = format!(
            "my last(n, y, acc) = if n == 0: acc
else if acc < 0.0: acc
else: last(n-1, y, y)
last({n}, 2, 0.5)"
        );
        assert_eq!(
            compile(&src).run(&mut Vec::new(), 64).unwrap(),
            [expected],
            "{src}"
        );
    }
    for (value, start) in [("\"a\"", "0"), ("true", "0"), ("\"a\"", "0.5")] {
        assert_eq!(
            reject(total(
                "my p (x,y) = y",
                "acc + p xs",
                &format!("(1,{value})"),
                start
            )),
            Cause::InconsistentTypes,
        );
    }
}

const INPUT: &str = "role Input 'a:
    our a.src: int
impl Input str:
    our a.src = 7";

#[test]
fn a_reopened_role_uses_the_solved_list_element_type() {
    let src = format!("{INPUT}\nmy names = [\"keys\",\"tines\"]\nmy f x = x.src\nsay: f names[0]");
    let mut out = Vec::new();
    compile(&src).run(&mut out, 64).unwrap();
    assert_eq!(out, b"7\n");
}

#[test]
fn reading_a_literal_keeps_its_common_key_but_does_not_narrow_any() {
    let head = format!(
        "{INPUT}
impl Input int {{our x.src=8}}
impl Input float {{our x.src=9}}
my f x=x.src"
    );
    let src = format!(
        r#"{head}
my a=["a","b"]
my b:list str=["x","y"]
my choose i=if i == 1: "a" else: a[i]
(f (choose 0), f b[1], f [1,2.0][0])"#
    );
    assert_eq!(
        compile(&src).run(&mut Vec::new(), 64).unwrap(),
        ["(7, 7, 9)"]
    );
    for input in [r#"xs:list any=["a","b"]"#, r#"xs=["a",1]"#] {
        let bad = format!("{head}\nmy {input}\nf xs[0]");
        assert!(
            Prelude::standard()
                .unwrap()
                .compile_script(bad.clone().into())
                .is_err(),
            "{bad}"
        );
    }
}

#[test]
fn each_use_of_a_generic_method_keeps_its_own_receiver_key() {
    let src = format!(
        "{INPUT}
impl Input int {{our x.src=8}}
impl Input bool {{our x.src=9}}
my nums=[1,2]
my flags=[true,false]
my names:list str=[\"keys\",\"tines\"]
our f x=x.src
my forward x=f x
my call fn x=fn x
my alias=f
(f names[0], f nums[0], f flags[1], forward names[1], call f flags[0], alias nums[0])"
    );
    check(&src, &[("f", "'a -> int where 'a: Input")]);
    assert_eq!(
        compile(&src).run(&mut Vec::new(), 64).unwrap(),
        ["(7, 8, 9, 7, 9, 8)"]
    );
}

#[test]
fn an_implicit_index_keeps_the_roles_of_its_associated_value() {
    let src = format!(
        "{INPUT}
impl Input int {{our x.src=8}}
impl Input bool {{our x.src=9}}
my f x=x.src
my pick ys = f ys[0]
my at ys i = ys[i]
my via ys = (at ys 0).src
my call g ys = g ys
my names=[\"keys\",\"tines\"]
(pick names, pick [1], via [true], via names, call pick [false], ([[2]].map pick)[0])"
    );
    assert_eq!(
        compile(&src).run(&mut Vec::new(), 64).unwrap(),
        ["(7, 8, 9, 7, 9, 8)"]
    );

    let bad = format!("{INPUT}\nmy f x=x.src\nmy pick xs=f xs[0]\npick [1.0]");
    let err = Prelude::standard()
        .unwrap()
        .compile_script(bad.into())
        .err()
        .unwrap();
    assert!(
        matches!(err.cause, Cause::MissingImpl { method, receiver } if method == "src" && receiver == "float")
    );
}

#[test]
fn a_shared_index_keeps_all_field_demands_on_one_item() {
    let src = format!(
        "use std::list::*
{INPUT}
impl Input int {{our x.src=8}}
my f x=x.src
our pick ys i=(f ys[i].a,ys[i].b)
my xs=[{{a:\"k\",b:42}}]
(pick xs 0, pick [{{a:1,b:true,c:2}}] 0)"
    );
    check(
        &src,
        &[(
            "pick",
            "'a -> 'b -> (int, 'c) where 'd: Input, 'a: Index('b, value = ({a: 'd} & {b: 'c}))",
        )],
    );
    assert_eq!(
        compile(&src).run(&mut Vec::new(), 64).unwrap(),
        ["((7, 42), (8, true))"]
    );
    for row in ["a:1,", "b:true,", "a:false,b:1"] {
        let bad = src.replace("a:1,b:true,c:2", row);
        assert!(
            Prelude::standard()
                .unwrap()
                .compile_script(bad.clone().into())
                .is_err(),
            "{bad}"
        );
    }
}

#[test]
fn a_forwarded_index_demand_reaches_a_mapped_record_after_replacement() {
    let prelude = Prelude::standard().unwrap();
    for (value, read, wrong) in [
        (r#""k""#, "ps[0].a", "1"),
        (r#"["k"]"#, "ps[0].a[0]", "[false]"),
    ] {
        let src = format!(
            "{INPUT}
my f x=x.src
my id x=x
my pick ps=f {read}
my $xs=[{{a:{value},b:1}}].map id
&xs[0]={{a:{value},b:2}}
pick $xs"
        );
        assert_eq!(compile(&src).run(&mut Vec::new(), 64).unwrap(), ["()", "7"]);
        for replace in [format!("{{a:{wrong},b:2}}"), "{b:2,}".into()] {
            let bad = src.replace(&format!("{{a:{value},b:2}}"), &replace);
            assert!(
                prelude.compile_script(bad.as_str().into()).is_err(),
                "{bad}"
            );
        }
    }
}

#[test]
fn mutable_list_items_keep_their_keys_through_aliases_and_patterns() {
    let src = format!(
        r#"{INPUT}
my f x=x.src
my id x=x
my $names=id ["k"]
my &alias = &names
my $pairs = []
&pairs=[{{a:["k"],b:1}}]
my pick ys = case ys: [p,.._] -> f p.a[0], _ -> 0
(f $alias[0], pick $pairs, ($alias.map f)[0])"#
    );
    assert_eq!(
        compile(&src).run(&mut Vec::new(), 64).unwrap(),
        ["()", "(7, 7, 7)"]
    );
}

#[test]
fn dispatch_on_a_mutable_element_sees_operators_and_loop_writes() {
    let methods = "role Input 'a:
    our a.src: int
impl Input int {our x.src=8}
impl Input bool {our x.src=9}
impl Input rat {our x.src=10}
impl Input float {our x.src=11}
my f x=x.src";
    let src = format!(
        "{methods}
my $xs = [1]
my got = f $xs[0]
for i in 0..<1: &xs[i]=1.5
my $ys=[1,1/2]
(got,f $xs[0],f $ys[0])"
    );
    assert_eq!(
        compile(&src).run(&mut Vec::new(), 64).unwrap(),
        ["()", "(11, 11, 10)"]
    );

    let prelude = Prelude::standard().unwrap();
    for body in [
        "my $xs:list any=[1]\nf $xs[0]",
        "my $xs=[1]\nmy ys:list any = $xs\nf $xs[0]",
        "my $xs=[1]\nmy got=f $xs[0]\n&xs[0]=false\ngot",
    ] {
        let bad = format!("{methods}\n{body}");
        assert!(
            prelude.compile_script(bad.as_str().into()).is_err(),
            "{bad}"
        );
    }
}

#[test]
fn dispatch_on_a_mutable_list_uses_the_invariant_element() {
    let methods = "role Read 'a:
    our a.read: int
impl Read (list str) {our xs.read=7}
impl Read (list int) {our xs.read=8}
impl Read (list rat) {our xs.read=10}
my f x=x.read";
    let src = format!(
        r#"{methods}
my $xs=[]
&xs=["k"]
my $ys=[1]
my before=f $ys
&ys[0]=1/2
(f $xs,before,f $ys)"#
    );
    assert_eq!(
        compile(&src).run(&mut Vec::new(), 64).unwrap(),
        ["()", "()", "(7, 10, 10)"]
    );
    let bad = format!("{methods}\nmy $xs:list any=[1]\nf $xs");
    assert!(
        Prelude::standard()
            .unwrap()
            .compile_script(bad.into())
            .is_err()
    );
}

#[test]
fn a_reopened_keyed_method_selects_on_its_argument() {
    let src = "role Pick 'a 'k:
    type v
    our a.pick: 'k -> v
struct c {n:int} with:
    impl Pick int:
        type v=int
        our p.pick x=x+p.n
    impl Pick str:
        type v=int
        our p.pick _=9
my xs=[\"a\",\"b\"]
my nums=[1,2]
my obj=c {n:3}
our f o x=o.pick x
my g x=obj.pick x
(f obj xs[0], f obj nums[1], g xs[1], g nums[0])";
    check(src, &[("f", "'a -> 'b -> 'c where 'a: Pick('b, v = 'c)")]);
    assert_eq!(
        compile(src).run(&mut Vec::new(), 64).unwrap(),
        ["(9, 5, 9, 4)"]
    );
}

#[test]
fn fixed_and_forwarded_slots_share_the_original_numbering() {
    let src = format!(
        "{INPUT}
impl Input int {{our x.src=8}}
impl Input bool {{our x.src=9}}
my duo x y=(x.src,y.src)
my with_name y=duo [\"keys\"][0] y
(with_name [1][0],with_name [true][0])"
    );
    assert_eq!(
        compile(&src).run(&mut Vec::new(), 64).unwrap(),
        ["((7, 8), (7, 9))"]
    );
    let bad = format!("{INPUT}\nmy f x=x.src\n(f [\"keys\"][0],f [1.0][0])");
    assert!(
        matches!(Prelude::standard().unwrap().compile_script(bad.into()).err().unwrap().cause, Cause::MissingImpl { method, receiver } if method == "src" && receiver == "float")
    );
}
