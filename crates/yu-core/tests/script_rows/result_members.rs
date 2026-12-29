//! §6.1 and §6.3. The result carries the role key. Each ordinary call
//! contributes its own argument and effect constraints.
use super::*;

fn output(src: &str) -> String {
    let mut bytes = Vec::new();
    compile(src).run(&mut bytes, 512).unwrap();
    String::from_utf8(bytes).unwrap()
}

fn rejected(src: &str) -> Cause {
    Prelude::standard()
        .unwrap()
        .compile_script(src.into())
        .err()
        .unwrap_or_else(|| panic!("accepted {src}"))
        .cause
}

// The same companion has two possible result types. Only the use differs.
fn with_zeros(body: &str) -> String {
    format!(
        r#"role Zero 'a:
    our zero: () -> 'a
impl Zero int:
    our zero () = 0
impl Zero str:
    our zero () = "s"
{body}"#
    )
}

#[test]
fn zero_make_and_companion_imports() {
    let zero = &with_zeros(
        r#"my n:int = Zero::zero ()
my s:str = Zero::zero ()
say n
say s"#,
    );
    assert_eq!(output(zero), "0\ns\n");
    let simple = r#"role Make 'a:
    our make: int -> 'a
impl Make int:
    our make x = x + 1
use Make::make
my z:int = make 41
say z"#;
    assert_eq!(output(simple), "42\n");
    assert_eq!(
        output(&simple.replace("use Make::make", "use Make::*")),
        "42\n"
    );
    assert_eq!(
        output(
            &simple
                .replace("use Make::make", "use Make::make as build")
                .replace("= make 41", "= build 41")
        ),
        "42\n"
    );
    assert_eq!(
        output(
            r#"role Doc 'r:
    our text: str -> 'r
    our section: str -> 'r -> 'r
    our rule: () -> 'r
impl Doc str:
    our text s = s
    our section s x = s + x
    our rule () = "-"
my out:str = Doc::section "x" (Doc::rule ())
say out"#
        ),
        "x-\n"
    );
    assert_eq!(
        output(
            r#"struct box { value:int }
role Make 'a:
    our make: int -> 'a
impl Make box:
    our make x = box {value:x}
my b:box = Make::make 41
say b.value"#
        ),
        "41\n"
    );
    assert_eq!(
        output(
            r#"role Make 'a:
    our make: () -> 'a
impl Make (list 'b):
    our make () = []
my xs:list str = Make::make ()
say xs"#
        ),
        "[]\n"
    );
}

#[test]
fn applied_result_recovers_all_leading_arguments() {
    let pairs = r#"struct pair 'a 'b {left:'a,right:'b}
role Lift 'f:
    our lift: 'a -> 'f 'a
impl Lift (pair str):
    our lift x = pair {left:"tag",right:x}
impl Lift (pair int):
    our lift x = pair {left:9,right:x}
my a:pair str int = Lift::lift 1
my b:pair int str = Lift::lift "t"
say a.left
say a.right
say b.left
say b.right"#;
    assert_eq!(output(pairs), "tag\n1\n9\nt\n");
    assert_eq!(
        output(
            r#"role Lift 'f:
    our lift: 'a -> 'f 'a
impl Lift list:
    our lift x = [x]
my xs:list int = Lift::lift 1
say xs"#
        ),
        "[1]\n"
    );
    rejected(&pairs.replace("pair str int", "pair bool int"));
    rejected(&pairs.replace("right:x", "right:true"));
    rejected(
        r#"role Lift 'f:
    our lift: 'a -> 'f 'a
impl Lift list:
    our lift x = [x]
my xs:list int = Lift::lift true
say xs"#,
    );
    rejected(
        r#"role Lift 'f:
    our lift: 'a -> 'f 'a
impl Lift list:
    our lift x = [7]
say 2"#,
    );
    for source in [
        r#"role Lift 'f:
    our lift: 'a -> 'f 'a
impl Lift int:
    our lift x = [x]
my xs:list int = Lift::lift 1
say xs"#,
        r#"role Lift 'f:
    our lift: 'a -> 'f 'a
impl Lift result:
    our lift x = [x]
my xs:list int = Lift::lift 1
say xs"#,
    ] {
        assert!(matches!(rejected(source), Cause::InconsistentKinds { .. }));
    }
}

#[test]
fn calls_share_evidence_only_within_their_own_closure() {
    let wrapped = &with_zeros(
        r#"my supply () = Zero::zero ()
my get () = supply ()
my n:int = get ()
my s:str = get ()
say n
say s"#,
    );
    assert_eq!(output(wrapped), "0\ns\n");
    assert_eq!(
        output(
            r#"role Make 'a:
    our make: int -> 'a
impl Make int:
    our make x = x + 1
my f x = Make::make x
my n:int=f 41
say n"#
        ),
        "42\n"
    );
    rejected(
        r#"role Make 'a:
    our make: int -> 'a
impl Make int:
    our make x = x + 1
my foo x = Make::make x
my n:int = foo true
say n"#,
    );
    rejected(
        r#"role Make 'a:
    our make: int -> 'a
impl Make int:
    our make x = x + 1
my f x = Make::make x
my n:bool = f 41
say n"#,
    );
}

#[test]
fn signature_effects_bound_the_implementation_and_reach_the_caller() {
    let source = r#"act ask:
    our get: () -> int
role Make 'a:
    our make: int -> [ask] 'a
impl Make int:
    our make x = x + ask::get ()
my work (): int = Make::make 2
say: catch work ():
    ask::get (), k -> k 40"#;
    assert_eq!(output(source), "42\n");
    assert_eq!(output(&source.replace("x + ask::get ()", "x")), "2\n");
    assert_eq!(
        rejected(&source.replace("[ask] ", "")),
        Cause::UndeclaredEffect("ask".into())
    );
    rejected(&source.replace("int = Make::make", "[] int = Make::make"));
    rejected(
        &source
            .replace("int = Make::make", "[] int = Make::make")
            .replace("x + ask::get ()", "x"),
    );
}

#[test]
fn reject_ambiguous_missing_unused_and_non_function_members() {
    assert!(matches!(
        rejected(
            r#"role Zero 'a:
    our zero: () -> 'a
impl Zero int:
    our zero () = 0
impl Zero int:
    our zero () = 7
my n:int = Zero::zero ()
say n"#
        ),
        Cause::AmbiguousImpl { .. }
    ));
    assert!(matches!(
        rejected(
            r#"role Zero 'a:
    our zero: () -> 'a
impl Zero int:
    our zero () = 0
my b:str = Zero::zero ()
say b"#
        ),
        Cause::MissingImpl { .. }
    ));
    for src in [
        r#"role Zero 'a:
    our zero: () -> 'a
impl Zero int:
    our zero () = 0
say: Zero::zero ()"#,
        r#"role Zero 'a:
    our zero: () -> 'a
impl Zero int:
    our zero () = "wrong"
say 1"#,
        r#"role Zero 'a:
    our zero: () -> 'a
impl Zero int:
    our zero () =
        say 1
        0
say 2"#,
        r#"role Zero 'a:
    our zero: 'a
impl Zero int:
    our zero () = 0
say 2"#,
        r#"role Make 'a:
    our make: int -> 'a
impl Make int:
    our make x = x + 1
my n:int = 3.make
say n"#,
        &with_zeros(
            r#"my n = Zero::zero ()
say 3"#,
        ),
    ] {
        rejected(src);
    }
}

#[test]
fn typed_uses_choose_weak_results_once_and_polymorphic_members_independently() {
    assert_eq!(
        output(&with_zeros(
            r#"my x = Zero::zero ()
my y = x
my z:str = y
say z"#
        )),
        "s\n"
    );
    rejected(&with_zeros(
        r#"my x = Zero::zero ()
my y:int = x
my z:str = x
say z"#,
    ));
    assert_eq!(
        output(&with_zeros(
            r#"my f = Zero::zero
my i:int=f ()
my s:str=f ()
say i
say s"#
        )),
        "0\ns\n"
    );
    assert_eq!(
        output(&with_zeros(
            r#"my get () = Zero::zero ()
my pair () = (get (),get ())
my (n,s):(int,str) = pair ()
say n
say s"#
        )),
        "0\ns\n"
    );
    assert_eq!(
        output(
            r#"role Lift 'f:
    our lift: 'a -> 'f 'a
impl Lift list:
    our lift x = [x]
my f x = Lift::lift x
my xs:list int = f 2
say xs"#
        ),
        "[2]\n"
    );
    rejected(
        r#"role Lift 'f:
    our lift: 'a -> 'f 'a
impl Lift list:
    our lift x = [x]
my f x = Lift::lift x
my xs:list int = f true
say xs"#,
    );
}

#[test]
fn unresolved_result_is_a_visible_constraint() {
    check(
        &with_zeros(r#"pub f () = Zero::zero ()"#),
        &[("f", "() -> 'a where 'a: Zero")],
    );
}

#[test]
fn prefixes_only_generalize_value_arguments_and_evaluate_the_rest_once() {
    let value = r#"role Make 'r:
    our build: str -> int -> 'r
impl Make str:
    our build s x = s
impl Make int:
    our build s x = x
my make = Make::build "hello"
my n:int = make 7
my s:str = make 7
say n
say s"#;
    assert_eq!(output(value), "7\nhello\n");
    assert_eq!(
        output(
            r#"role Make 'r:
    our build: str -> int -> 'r
impl Make str:
    our build s x = s
impl Make int:
    our build s x = x
use Make::build
my make = build "hello"
my n:int = make 7
my s:str = make 7
say n
say s"#
        ),
        "7\nhello\n"
    );
    rejected(
        r#"role Make 'r:
    our build: str -> int -> 'r
impl Make str:
    our build s x = s
impl Make int:
    our build s x = x
my t () = "hello"
my make = Make::build (t ())
my n:int = make 7
my s:str = make 7
say n
say s"#,
    );
    assert_eq!(
        output(
            r#"role Doc 'r:
    our text: str -> 'r
    our section: str -> 'r -> 'r
    our rule: () -> 'r
impl Doc str:
    our text s = s
    our section s x = s + x
    our rule () = "-"
my arg () =
    say "once"
    "hi"
my prefix = Doc::section (arg ())
my n:str = prefix "-"
say n"#
        ),
        "once\nhi-\n"
    );
    assert_eq!(
        output(
            r#"role Doc 'r:
    our text: str -> 'r
    our section: str -> 'r -> 'r
    our rule: () -> 'r
impl Doc str:
    our text s = s
    our section s x = s + x
    our rule () = "-"
my prefix = Doc::section "hi"
my dup = prefix
my n:str = dup "-"
say n"#
        ),
        "hi-\n"
    );
}
#[test]
fn aliases_companion_modules_callbacks_and_mixed_signatures() {
    assert_eq!(
        output(&with_zeros(
            r#"my f () = Zero::zero ()
my g = f
my y:int = g ()
my x:str = g ()
say y
say x"#
        )),
        "0\ns\n"
    );
    assert_eq!(
        output(
            r#"mod A:
    pub id x = x
role Zero 'a:
    our zero: () -> 'a
impl Zero int:
    our zero () = 0
impl Zero str:
    our zero () = "s"
my a:int = Zero::zero ()
say a"#
        ),
        "0\n"
    );
    assert_eq!(
        output(
            r#"mod A:
    pub id x = x
role Zero 'a:
    our zero: () -> 'a
impl Zero int:
    our zero () = 0
impl Zero str:
    our zero () = "s"
use Zero::zero
my a:int = zero ()
say a"#
        ),
        "0\n"
    );
    assert_eq!(
        output(
            r#"role New 'a:
    our build: () -> 'a
    our a.size: int
impl New str:
    our build () = "hello"
    our s.size = 5
my x:str = New::build ()
say: x.size"#
        ),
        "5\n"
    );
    assert_eq!(
        output(
            r#"role Make 'a:
    our make: int -> 'a
impl Make int:
    our make x = x + 1
my n:list int = [1,2,3].map Make::make
say n"#
        ),
        "[2, 3, 4]\n"
    );
    assert_eq!(
        output(
            r#"role Make 'a:
    our make: int -> 'a
impl Make int:
    our make x = x + 1
my f x = Make::make x
my n:list int = [1,2,3].map f
say n"#
        ),
        "[2, 3, 4]\n"
    );
    assert_eq!(
        output(&with_zeros(
            r#"my v = Zero::zero ()
my f () = v
my y:int = f ()
say y"#
        )),
        "0\n"
    );
    assert_eq!(
        output(
            r#"act ask:
    our get: () -> int
role Make 'a:
    our make: int -> [ask] 'a
impl Make int:
    our make x = x + ask::get ()
my work (): int = Make::make 2
say: catch work ():
    ask::get (), k -> k 1 + k 2"#
        ),
        "7\n"
    );
}

#[test]
fn lexical_functions_keep_only_their_own_selected_paths() {
    assert_eq!(
        output(&with_zeros(
            r#"my top () =
    my inside ():int = Zero::zero ()
    inside ()
say: top ()"#
        )),
        "0\n"
    );
    assert_eq!(
        output(&with_zeros(
            r#"my top () =
    my inside () = Zero::zero ()
    my x:int = inside ()
    x
say: top ()"#
        )),
        "0\n"
    );
    assert_eq!(
        output(&with_zeros(
            r#"my top () =
    my inside () = Zero::zero ()
    inside ()
my n:int = top ()
say n"#
        )),
        "0\n"
    );
    assert_eq!(
        output(&with_zeros(
            r#"my top x =
    my f = Zero::zero
    my a:int = f ()
    my b:str = f ()
    (a,b)
my (m,n)=top 1
say m
say n"#
        )),
        "0\ns\n"
    );
    assert_eq!(
        output(&with_zeros(
            r#"my mk () = Zero::zero ()
my vals = [mk (),mk ()]
my x:list int = vals
say x"#
        )),
        "[0, 0]\n"
    );
}

#[test]
fn a_member_alias_supplies_a_function_until_called() {
    for prefix in [
        "pub f ():int = {my g = Zero::zero; g}",
        "pub f ():int = Zero::zero",
        "use Zero::zero\npub f ():int = zero",
    ] {
        rejected(&with_zeros(&format!("{prefix}\nsay 7")));
    }
    let closed = with_zeros("pub f ():int = {my g = Zero::zero; g ()}\nsay: f ()");
    assert_eq!(output(&closed), "0\n");
}

const KEYED_RESULT: &str = r#"struct A {q:int}
struct B {raw:int}
struct C {z:int}
struct S {raw:str}
role Build 'a 'x:
    type payload
    our a.make: 'x -> payload
impl Build A int:
    type payload = B
    our a.make i=B {raw:i}
impl Build A str:
    type payload = S
    our a.make s=S {raw:s}
"#;

#[test]
fn an_unrelated_cast_does_not_hide_the_key_of_a_projected_result() {
    for cast in ["", "cast(x:C): int=x.z", "cast(x:C): bool=x.z==7"] {
        let src = format!(
            r#"{KEYED_RESULT}{cast}
my pick(a:A)=(a.make 7).raw
my text(a:A)=(a.make("ok")).raw
my a=A {{q:1}}
say: pick a
say: text a"#
        );
        assert_eq!(output(&src), "7\nok\n");
        rejected(&src.replace("(a.make 7).raw", "(a.make 7).missing"));
        // The implementation for int does not supply an expected
        // input on an open key. A cast cannot manufacture a match.
        rejected(&src.replace("a.make 7", "a.make (C {z:7})"));
    }
}

#[test]
fn a_written_role_argument_still_checks_its_conversion() {
    let src = r"struct A {q:int}
struct B {raw:int}
struct C {z:int}
cast(x:C): int=x.z
role Build 'a:
    type payload
    our a.make: int -> payload
impl Build A:
    type payload = B
    our a.make i=B {raw:i}
my pick(a:A)=(a.make (C {z:7})).raw
say: pick (A {q:1})";
    assert_eq!(output(src), "7\n");
    rejected(&src.replace("cast(x:C): int=x.z", ""));
}

#[test]
fn the_seed_and_step_reach_a_fold_result_before_its_member_is_chosen() {
    let src = r"struct P {a:int}
struct C {z:int}
cast(x:C): int=x.z
my read n=([1,2].fold (P {a:n}) (\v x -> P {a:v.a+x})).a
say: read 4";
    assert_eq!(output(src), "7\n");
    rejected(&src.replace(")).a", ")).missing"));
}
