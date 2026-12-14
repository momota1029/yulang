//! §6.2–4. The declaration and both inputs determine the dictionary.
//! A specialized key never fixes a different occurrence of a scheme.
use super::*;

const PICK: &str = "role Pick 'container 'key:
    type answer
    our container.pick: 'key -> answer";
const PAIR: &str = "struct pair 'left 'right { right: 'right, left: 'left } with:
    impl Pick int:
        type answer = 'left
        our p.pick _ = p.left
    impl Pick bool:
        type answer = 'right
        our p.pick _ = p.right";
const AT: &str = "'a -> 'b -> 'c where 'a: Pick('b, answer = 'c)";

#[test]
fn the_declaration_survives_modules_currying_and_instantiation() {
    for body in ["at x k=x.pick k", "at x=x.pick"] {
        let source = format!(
            "{PICK}
mod methods:
    pub {body}
use methods::at as select
our relay x k=select x k"
        );
        let types = [("methods::at", AT), ("relay", AT)];
        check(&source, &types);
        let src = format!(
            "{source}
{PAIR}
my p=pair {{left:10,right:false}}
(relay p 0, select p true)"
        );
        check(&src, &types);
        assert_eq!(
            compile(&src).run(&mut Vec::new(), 64).unwrap(),
            ["(10, false)"]
        );
    }
}

#[test]
fn sharing_needs_the_same_role_and_the_same_input_variables() {
    let src = format!(
        "{PICK}
role Read 'a 'k:
    type value
    our a.read: 'k -> value
our same x k=(x.pick k,x.pick k)
our different x k=(x.pick k,x.read k)
our chain x k=x.read (x.pick k)"
    );
    check(
        &src,
        &[
            (
                "same",
                "'a -> 'b -> ('c, 'c) where 'a: Pick('b, answer = 'c)",
            ),
            (
                "different",
                "'a -> 'b -> ('c, 'd) where 'a: Pick('b, answer = 'c), 'a: Read('b, value = 'd)",
            ),
            (
                "chain",
                "'a -> 'b -> 'c where 'a: Pick('b, answer = 'd), 'a: Read('d, value = 'c)",
            ),
        ],
    );
}

#[test]
fn associated_answers_flow_to_later_owners_and_keys() {
    let src = format!(
        "{PICK}
{PAIR}
our at x k=x.pick k
our left x=at (pair {{left:x,right:false}}) 0
our right x=at (pair {{left:x,right:false}}) true
our nested x=at (at (pair {{left:pair {{left:0,right:x}},right:false}}) 0) true
our other x=at (pair {{left:1,right:false}}) (at (pair {{left:true,right:x}}) 0)
(left 42, right 5, nested \"text\", other 0)"
    );
    check(
        &src,
        &[
            ("at", AT),
            ("left", "'a -> 'a"),
            ("right", "any -> bool"),
            ("nested", "'a -> 'a"),
            ("other", "any -> bool"),
        ],
    );
    assert_eq!(
        compile(&src).run(&mut Vec::new(), 64).unwrap(),
        [r#"(42, false, "text", false)"#]
    );
}

#[test]
fn even_unused_concrete_calls_require_a_unique_matching_impl() {
    for (decl, key, error) in [
        (PAIR.to_owned(), "\"s\"", Cause::Unknown("Pick".into())),
        (
            PAIR.replace("Pick bool", "Pick int"),
            "0",
            Cause::Ambiguous("Pick".into()),
        ),
        (PAIR.to_owned(), "true", Cause::InconsistentTypes),
    ] {
        let src = format!(
            "{PICK}
{decl}
our at x k=x.pick k
our bad x: int=at (pair {{left:1,right:false}}) {key}
0"
        );
        let issue = Prelude::standard()
            .unwrap()
            .compile_script(src.into())
            .err()
            .unwrap();
        assert_eq!(issue.cause, error);
    }
}

#[test]
fn a_known_field_wins_but_an_open_dictionary_cannot_be_replaced_at_the_call() {
    let src = format!(
        r#"{PICK}
struct carrier 'a {{pick:'a, n:int}} with:
    impl Pick int:
        type answer=int
        our p.pick _=p.n
our at x k=x.pick k
our test ()=(carrier {{pick:(\x -> 22), n:9}}).pick 0
my c=carrier {{pick:(\x -> 22),n:9}}
(test(),c.pick 0,at c 0)"#
    );
    check(&src, &[("at", AT), ("test", "() -> int")]);
    assert_eq!(
        compile(&src).run(&mut Vec::new(), 64).unwrap(),
        ["(22, 22, 9)"]
    );
}

#[test]
fn the_key_is_strict_even_when_the_projection_ignores_it() {
    let src = format!(
        "{PICK}
{PAIR}
mod methods:
    pub via f g=(f()).pick (g())
use methods::via
act get:
    our key: () -> int
my nums ()=pair {{left:7,right:false}}
my ix ()=get::key()
our h (x:[get] int)=catch x: get::key(), k -> k 0 + k 1
our run ()=h (via nums ix)
run()"
    );
    check(
        &src,
        &[
            (
                "methods::via",
                "(() -> ['e] 'a) -> (() -> ['e1] 'b) -> ['e, 'e1] 'c where 'a: Pick('b, answer = 'c)",
            ),
            ("h", "int ['r[get]] -> ['r] int"),
            ("run", "() -> [get] int"),
        ],
    );
    assert_eq!(compile(&src).run(&mut Vec::new(), 64).unwrap(), ["14"]);
}
