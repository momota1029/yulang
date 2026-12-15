//! Shared dictionary rows are equations on the declared operation sets.
//! They do not identify the values, method bodies or caller boundaries.
use super::*;

const REQUEST: &[(&str, &str)] = &[("read", "int -> [b] int")];

fn equal() -> String {
    BOTH.replace("effects=[a]", "effects=[b]")
        .replace("a::get()", "b::get()")
        .replace("='f", "='e")
}

#[test]
fn all_premises_must_agree_even_for_an_uninvoked_child() {
    let ordinary = "Pick('p,int,value=int,effects='e), 'q: Pick(int,value=int,effects='e)";
    for equations in [
        ordinary,
        "'q: Pick(int,value=int,effects='e), Pick('p,int,value=int,effects='e)",
        "'p: Pick(int,value=int,effects='x), 'q: Pick(int,value=int,effects='y), 'q: Pick(int,effects='e), 'p: Pick(int,effects='e)",
    ] {
        let source = equal().replace(ordinary, equations);
        check(&source, REQUEST);
        assert_eq!(compile(&source).run(&mut Vec::new(), 64).unwrap(), ["16"]);
        // A pure body still has the row declared by its dictionary.
        let bad =
            source
                .replacen("effects=[b]", "effects=[a]", 1)
                .replacen("x.v + b::get()", "x.v", 1);
        assert_eq!(reject(bad.clone()), Cause::InconsistentTypes);
        assert_eq!(
            reject(bad.split_once("catch read").unwrap().0.into()),
            Cause::InconsistentTypes
        );
    }
}

#[test]
fn a_fixed_constraint_checks_the_upper_bound_and_specializes_its_aliases() {
    let fixed = equal().replace("where Pick", "where 'p: Pick(int,effects='[b]), Pick");
    for src in [
        fixed.clone(),
        equal().replace("effects='e):", "effects='e), 'q: Pick(int,effects='[b]):"),
    ] {
        check(&src, REQUEST);
        assert_eq!(compile(&src).run(&mut Vec::new(), 64).unwrap(), ["16"]);
        assert_eq!(reject(src.replace("'[b]", "'[]")), Cause::InconsistentTypes);
    }
    let pure = fixed
        .replace("'[b]", "'[]")
        .replace("effects=[b]", "effects=[]")
        .replace("x.v + b::get()", "x.v");
    check(&pure, &[("read", "int -> int")]);
    assert_eq!(compile(&pure).run(&mut Vec::new(), 64).unwrap(), ["7"]);
    // The intersection of [] and [b] is []. Only the concrete
    // [b] dictionary violates the conjunction.
    let constrained = fixed.replace("where 'p:", "where 'p: Pick(int,effects='[]), 'p:");
    compile(constrained.split_once("our read").unwrap().0);
    assert_eq!(reject(constrained), Cause::InconsistentTypes);
}

#[test]
fn distinct_methods_of_one_dictionary_can_share_an_output_equation() {
    let source = "act a:
    our get: () -> int
act b:
    our get: () -> int
role Split 's 'k:
    type value
    type input
    type output
    our s.read: 'k -> [input] value
    our s.write: 'k -> [output] value
struct store {v:int} with:
    impl Split int:
        type value=int
        type input=[a,b]
        type output=[b,a]
        our x.read i=x.v + a::get()
        our x.write i=x.v + b::get()
struct wrap 'a {inside:'a}
impl Split (wrap 't) int where 't: Split(int,value=int,input='e,output='e):
    type value=int
    type input='e
    type output='e
    our w.read i=w.inside.write i
    our w.write i=w.inside.read i
our take n=(wrap {inside:store {v:n}}).read 0
catch take 7: b::get(), k -> k 9";
    for xs in ["[a,b]", "[b,a]", "[b,a,b]"] {
        let src = source.replace("output=[b,a]", &format!("output={xs}"));
        check(&src, &[("take", "int -> [a, b] int")]);
        assert_eq!(compile(&src).run(&mut Vec::new(), 64).unwrap(), ["16"]);
    }
    assert_eq!(
        reject(source.replace("output=[b,a]", "output=[b]")),
        Cause::InconsistentTypes
    );
}

#[test]
fn two_roles_share_a_row_without_sharing_the_value_answer() {
    let source = r#"act b:
    our get: () -> int
role Pick 'c 'k:
    type value
    type effects
    our c.pick: 'k -> [effects] value
role Fetch 'c 'k:
    type item
    type ops
    our c.fetch: 'k -> [ops] item
struct left {v:int} with:
    impl Fetch int:
        type item=str
        type ops=[b]
        our x.fetch k = "abc"
struct right {v:int} with:
    impl Pick int:
        type value=int
        type effects=[b]
        our x.pick k=x.v + b::get()
struct duo 'a 'b {one:'a,two:'b}
impl Pick (duo 'p 'q) int where 'p: Fetch(int,item=str,ops='e), 'q: Pick(int,value=int,effects='e):
    type value=int
    type effects='e
    our x.pick k=x.two.pick k
our read n=(duo {one:left {v:0},two:right {v:n}}).pick 1
catch read 7: b::get(), k -> k 9"#;
    check(source, REQUEST);
    assert_eq!(compile(source).run(&mut Vec::new(), 64).unwrap(), ["16"]);
    assert_eq!(
        reject(source.replace("ops=[b]", "ops=[]")),
        Cause::InconsistentTypes
    );
}

#[test]
fn a_nested_call_requires_the_equation_in_the_abstract_method_body() {
    let src = equal().replace("our read n=(duo","struct pair 'a 'b {one:'a,two:'b}
impl Pick (pair 'p 'q) int where 'q: Pick(int,value=int,effects='y), 'p: Pick(int,value=int,effects='y):
    type value=int
    type effects='y
    our x.pick k=(duo {one:x.one,two:x.two}).pick k
our read n=(pair");
    check(&src, REQUEST);
    assert_eq!(compile(&src).run(&mut Vec::new(), 64).unwrap(), ["16"]);
    let abs = src.split_once("our read").unwrap().0;
    assert_eq!(
        reject(abs.replace(
            "'p: Pick(int,value=int,effects='y)",
            "'p: Pick(int,value=int,effects='z)"
        )),
        Cause::InconsistentTypes
    );
}

#[test]
fn shared_rows_keep_call_site_protection_and_shallow_continuations() {
    let src = equal()
        .replace(
            "our read n=",
            "our invoke r = r.pick 1
my pass f (g: _ -> [b] _) x = f (g x)
my resume (a:[b] _) = catch a: b::get(), k -> k 4 + k 5
my again (a:[b] _) = catch a: b::get(), k -> again (k 3)
my hide f x = resume (f x)
my outside (a:[b] _) = catch a: b::get(), k -> 90
our read n=invoke ",
        )
        .replace(
            "}).pick 1\ncatch read 7: b::get(), k -> k 9",
            "})
our local n=pass resume read n
our hidden n=hide read n
our deep n=pass again read n
outside (local 7)
outside (hidden 7)
outside (deep 7)",
        );
    let types = [
        (
            "invoke",
            "'a -> ['e] 'b where 'a: Pick(int, value = 'b, effects = 'e)",
        ),
        ("read", "int -> [b] int"),
        ("local", "int -> [b] int"),
        ("hidden", "int -> [b] int"),
        ("deep", "int -> int"),
    ];
    check(&src, &types);
    assert_eq!(
        compile(&src).run(&mut Vec::new(), 128).unwrap(),
        ["23", "90", "10"]
    );
    let both = src.replace("x.two.pick k", "x.one.pick k + x.two.pick k");
    check(&both, &types);
    assert_eq!(
        compile(&both).run(&mut Vec::new(), 128).unwrap(),
        ["90", "90", "13"]
    );
}

#[test]
fn row_parameters_and_unnamed_inputs_must_consume_the_whole_type() {
    for tail in [" int", "(int)"] {
        for source in [
            equal().replace("effects='e)", &format!("effects='e{tail})")),
            equal().replace("type effects='e", &format!("type effects='e{tail}")),
            equal().replace("Pick('p,int", &format!("Pick('p{tail},int")),
        ] {
            assert_eq!(reject(source), Cause::InconsistentTypes);
        }
    }
}

#[test]
fn a_free_role_result_row_cannot_silently_declare_a_dictionary_slot() {
    let lib = Prelude::standard().unwrap();
    for decl in ["", "    type effects\n"] {
        let src =
            format!("role Pick 'c 'k:\n    type value\n{decl}    our c.pick: 'k -> ['e] value");
        let err = lib.inspect_script(src.clone().into()).err().unwrap();
        assert_eq!(err.cause, Cause::UnboundRoleRow("'e".into()));
        assert_eq!(&src[err.range], "'e");
    }
}
