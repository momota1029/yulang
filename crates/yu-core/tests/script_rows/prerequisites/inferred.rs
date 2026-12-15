//! §6.3. Dictionary outputs and bounds on their uses are separate.
use super::*;

const SOURCE: &str = "act ask:
    our get: () -> int
act log:
    our put: () -> int
role Pick 'c 'k:
    type value
    type effects
    our c.pick: 'k -> [effects] value
struct inner {x:int} with:
    impl Pick int:
        type value=int
        type effects=[]
        our p.pick i=p.x+i
struct wrapper 'a {x:'a}
impl Pick (wrapper 'a) int:
    type value=float
    type effects=[ask]
    our p.pick i=p.x.pick i
our at c i=c.pick i
our wrap x=at (wrapper {x:x}) 1
our run ()=wrap (inner {x:41})
catch run(): ask::get(),k -> k 2";

#[test]
fn inferred_partial_and_explicit_premises_bound_the_same_outputs() {
    for clause in [
        "",
        " where Pick('a,int)",
        " where Pick('a,int,value='v,effects='e)",
        " where Pick('a,int,value=float,effects='[ask])",
        " where Pick('a,int,value=int), Pick('a,int,value=float,effects='[ask])",
    ] {
        let source = SOURCE.replace("(wrapper 'a) int:", &format!("(wrapper 'a) int{clause}:"));
        let script = compile(&source);
        assert_eq!(
            script.schemes().last().unwrap().1.to_string(),
            "() -> [ask] float"
        );
        assert_eq!(script.run(&mut Vec::new(), 64).unwrap(), ["42.0"]);
        let bad = source
            .replace("type effects=[]", "type effects=[log]")
            .replace("p.x+i", "log::put()");
        assert_eq!(reject(bad), Cause::InconsistentTypes);
        let bad = source
            .replacen("type value=int", "type value=bool", 1)
            .replace("p.x+i", "true");
        assert_eq!(reject(bad), Cause::InconsistentTypes);
    }
}

#[test]
fn named_outputs_retain_the_actual_value_and_row_in_both_orders() {
    for constraints in [
        "Pick('a,int,value='v,effects='e), Pick('a,int,value=float,effects='[ask])",
        "Pick('a,int,value=float,effects='[ask]), Pick('a,int,value='v,effects='e)",
    ] {
        let source = SOURCE
            .replace(
                "(wrapper 'a) int:",
                &format!("(wrapper 'a) int where {constraints}:"),
            )
            .replace("type value=float", "type value='v")
            .replace("type effects=[ask]", "type effects='e")
            .replace("catch run(): ask::get(),k -> k 2", "run ()");
        let script = compile(&source);
        assert_eq!(script.schemes().last().unwrap().1.to_string(), "() -> int");
        assert_eq!(script.run(&mut Vec::new(), 64).unwrap(), ["42"]);
        assert_eq!(
            reject(source.replace("p.x.pick i", "1.5")),
            Cause::InconsistentTypes
        );
    }
}

#[test]
fn local_alias_and_later_helper_keep_the_same_premise() {
    for expr in ["at p.x i", "{my t=p.x; t.pick i}"] {
        let source = SOURCE.replace("p.x.pick i", expr);
        assert_eq!(compile(&source).run(&mut Vec::new(), 64).unwrap(), ["42.0"]);
        assert!(matches!(
            reject(source.replace("inner {x:41}", "true")),
            Cause::Unknown(_) | Cause::InconsistentTypes
        ));
    }
    assert_eq!(
        reject(SOURCE.replace("p.x.pick i", "p.x.pick p.x")),
        Cause::InconsistentTypes
    );
}

#[test]
fn a_sibling_adds_a_premise_to_the_whole_dictionary() {
    let source = "role Pick 'c 'k:
    type value
    our c.pick: 'k -> value
    our c.other: 'k -> value
struct inner {n:int} with:
    impl Pick int:
        type value=int
        our r.pick i=r.n+i
        our r.other i=r.n-i
struct pair 'a 'b {x:'a, y:'b}
impl Pick (pair 'a 'b) int where Pick('a,int,value=int):
    type value=int
    our p.pick i=p.x.pick i
    our p.other i=p.y.pick i
my p = pair {x:inner {n:1},y:inner {n:40}}
(p.pick 1,p.other 2)";
    assert_eq!(
        compile(source).run(&mut Vec::new(), 64).unwrap(),
        ["(2, 42)"]
    );
    for invalid in ["inner {n:1}", "inner {n:40}"] {
        let bad = source
            .replace(invalid, "true")
            .replace("(p.pick 1,p.other 2)", "p.pick 1");
        assert!(matches!(
            reject(bad),
            Cause::Unknown(_) | Cause::InconsistentTypes
        ));
    }
}

#[test]
fn helper_schemes_use_the_final_prerequisites_of_nested_receivers() {
    let src = "role Pick 'c 'k:
    type value
    our c.pick: 'k -> value
struct inner {x:int} with:
    impl Pick int:
        type value=int
        our p.pick i=p.x+i
struct wrapper 'a {x:'a}
impl Pick (wrapper 'a) int:
    type value=float
    our p.pick i=p.x.pick i
our helper y i=(wrapper {x:y}).pick i
struct outer 'b {y:'b}
impl Pick (outer 'b) int where Pick('b,int,value=float):
    type value=float
    our p.pick i=helper p.y i
our read ()=helper (inner {x:1}) 1";
    assert_eq!(
        compile(&format!("{src}\nread ()"))
            .run(&mut Vec::new(), 64)
            .unwrap(),
        ["2.0"]
    );
    // The invalid helper application must be rejected while checking
    // read, even when the program never evaluates read.
    assert!(matches!(
        reject(src.replace("inner {x:1}", "true")),
        Cause::Unknown(_) | Cause::InconsistentTypes
    ));
}

#[test]
fn nested_dictionaries_propagate_premises_to_their_callers() {
    let src = "role Pick 'c 'k:
    type value
    our c.pick: 'k -> value
struct inner {x:int} with:
    impl Pick int:
        type value=int
        our p.pick i=p.x+i
struct outer 'a {v:'a}
impl Pick (outer 'a) int:
    type value=float
    our p.pick i=(middle {x:p.v}).pick i
struct middle 'b {x:'b}
impl Pick (middle 'b) int:
    type value=float
    our p.pick i=(wrapper {x:p.x}).pick i
struct wrapper 'a {x:'a}
impl Pick (wrapper 'a) int:
    type value=float
    our p.pick i=p.x.pick i
our read ()=(outer {v:inner {x:1}}).pick 1";
    for src in [
        src.to_owned(),
        src.replace("(wrapper {x:p.x}).pick i", "helper p.x i")
            + "\nour helper y i=(wrapper {x:y}).pick i",
    ] {
        assert_eq!(
            compile(&format!("{src}\nread ()"))
                .run(&mut Vec::new(), 64)
                .unwrap(),
            ["2.0"]
        );
        assert!(matches!(
            reject(src.replace("inner {x:1}", "true")),
            Cause::Unknown(_) | Cause::InconsistentTypes
        ));
    }
}

#[test]
fn a_cycle_propagates_each_dictionary_ceiling_before_selection() {
    let src = SOURCE
        .replace(
            "our at c i=c.pick i",
            "struct outer 't {y:'t}
impl Pick (outer 't) int:
    type value=float
    type effects=[ask]
    our p.pick i=(wrapper {x:p.y}).pick i
our at c i=c.pick i",
        )
        .replace(
            "p.x.pick i",
            "if i < 0: (outer {y:p.x}).pick i else: p.x.pick i",
        )
        .replace("at (wrapper {x:x})", "at (outer {y:x})");
    // No entry point is needed for the static requirement on inner.
    let (body, _) = src.split_once("catch run").unwrap();
    compile(body);
    assert_eq!(
        reject(body.replace("type effects=[]", "type effects=[log]")),
        Cause::InconsistentTypes
    );
}
