//! §6.1–4. A method is checked in the declaration's environment.
//! The key selects the dictionary even when evaluating the body is delayed.
use super::*;

const PICK: &str = "role Pick 'c 'k:
    type answer
    our c.pick: 'k -> answer";
const DUO: &str = "struct duo 'a {left:'a, right:'a}";
const AT: &str = "'a -> 'b -> 'c where 'a: Pick('b, answer = 'c)";
const BOTH: &str = "our at x k=x.pick k
our read x k=at (duo {left:x,right:x}) k
our use_it x=read x true
(use_it 4, read \"text\" false)";

fn run(src: &str) -> Vec<String> {
    compile(src).run(&mut Vec::new(), 128).unwrap()
}

fn reject(src: &str) -> Cause {
    Prelude::standard()
        .unwrap()
        .compile_script(src.into())
        .err()
        .unwrap_or_else(|| panic!("accepted {src}"))
        .cause
}

#[test]
fn open_nominal_receivers_survive_both_forms_and_fresh_instantiations() {
    for implementation in [
        " with:
    impl Pick bool:
        type answer = 'a
        our p.pick flag = if flag: p.left else: p.right",
        "
impl Pick (duo 'b) bool:
    type answer = 'b
    our p.pick flag = {my value=p.right; if flag: p.left else: value}",
    ] {
        let src = format!("{PICK}\n{DUO}{implementation}\n{BOTH}");
        check(
            &src,
            &[
                ("at", AT),
                ("read", "'a -> 'b -> 'c where Pick(duo 'a, 'b, answer = 'c)"),
                ("use_it", "'a -> 'a"),
            ],
        );
        assert_eq!(run(&src), [r#"(4, "text")"#]);
        assert_eq!(
            reject(&src.replace("read x true", "read x 1")),
            Cause::Unknown("Pick".into())
        );
    }
}

#[test]
fn a_constructor_parameter_is_universal_even_for_an_unused_method() {
    for expr in [
        "if flag: p.left else: p.right",
        "if flag: p.left else: 1",
        "if p.left: p.left else: p.left",
        "p.left + p.left",
    ] {
        let src = format!(
            "{PICK}
struct pair 'a 'b {{left:'a, right:'b}}
impl Pick (pair 'y 'x) bool:
    type answer='y
    our p.pick flag={expr}
my example=pair {{left:1,right:1}}
0"
        );
        assert_eq!(reject(&src), Cause::InconsistentTypes, "{src}");
    }
}

#[test]
fn two_uses_of_the_key_and_calls_to_another_member() {
    let src = format!(
        "{PICK}
    our c.apply: 'k -> answer
struct affine {{a:int,b:int}} with:
    impl Pick int:
        type answer=int
        our f.pick i=f.apply i + i
        our f.apply x=f.a * x + f.b
our read k=(affine {{a:3,b:1}}).pick k
my $n=0
read ({{&n=$n+1; 4}})
$n"
    );
    check(
        &src,
        &[("read", "'a -> 'b where affine: Pick('a, answer = 'b)")],
    );
    assert_eq!(run(&src), ["17", "1"]);
}

#[test]
fn standard_index_and_method_syntax_use_the_same_computed_body() {
    let src = "use std::list::*
struct affine {a:int,b:int}
impl Index affine int:
    type value=float
    our f.index i=f.a * i + f.b
our at x k=x[k]
our apply x k=x.index k
my c=affine {a:3,b:1}
(c[4], at c 5, apply c 6, c.index 7)";
    assert_eq!(run(src), ["(13.0, 16.0, 19.0, 22.0)"]);
}

const ASK: &str = "act ask:
    our get: () -> bool";

#[test]
fn the_signature_bounds_the_body_and_contributes_only_at_saturation() {
    let source = format!(
        "{ASK}
{PICK}
{DUO} with:
    impl Pick bool:
        type answer='a
        our p.pick flag = if ask::get(): p.left else: p.right
our at x=x.pick
our work ()=at (duo {{left:4,right:5}}) false
our h (x:[ask] int)=catch x: ask::get(),k -> k true + k false
h (work())"
    );
    let effect = Cause::UndeclaredEffect("ask".into());
    assert_eq!(reject(&source), effect);
    let unused = source.split("our at").next().unwrap();
    assert_eq!(reject(unused), effect);
    let sibling = format!(
        "act other:\n    our read: () -> int\n{}",
        unused.replace("-> answer", "-> [other] answer")
    );
    assert_eq!(reject(&sibling), effect);
    let handled = source.replace(
        "if ask::get():",
        "if (catch ask::get(): ask::get(),_ -> true):",
    );
    assert_eq!(run(&handled), ["4"]);
    let visible = source.replace("-> answer", "-> [ask] answer");
    let types = [
        ("at", "'a -> 'b -> [ask] 'c where 'a: Pick('b, answer = 'c)"),
        ("work", "() -> [ask] int"),
        ("h", "int ['r[ask]] -> ['r] int"),
    ];
    check(&visible, &types);
    assert_eq!(run(&visible), ["9"]);
    let quiet = visible.replace("if ask::get():", "if flag:");
    check(&quiet, &types);
    assert_eq!(run(&quiet), ["5"]);
    // Ordinary return annotations continue to infer effects (§5.5).
    check(
        &format!("{ASK}\nour choose ():bool=ask::get()"),
        &[("choose", "() -> [ask] bool")],
    );
}

const ASSOCIATED: &str = "act ask:
    our get: () -> bool
role Pick 'container 'key:
    type value
    type effects
    our container.pick: 'key -> [effects] value
    our container.other: 'key -> [effects] value
struct duo 'a {left:'a, right:'a} with:
    impl Pick bool:
        type value = 'a
        type effects = [ask]
        our p.pick i = if ask::get(): p.left else: p.right
        our p.other k=p.right
    impl Pick int:
        type value = 'a
        type effects = '[]
        our p.pick i=p.right
        our p.other k=p.right";
const EFFECT_AT: &str = "'a -> 'b -> ['e] 'c where 'a: Pick('b, value = 'c, effects = 'e)";

#[test]
fn one_dictionary_shares_the_row_but_each_call_keeps_its_own_catch() {
    let src = format!(
        "{ASSOCIATED}
our at x k=x.pick k
our both x k=(x.pick k,x.other k)
our one x k=((catch x.pick k: ask::get(),_ -> 23),x.other k)
our cut x k=catch x.pick k: ask::get(),_ -> 23
our test ()=one (duo {{left:4,right:5}}) true
our pure ()=both (duo {{left:4,right:5}}) 0
our handled ()=cut (duo {{left:4,right:5}}) true
(test(),pure(),handled())"
    );
    let types = [
        ("at", EFFECT_AT),
        (
            "both",
            "'a -> 'b -> ['e] ('c, 'c) where 'a: Pick('b, value = 'c, effects = 'e)",
        ),
        (
            "one",
            "'a -> 'b -> ['e] (('c | int), 'c) where 'a: Pick('b, value = 'c, effects = 'e)",
        ),
        (
            "cut",
            "'a -> 'b -> ['e] ('c | int) where 'a: Pick('b, value = 'c, effects = 'e)",
        ),
        ("test", "() -> [ask] (int, int)"),
        ("pure", "() -> (int, int)"),
        ("handled", "() -> int"),
    ];
    for src in [
        src.clone(),
        src.replace("= [ask]", "= '[ask]").replace("= '[]", "= []"),
    ] {
        check(&src, &types);
        assert_eq!(run(&src), ["((23, 5), (5, 5), 23)"]);
    }
    let mut with_post = types;
    with_post[6] = ("handled", "() -> [ask] int");
    check(
        &src.replace("role Pick", "    our post: () -> bool\nrole Pick"),
        &with_post,
    );
}

#[test]
fn the_same_generic_method_reopens_with_two_rows_and_protects_its_key() {
    let src = format!(
        "{ASSOCIATED}
our at x=x.pick
our cut x k=catch at x k: ask::get(),_ -> 23
my pair ()=duo {{left:4,right:5}}
our work ()=at (pair()) true
our pure ()=at (pair()) 0
our outer ()=cut (pair()) (ask::get())
our run (a:[ask] int)=catch a: ask::get(), k -> k true + k false
(pure(),run (work()),run (outer()))"
    );
    check(
        &src,
        &[
            ("at", EFFECT_AT),
            (
                "cut",
                "'a -> 'b -> ['e] ('c | int) where 'a: Pick('b, value = 'c, effects = 'e)",
            ),
            ("work", "() -> [ask] int"),
            ("pure", "() -> int"),
            ("outer", "() -> [ask] int"),
            ("run", "int ['r[ask]] -> ['r] int"),
        ],
    );
    assert_eq!(run(&src), ["(5, 9, 46)"]);
}

#[test]
fn check_associated_rows_before_any_use_including_wrong_kinds() {
    let effect = Cause::UndeclaredEffect("ask".into());
    for (rhs, cause) in [
        ("[]", &effect),
        ("'[]", &effect),
        ("[ask] int", &Cause::InconsistentTypes),
        ("int", &Cause::InconsistentTypes),
    ] {
        let bad = ASSOCIATED.replace("effects = [ask]", &format!("effects = {rhs}"));
        assert_eq!(&reject(&bad), cause, "{rhs}");
    }
    for decl in [
        "",
        "type effects = [ask]\n        type effects = []",
        "type effects = [missing]",
    ] {
        let bad = ASSOCIATED.replace("type effects = [ask]", decl);
        assert!(matches!(
            reject(&bad),
            Cause::Duplicate(_) | Cause::Unknown(_)
        ));
    }
}

#[test]
fn independent_row_labels_and_common_effects_survive_a_standalone_impl() {
    let src = "act log:
    our write: int -> ()
act ask:
    our get: () -> bool
role Pick 'c 'k:
    type reads
    type value
    type writes
    our c.pick: 'k -> [reads] value
    our c.put: 'k -> [writes, log] value
struct duo 'a {left:'a,right:'a}
impl Pick (duo 'b) int:
    type writes = []
    type reads = '[ask]
    type value = 'b
    our p.pick i = if ask::get(): p.left else: p.right
    our p.put i = {log::write i; p.right}
our get x k=x.pick k
our set x k=x.put k
my pair ()=duo {left:true,right:false}
our read ()=get (pair()) 1
our write ()=set (pair()) 0";
    check(
        src,
        &[
            (
                "get",
                "'a -> 'b -> ['e] 'c where 'a: Pick('b, value = 'c, reads = 'e)",
            ),
            (
                "set",
                "'a -> 'b -> ['e, log] 'c where 'a: Pick('b, value = 'c, writes = 'e)",
            ),
            ("read", "() -> [ask] bool"),
            ("write", "() -> [log] bool"),
        ],
    );
}

#[test]
fn capture_permissions_cannot_depend_on_a_dictionary_output() {
    for ty in [
        "'k [effects] -> value",
        "'k [ask, effects] -> [effects] value",
        "('k -> [effects] value) -> value",
        "'k -> value [effects] -> value",
        "(('k [effects] -> value) -> value) -> value",
    ] {
        let src = format!(
            "{ASK}
role Pick 'c 'k:
    type value
    our c.pick: {ty}
    type effects"
        );
        assert_eq!(reject(&src), Cause::InvalidHandler, "{ty}");
    }
    // A handler passed through the associated value occupies no
    // permission slot in the role signature.
    let src = "act ask:
    our get: () -> int
role Pick 'c 'k:
    type value
    our c.pick: 'k -> value
struct box 'a {x:'a} with:
    impl Pick bool:
        type value='a
        our p.pick _=p.x
our h (x:[ask] int) = catch x: ask::get(),_ -> 3
our at x k=x.pick k
our get ()=at (box {x:h}) true
get() (ask::get())";
    assert_eq!(run(src), ["3"]);
}

#[test]
fn commas_inside_either_form_of_a_row_stay_inside_the_braced_impl() {
    let src="act log:
    our info: int -> ()
act ask:
    our get: () -> bool
role Pick 'container 'key:
    type answer
    type effects
    our container.pick: 'key -> [effects] answer
struct duo 'a {left:'a, right:'a}
impl Pick (duo 'a) bool { type answer = 'a; type effects = [ask, log]; our p.pick i = if ask::get(): p.left else: p.right }
our work ()=(duo {left:0,right:1}).pick true";
    for src in [src.to_owned(), src.replace("[ask, log]", "'[ask, log]")] {
        check(&src, &[("work", "() -> [ask, log] int")]);
    }
}

#[test]
fn a_declared_index_has_the_same_associated_row_through_both_spellings() {
    let role = ASSOCIATED.replace("Pick", "Index").replace("pick", "index");
    let src = format!(
        "{role}
our dot x k=x.index k
our bracket x k=x[k]
my pair ()=duo {{left:4,right:5}}
our pure ()=bracket (pair()) 0
our work ()=bracket (pair()) false
our h (a:[ask] int)=catch a: ask::get(),k -> k true + k false
(pure(),h (work()),h (dot (pair()) false))"
    );
    let ty = EFFECT_AT.replace("Pick", "Index");
    check(
        &src,
        &[
            ("dot", &ty),
            ("bracket", &ty),
            ("pure", "() -> int"),
            ("work", "() -> [ask] int"),
            ("h", "int ['r[ask]] -> ['r] int"),
        ],
    );
    assert_eq!(run(&src), ["(5, 9, 9)"]);
}

const TEXT_INDEX: &str = "role Index 'c 'k:
    type value
    our c.index: 'k -> value
impl Index str int:
    type value = char
    our s.index i = std::text::str::index_raw s i";

#[test]
fn scalar_index_uses_both_inputs_and_delivers_the_shared_grapheme() {
    let src = format!(
        r#"{TEXT_INDEX}
our get s i = s[i]
our read i = "がき".index i
((get "秋" 0).to_string,(read 1).to_string)"#
    );
    check(
        &src,
        &[
            ("get", "'a -> 'b -> 'c where 'a: Index('b, value = 'c)"),
            ("read", "'a -> 'b where str: Index('a, value = 'b)"),
        ],
    );
    assert_eq!(run(&src), [r#"("秋", "き")"#]);
    for access in [r#""abc".index false"#, r#""abc"[false]"#] {
        assert_eq!(
            reject(&format!("{TEXT_INDEX}\nmy unused () = {access}")),
            Cause::Unknown("Index".into())
        );
    }
    assert_eq!(
        reject(&TEXT_INDEX.replace("std::text::str::index_raw s i", "false")),
        Cause::InconsistentTypes
    );
    let extra = TEXT_INDEX.split_once("impl ").unwrap().1;
    assert!(matches!(
        reject(&format!(
            r#"{TEXT_INDEX}
impl {extra}
say: ("a".index 0).to_string"#
        )),
        Cause::Ambiguous(_)
    ));
}

#[test]
fn a_stored_binary_member_uses_the_one_shared_argument_across_calls() {
    let src = format!(
        "{PICK}
impl Pick int int:
    type answer = int
    our x.pick k = x + k
impl Pick int float:
    type answer = int
    our x.pick k = 42
my get = (1).pick"
    );
    assert_eq!(reject(&src), Cause::Ambiguous("Pick".into()));
    for tail in [
        "get 2\nget 3.5",
        "get 2.5\nget 3",
        "my alias = get\nalias 2\nget 3.5",
    ] {
        assert_eq!(run(&format!("{src}\n{tail}")), ["42", "42"]);
    }
    assert_eq!(run(&format!("{src}\nget 2\nget 3")), ["3", "4"]);
    assert_eq!(
        reject(&format!("{src}\nget false")),
        Cause::Unknown("Pick".into())
    );
}
