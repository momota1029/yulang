//! §6.3. Substitute both unnamed inputs before looking up a child.
use super::*;

const KEYED: &str = "act a:
    our get: () -> int
act b:
    our get: () -> int
role Pick 'c 'k:
    type value
    type effects
    our c.pick: 'k -> [effects] value
struct cell {v:int} with:
    impl Pick int:
        type value=int
        type effects=[a]
        our x.pick i=x.v + a::get() + i
    impl Pick bool:
        type value=int
        type effects=[b]
        our x.pick i=x.v + b::get()
struct keyed 'c 'k {key:'k,inner:'c}
impl Pick (keyed 'p 'q) int where 'p: Pick('q,value='v,effects='e):
    type value='v
    type effects='e
    our x.pick i=x.inner.pick x.key";

const CALLS: &str = "our at x k=(keyed {key:k,inner:x}).pick 1
our read n=at (cell {v:n}) 3
our other n=at (cell {v:n}) true";

#[test]
fn one_open_scheme_selects_two_keys_and_preserves_both_results() {
    for decl in [
        KEYED.to_owned(),
        KEYED.replace("x.inner.pick x.key", "x.inner.pick(x.key)"),
        KEYED.replace(
            "x.inner.pick x.key",
            "x.inner.pick (if true: x.key else: x.key)",
        ),
        KEYED.replace(
            "'p: Pick('q,value='v,effects='e)",
            "Pick('p,'q,effects='e), 'p: Pick('q,value='v)",
        ),
    ] {
        let src = format!(
            "{decl}
{CALLS}
(catch read 7: a::get(), k -> k 4 + k 5)
(catch other 7: b::get(), k -> k 9)"
        );
        check(
            &src,
            &[
                (
                    "at",
                    "'a -> 'b -> ['e] 'c where Pick(keyed('a, 'b), int, value = 'c, effects = 'e)",
                ),
                ("read", "int -> [a] int"),
                ("other", "int -> [b] int"),
            ],
        );
        assert_eq!(
            compile(&src).run(&mut Vec::new(), 64).unwrap(),
            ["29", "16"]
        );
    }
}

#[test]
fn an_open_lower_bound_does_not_choose_a_key() {
    let src = format!(
        "{KEYED}
our at x k=(keyed {{key:(if true: k else: 3),inner:x}}).pick 1"
    );
    check(
        &src,
        &[(
            "at",
            "'a -> 'b -> ['e] 'c where Pick(keyed('a, ('b | int)), int, value = 'c, effects = 'e)",
        )],
    );
}

#[test]
fn only_an_independently_used_argument_reaches_the_result() {
    let src = format!(
        "{KEYED}
{CALLS}
my compose f g x = f (g x)
my permitted f (g: _ -> [a] _) x = f (g x)
my drop (x: [_] _) = 1
my own (x: [_] _) = a::get()
my inner (x: [a] _) = catch x: a::get(), k -> 11
my outer (x: [_] _) = catch x:
    a::get(), k -> 13
    b::get(), k -> 17
our ignored n=compose drop read n
our produced n=compose own read n
our protected n=compose inner read n
our caught n=permitted inner read n
our otherRow n=permitted inner other n
outer (ignored 7)
outer (produced 7)
outer (protected 7)
outer (caught 7)
outer (otherRow 7)"
    );
    check(
        &src,
        &[
            (
                "at",
                "'a -> 'b -> ['e] 'c where Pick(keyed('a, 'b), int, value = 'c, effects = 'e)",
            ),
            ("read", "int -> [a] int"),
            ("other", "int -> [b] int"),
            ("ignored", "int -> int"),
            ("produced", "int -> [a] int"),
            ("protected", "int -> [a] int"),
            ("caught", "int -> int"),
            ("otherRow", "int -> [b] int"),
        ],
    );
    assert_eq!(
        compile(&src).run(&mut Vec::new(), 64).unwrap(),
        ["1", "13", "13", "11", "17"]
    );
}

#[test]
fn a_premise_cannot_duplicate_a_parameter_or_consume_an_output() {
    for key in ["'p", "'v", "'e", "'other"] {
        assert_eq!(
            reject(KEYED.replace("Pick('q,", &format!("Pick({key},"))),
            Cause::InconsistentTypes
        );
    }
    for bad in [
        "x.inner.pick i",
        "x.inner.pick(i)",
        "x.inner.pick (if true: x.key else: i)",
        "x.inner.pick x.inner",
    ] {
        assert_eq!(
            reject(KEYED.replace("x.inner.pick x.key", bad)),
            Cause::InconsistentTypes
        );
    }
    let pure = KEYED.replace("type effects='e", "type effects=[]");
    compile(&pure);
    assert_eq!(
        reject(format!(
            "{pure}\n(keyed {{key:true,inner:cell {{v:2}}}}).pick 1"
        )),
        Cause::InconsistentTypes
    );
}

#[test]
fn sibling_keys_of_one_receiver_do_not_reuse_each_others_rows() {
    let (cells, _) = KEYED.split_once("struct keyed").unwrap();
    let src = [cells, "struct both 'a 'b 'c {inner:'a,key:'b,alt:'c}
impl Pick (both 'x 'y 'z) int where 'x: Pick('y,value=int,effects='e), 'x: Pick('z,value=int,effects='d):
    type value=int
    type effects='d
    our p.pick j=p.inner.pick p.alt
our read n=(both {key:2,alt:true,inner:cell {v:n}}).pick 1
catch read 7: b::get(), k -> k 4 + k 5"].concat();
    check(&src, &[("read", "int -> [b] int")]);
    assert_eq!(compile(&src).run(&mut Vec::new(), 64).unwrap(), ["23"]);
    assert_eq!(reject(src.replace("='d", "='e")), Cause::InconsistentTypes);
    assert_eq!(
        reject(src.replace("p.inner.pick p.alt", "p.inner.pick p.key")),
        Cause::InconsistentTypes
    );
    assert!(matches!(
        reject(src.replace("key:2", "key:\"absent\"")),
        Cause::Unknown(_)
    ));
}

#[test]
fn all_occurrences_contribute_to_the_key_before_specialization() {
    let decl = FLOAT_KEY.replace("key:'k,", "key:'k,other:'k,");
    let src = [
        decl.as_str(),
        "
our read n=(keyed {key:3,other:1.0,inner:cell {v:n}}).pick 1
catch read 7: b::get(), k -> k 4 + k 5",
    ]
    .concat();
    check(&src, &[("read", "int -> [b] float")]);
    assert_eq!(compile(&src).run(&mut Vec::new(), 64).unwrap(), ["29.0"]);
    let other = src.replace("key:3,other:1.0", "key:1.0,other:3");
    check(&other, &[("read", "int -> [b] float")]);
    assert_eq!(compile(&other).run(&mut Vec::new(), 64).unwrap(), ["25.0"]);
}

#[test]
fn selecting_a_nested_receiver_reads_only_the_taken_branch() {
    let src = format!("{KEYED}
my value flag=if flag: keyed {{key:3,inner:cell {{v:a::get()}}}} else: keyed {{key:4,inner:cell {{v:b::get()}}}}
our read flag=(value flag).pick 1
my outer (x:[a,b] _) = catch x:
    a::get(), k -> 15
    b::get(), k -> 19
outer (read true)
outer (read false)");
    check(&src, &[("read", "bool -> [a, b] int")]);
    assert_eq!(
        compile(&src).run(&mut Vec::new(), 64).unwrap(),
        ["15", "19"]
    );
    let same = format!(
        "{KEYED}
{CALLS}
catch read 7: a::get(), k -> k 4 + k 5"
    )
    .replace(
        "x.inner.pick x.key",
        "(if true: x.inner else: x.inner).pick(x.key)",
    );
    assert_eq!(compile(&same).run(&mut Vec::new(), 64).unwrap(), ["29"]);
}

const FLOAT_KEY: &str = "act a:
    our get: () -> int
act b:
    our get: () -> int
role Pick 'c 'k:
    type value
    type effects
    our c.pick: 'k -> [effects] value
struct cell {v:int} with:
    impl Pick int:
        type value=int
        type effects=[a]
        our x.pick i=x.v + a::get() + i
    impl Pick float:
        type value=float
        type effects=[b]
        our x.pick i=x.v + b::get() + i
struct keyed 'c 'k {key:'k,inner:'c}
impl Pick (keyed 'p 'q) int where 'p: Pick('q,value='v,effects='e):
    type value='v
    type effects='e
    our x.pick i=x.inner.pick x.key";

#[test]
fn alternative_instances_of_one_constructor_share_the_static_key() {
    let src = format!("{FLOAT_KEY}
our read b=(if b: keyed {{key:3,inner:cell {{v:7}}}} else: keyed {{key:4.0,inner:cell {{v:8}}}}).pick 1
(catch read true: b::get(), k -> k 4 + k 5)
(catch read false: b::get(), k -> k 4 + k 5)");
    check(&src, &[("read", "bool -> [b] float")]);
    assert_eq!(
        compile(&src).run(&mut Vec::new(), 64).unwrap(),
        ["29.0", "33.0"]
    );
}

#[test]
fn the_key_type_survives_joins_inside_and_outside_the_constructor() {
    for read in [
        "(cell {v:7}).pick (if b: 3 else: 4.0)",
        "(keyed {inner:cell {v:7},key:(if b: 3 else: 4.0)}).pick 1",
        "(if b: keyed {key:3,inner:cell {v:7}} else: keyed {key:4.0,inner:cell {v:7}}).pick 1",
        "(cell {v:7}).pick (if b: (if b: 3 else: 4.0) else: 4)",
    ] {
        let src = format!(
            "{FLOAT_KEY}
our read b={read}
(catch read true: b::get(), k -> k 4 + k 5)
(catch read false: b::get(), k -> k 4 + k 5)
if true: 1 else: 2.5"
        );
        check(&src, &[("read", "bool -> [b] float")]);
        assert_eq!(
            compile(&src).run(&mut Vec::new(), 64).unwrap(),
            ["29.0", "31.0", "1"]
        );
    }
    let decl = FLOAT_KEY.replace("key:'k,", "key:'k,other:'k,");
    let src = format!(
        "{decl}
our read b=(keyed {{key:3,other:(if b: 2 else: 1.0),inner:cell {{v:7}}}}).pick 1
catch read true: b::get(), k -> k 4 + k 5"
    );
    check(&src, &[("read", "bool -> [b] float")]);
    assert_eq!(compile(&src).run(&mut Vec::new(), 64).unwrap(), ["29.0"]);
}

#[test]
fn an_incompatible_closed_key_is_not_a_polymorphic_requirement() {
    for read in [
        "(cell {v:7}).pick (if b: true else: 4.0)",
        "(keyed {inner:cell {v:7},key:(if b: true else: 4.0)}).pick 1",
    ] {
        assert_eq!(
            reject(format!("{FLOAT_KEY}\nour read b={read}\n1")),
            Cause::InconsistentTypes
        );
    }
}

#[path = "inputs/handlers.rs"]
mod handlers;

#[test]
fn nominal_format_is_shared_by_every_declared_or_inferred_child() {
    let src = r#"struct html {tag:int}
struct md {tag:int}
struct leaf {v:str}
struct group 'a 'b {left:'a, right:'b}
role Render 'node 'format:
    type repr
    our node.render: 'format -> repr
impl Render leaf html:
    type repr=str
    our x.render f = "<p>" + x.v + "</p>"
impl Render leaf md:
    type repr=str
    our x.render f = x.v
impl Render (group 'a 'b) html where 'a: Render(html,repr=str), 'b: Render(html,repr=str):
    type repr=str
    our x.render f = x.left.render f + x.right.render f
impl Render (group 'a 'b) md:
    type repr=str
    our x.render f = x.left.render f + x.right.render f
my doc = group {left:leaf {v:"a"},right:leaf {v:"b"}}
(doc.render (html {tag:0}),doc.render (md {tag:1}))"#;
    check(src, &[]);
    assert_eq!(
        compile(src).run(&mut Vec::new(), 128).unwrap(),
        [r#"("<p>a</p><p>b</p>", "ab")"#]
    );
    let html_only = src.replace(
        "impl Render leaf md:\n    type repr=str\n    our x.render f = x.v\n",
        "",
    );
    let err = Prelude::standard()
        .unwrap()
        .inspect_script(html_only.into())
        .err()
        .unwrap();
    assert_eq!(err.cause, Cause::Unknown("render".into()));
    // Even when the body ignores the second child its declared premise matters.
    let unused = src
        .replace(" + x.right.render f", "")
        .replace("my doc =", "struct other {v:str}\nmy doc =")
        .replace("right:leaf", "right:other");
    let err = Prelude::standard()
        .unwrap()
        .inspect_script(unused.into())
        .err()
        .unwrap();
    assert_eq!(err.cause, Cause::Unknown("render".into()));
}

#[test]
fn shared_subtrees_keep_each_format_and_every_call_site() {
    let src = r#"struct html {tag:int}
struct size {tag:int}
struct leaf {v:str}
struct group 'a 'b {left:'a,right:'b}
role Render 'node 'format:
    type repr
    our node.render: 'format -> repr
impl Render leaf html:
    type repr=str
    our x.render f = "<p>" + x.v + "</p>"
impl Render leaf size:
    type repr=int
    our x.render f = 1
impl Render (group 'a 'b) html:
    type repr=str
    our x.render f = x.left.render f + x.right.render f
impl Render (group 'a 'b) size:
    type repr=int
    our x.render f = x.left.render f + x.right.render f
our draw s =
    my a = leaf {v:s}
    my b = leaf {v:"b"}
    my pair = group {left:a,right:b}
    my triple = group {left:pair,right:a}
    my h = html {tag:0}
    my n = size {tag:0}
    (pair.render h, triple.render n, triple.render h, pair.render n, pair.render h)
draw "x""#;
    check(src, &[("draw", "str -> (str, int, str, int, str)")]);
    assert_eq!(
        compile(src).run(&mut Vec::new(), 128).unwrap(),
        [r#"("<p>x</p><p>b</p>", 3, "<p>x</p><p>b</p><p>x</p>", 2, "<p>x</p><p>b</p>")"#]
    );
    // A successful HTML search for pair cannot answer the size
    // prerequisite reached via triple, even for the very same port.
    let missing = src.replace(
        "impl Render leaf size:\n    type repr=int\n    our x.render f = 1\n",
        "",
    );
    let err = Prelude::standard()
        .unwrap()
        .inspect_script(missing.into())
        .err()
        .unwrap();
    assert_eq!(err.cause, Cause::Unknown("Render".into()));
}
