//! §2.4, §4.6. A transparent alias that a module exports is a name of its
//! type. Its right side keeps the meaning of the module that declares it.
use super::effects::{both, prints, refused};
use yu_core::effect::nominal::syntax::{Cause, Prelude};

const UNITS: &str = "my type hidden = int
our type meters = hidden
our type pair 'a = ('a, 'a)
our type point = {x: int, y: int}
our type path_length = list meters
";

#[test]
fn an_alias_is_imported_like_other_names() {
    for (use_, name) in [
        ("use o::meters\n", "meters"),
        ("use o::meters as m\n", "m"),
        ("use o::{meters, pair}\n", "meters"),
        ("use o::*\n", "meters"),
        ("use o::* without pair\n", "meters"),
        ("", "o::meters"),
        ("", "(o::meters)"),
    ] {
        let main = format!("{use_}our f(x: {name}): {name} = x + 1\nmy d: {name} = f 2\nsay d");
        both(UNITS, &main, "3\n");
    }
}

#[test]
fn an_exported_alias_can_name_every_supported_type() {
    both(
        UNITS,
        "use o::pair\nmy a: pair o::meters = (1, 2)\nmy b: o::pair bool = (true, false)\nsay (a, b)",
        "((1, 2), (true, false))\n",
    );
    both(
        UNITS,
        "use o::point\nour f(p: point) = p.x + p.y\nour g(p: o::point) = p.x\nsay (f {x: 1, y: 2}, g {x: 4, y: 0})",
        "(3, 4)\n",
    );
    both(UNITS, "my d: o::path_length = [1, 2]\nsay d", "[1, 2]\n");
}

#[test]
fn a_path_to_an_alias_stands_where_its_type_can() {
    for (main, expected) in [
        ("my d: list o::meters = [1]\nsay d", "[1]\n"),
        (
            "my d: list o::point = [{x: 1, y: 2}]\nsay d",
            "[{x: 1, y: 2}]\n",
        ),
        ("my d: opt o::meters = just 3\nsay d", "just 3\n"),
        ("my d: (o::meters, bool) = (1, true)\nsay d", "(1, true)\n"),
        (
            "our f(g: o::meters -> o::meters) = g 1\nsay: f \\x -> x + 1",
            "2\n",
        ),
        (
            "my f: o::meters -> o::meters = \\x -> x + 1\nsay: f 1",
            "2\n",
        ),
        (
            "our f(x: int): [_] o::point = {x, y: 2}\nsay: f(1).x",
            "1\n",
        ),
        ("struct s {v: o::meters}\nsay: (s {v: 3}).v", "3\n"),
        (
            "enum e:\n    c o::meters\nsay: case e::c 3:\n    e::c n -> n",
            "3\n",
        ),
        (
            "act a:\n    our get: o::meters -> o::meters\nsay: catch a::get 3:\n    a::get n, k -> k (n + 1)",
            "4\n",
        ),
        (
            "error bad:\n    oops o::meters\nsay: catch fail bad::oops 3:\n    bad::oops n, _ -> n",
            "3\n",
        ),
        ("type far = o::meters\nmy d: far = 3\nsay d", "3\n"),
        (
            "type way = {start: o::meters}\nour f(w: way) = w.start\nsay: f {start: 3}",
            "3\n",
        ),
        (
            "type both = list (o::pair o::meters)\nmy d: both = [(1, 2)]\nsay d",
            "[(1, 2)]\n",
        ),
    ] {
        both(UNITS, main, expected);
    }
}

#[test]
fn an_alias_from_a_module_still_checks_the_value() {
    let child = format!("mod o:\n    {}\n", UNITS.trim_end().replace('\n', "\n    "));
    for main in [
        "use o::meters\nmy d: meters = true",
        "my d: o::meters = true",
        "my d: list o::meters = [true]",
        "my d: o::pair int = (1, true)",
        "my f: o::meters -> o::meters = \\x -> true",
        "struct s {v: o::meters}\nsay: (s {v: true}).v",
    ] {
        let cause = refused(&format!("{child}{main}"), &[]);
        assert!(
            matches!(cause, Cause::InconsistentTypes),
            "{main}: {cause:?}"
        );
    }
    let cause = refused(&format!("{child}my d: o::pair = (1, 2)"), &[]);
    assert_eq!(cause, Cause::Arity);
}

#[test]
fn an_alias_that_is_not_exported_stays_in_its_module() {
    let child = format!("mod o:\n    {}\n", UNITS.trim_end().replace('\n', "\n    "));
    for main in [
        "use o::hidden",
        "my d: o::hidden = 3",
        "use o::*\nmy d: hidden = 3",
        "our dormant(x: o::hidden) = x",
    ] {
        let cause = refused(&format!("{child}{main}"), &[]);
        assert_eq!(cause, Cause::Unknown("hidden".into()), "{main}");
    }
}

#[test]
fn an_alias_names_no_value() {
    let child = "mod o:\n    our type meters = int\n";
    for main in ["say o::meters", "use o::meters\nsay meters"] {
        let cause = refused(&format!("{child}{main}"), &[]);
        assert_eq!(cause, Cause::Unknown("meters".into()), "{main}");
    }
    prints(
        &format!(
            "{child}my meters = 5\nmod p:\n    use o::meters\n    our add(x: meters) = x + meters\nsay: p::add 1"
        ),
        &[],
        "6\n",
    );
    // The exports of one module share a table. Private values do not.
    for exports in [
        "our type a = int\n    our a = 3",
        "our a = 3\n    our type a = int",
    ] {
        let cause = refused(&format!("mod o:\n    {exports}\nsay 1"), &[]);
        assert_eq!(cause, Cause::Duplicate("a".into()));
    }
    prints(
        "mod o:\n    our type a = int\n    my a = 3\n    our b: a = a\nsay o::b",
        &[],
        "3\n",
    );
}

#[test]
fn a_nearer_declaration_wins_over_an_alias() {
    let child = "mod o:\n    our type meters = int\n";
    prints(
        &format!("{child}use o::*\ntype meters = bool\nmy d: meters = true\nsay d"),
        &[],
        "true\n",
    );
    prints(
        &format!(
            "{child}use o::*\nstruct meters {{v: int}}\nour f(m: meters) = m.v\nsay: f (meters {{v: 3}})"
        ),
        &[],
        "3\n",
    );
    for own in ["type meters = bool", "struct meters {v: int}"] {
        let cause = refused(&format!("{child}use o::meters\n{own}"), &[]);
        assert_eq!(cause, Cause::Duplicate("meters".into()));
    }
    // An imported nominal type hides an alias of the module around it.
    prints(
        "type t = int\nmod o:\n    our enum t:\n        a\nmod p:\n    use o::t\n    our f(x: t) = 1\nsay: p::f o::t::a",
        &[],
        "1\n",
    );
    // A nearer module hides every path through an outer one.
    let nearer = "mod p:\n    mod o:\n        our type other = int\n    our f(x: o::meters) = x\n";
    let cause = refused(&format!("{child}{nearer}say 1"), &[]);
    assert_eq!(cause, Cause::Unknown("meters".into()));
    prints(
        &format!(
            "{child}{}say: p::f true",
            nearer.replace("type other = int", "type meters = bool")
        ),
        &[],
        "true\n",
    );
}

#[test]
fn two_globs_conflict_only_where_the_alias_is_used() {
    let modules =
        "mod o:\n    our type t = int\nmod p:\n    our type t = bool\nuse o::*\nuse p::*\n";
    prints(&format!("{modules}my d: p::t = true\nsay d"), &[], "true\n");
    let cause = refused(&format!("{modules}my d: t = 1"), &[]);
    assert_eq!(cause, Cause::Ambiguous("t".into()));
    let again = "mod o:\n    our type t = int\nmod p:\n    our use o::*\nuse o::*\nuse p::*\n";
    prints(&format!("{again}my d: t = 1\nsay d"), &[], "1\n");
}

#[test]
fn an_alias_is_exported_again() {
    for (again, name) in [
        ("pub use o::meters", "p::meters"),
        ("our use o::meters as m", "p::m"),
        ("our use o::*", "p::meters"),
        ("our type step = o::meters", "p::step"),
        (
            "our mod q:\n        our type step = o::meters",
            "p::q::step",
        ),
    ] {
        both(
            UNITS,
            &format!("mod p:\n    {again}\nmy d: {name} = 3\nsay d"),
            "3\n",
        );
    }
}

#[test]
fn aliases_of_several_modules_resolve_together() {
    prints(
        "mod a:\n    our type x = b::y\nmod b:\n    our type y = c::z\nmod c:\n    our type z = int\nmy d: a::x = 3\nsay d",
        &[],
        "3\n",
    );
    let cycle = "mod a:\n    our type x = b::y\nmod b:\n    our type y = a::x\nsay 1";
    assert!(matches!(refused(cycle, &[]), Cause::Unsupported(_)));
}

#[test]
fn an_inferred_type_shows_the_meaning_of_an_alias() {
    let source = "mod o:\n    our type meters = int\nour f(x: o::meters): o::meters = x";
    let lib = Prelude::standard().unwrap();
    let (_, types) = lib.inspect_script(source.into()).unwrap();
    assert!(
        types.contains(&("f".into(), Some("int -> int".into()))),
        "{types:?}"
    );
}

#[test]
fn an_alias_names_a_structure_of_the_module_that_declares_it() {
    let child = "struct hidden {z: int}
our struct p {x: int} with:
    our a.next = a.x + 1
our enum e:
    c int
our type t = p
our type h = hidden
our type te = e
our type ts = list p
our make(n: int): h = hidden {z: n}
our read(a: h) = a.z
";
    both(
        child,
        "struct p {w: bool}\nour f(a: o::t) = a.next\nsay: f (o::p {x: 1})",
        "2\n",
    );
    both(
        child,
        "use o::*\nour f(a: te) = case a:\n    e::c n -> n\nour g(k: t -> te) = f (k (p {x: 5}))\nsay: g \\a -> e::c a.x",
        "5\n",
    );
    both(
        child,
        "our f(a: o::h): o::h = a\nsay: o::read: f (o::make 3)",
        "3\n",
    );
    both(
        child,
        "use o::*\nmy d: ts = [p {x: 1}]\nsay: d[0].next",
        "2\n",
    );
    let outer = "struct p {w: int}\ntype t = p\nmod m:\n    our struct p {z: int}\n    our f(a: t) = a.w\nsay: m::f (p {w: 4})";
    prints(outer, &[], "4\n");
}

#[test]
fn a_nearer_alias_hides_a_nominal_type() {
    let source = "struct p {x: int}
enum e:
    c int
mod m:
    type e = p
    type p = int
    our f(a: e) = a + 1
say: m::f 1";
    prints(source, &[], "2\n");
}
