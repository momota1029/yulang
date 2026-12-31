//! §§2.1–4. Module keys select a declaration before its scheme is
//! opened. Neither spelling nor the caller's scope changes the result.
use super::*;

#[test]
fn importing_a_scheme_does_not_add_an_export_or_share_its_actual_rows() {
    let src = "act ask:
    our get: () -> int
act log:
    our emit: () -> int
mod combinator:
    pub apply f x = f x
mod read:
    pub step x = ask::get()
mod write:
    pub step x = log::emit()
use combinator::apply as invoke
our one x = invoke read::step x
our two x = combinator::apply write::step x
catch one 0: ask::get(), k -> 10
catch two 1: log::emit(), k -> 20";
    check(
        src,
        &[
            ("combinator::apply", APPLY),
            ("read::step", "any -> [ask] int"),
            ("write::step", "any -> [log] int"),
            ("one", "any -> [ask] int"),
            ("two", "any -> [log] int"),
        ],
    );
    assert_eq!(
        compile(src).run(&mut Vec::new(), 128).unwrap(),
        ["10", "20"]
    );
}

#[test]
fn composition_through_an_alias_retains_the_computation_argument() {
    let src = "act ask:
    our get: () -> int
mod m:
    pub compose(f, g: _ -> [_] _, x: [_] _) = f g(x)
    pub fetch x = ask::get()
use m::compose as comp
my inner(a: [ask] _) = catch a: ask::get(), k -> 10
my id x = x
our one () = comp(id, inner, ask::get())
our two () = comp(inner, id, ask::get())
one()
two()";
    check(
        src,
        &[
            ("m::compose", STAGED),
            ("m::fetch", "any -> [ask] int"),
            ("one", "() -> int"),
            ("two", "() -> int"),
        ],
    );
    assert_eq!(
        compile(src).run(&mut Vec::new(), 128).unwrap(),
        ["10", "10"]
    );
}

#[test]
fn a_named_handler_uses_its_own_module_for_the_arm() {
    let src = "act ask:
    our get: () -> int
my answer = 11
mod m:
    my answer = 22
    pub inner(a: [ask] _) = catch a: ask::get(), k -> answer
    pub apply f x = f x
    pub fetch x = ask::get()
our local x = m::inner (m::apply m::fetch x)
local 0";
    check(
        src,
        &[
            ("m::inner", "'a [ask, 'r] -> ['r] ('a | int)"),
            ("m::apply", APPLY),
            ("m::fetch", "any -> [ask] int"),
            ("local", "any -> int"),
        ],
    );
    assert_eq!(compile(src).run(&mut Vec::new(), 128).unwrap(), ["22"]);
}

#[test]
fn a_selected_method_uses_the_scope_at_the_act_declaration() {
    let src = "my answer = 9
act ask:
    our get: () -> int
    our stop(x: [ask] _) = catch x:
        get(), k -> answer
        v -> v
my answer = false
mod m:
    my answer = true
    pub apply f x = f x
    pub fetch x = ask::get()
    pub read x = (apply fetch x).stop
our test x = (m::apply m::fetch x).stop
our direct x = ask::stop (m::fetch x)
test 1
m::read 1
direct 0";
    check(
        src,
        &[
            ("m::apply", APPLY),
            ("m::fetch", "any -> [ask] int"),
            ("m::read", "any -> int"),
            ("test", "any -> int"),
            ("direct", "any -> int"),
        ],
    );
    assert_eq!(
        compile(src).run(&mut Vec::new(), 128).unwrap(),
        ["9", "9", "9"]
    );
}

#[test]
fn a_selected_method_can_close_a_cycle_through_a_sibling_module() {
    let acts = "act p:
    our get: () -> int
    our stop(x: [p] _) = catch x:
        get(), k -> b::helper 0
        v -> v
act q:
    our echo: int -> int
";
    let a = "mod a:
    pub outer x = (p::get()).stop";
    let b = "mod b:
    pub helper x = if true: q::echo x else: a::outer x";
    let outer = ("a::outer", "any -> [q] int");
    let helper = ("b::helper", "int -> [q] int");
    check(&format!("{acts}{a}\n{b}"), &[outer, helper]);
    check(&format!("{acts}{b}\n{a}"), &[helper, outer]);
}

#[test]
fn imported_callbacks_respect_grants_and_shallow_capture() {
    let src = "act ask:
    our get: () -> int
mod helpers:
    pub apply f x = f x
    pub inner (f: _ -> [ask] _) x = catch f x: ask::get(), k -> 10
    pub outer f x = catch f x: ask::get(), k -> 20
    pub fetch x = ask::get()
our a () = helpers::inner helpers::fetch 0
our b () = helpers::outer helpers::fetch 0
a()
catch b(): ask::get(), k -> 5";
    check(
        src,
        &[
            ("helpers::apply", APPLY),
            (
                "helpers::inner",
                "('a -> ['e[ask]] 'b) -> 'a -> ['e] ('b | int)",
            ),
            ("helpers::outer", "('a -> ['e] 'b) -> 'a -> ['e] ('b | int)"),
            ("helpers::fetch", "any -> [ask] int"),
            ("a", "() -> int"),
            ("b", "() -> [ask] int"),
        ],
    );
    assert_eq!(compile(src).run(&mut Vec::new(), 128).unwrap(), ["10", "5"]);
}

#[test]
fn private_shadowing_does_not_redirect_qualified_access() {
    check(
        "mod util:
    pub apply f x = f x
    my apply f x = 42
    pub local f x = apply f x
our via f x = util::apply f x",
        &[
            ("util::apply", APPLY),
            ("util::local", "any -> any -> int"),
            ("via", APPLY),
        ],
    );
    let src = r#"mod m:
    my v = 21
    pub add x y = v
    pub current f x = f v
    my v = "hello"
    pub next f x = f v
my id x = x
m::current id 0
m::next id 0"#;
    check(
        src,
        &[
            ("m::add", "any -> any -> int"),
            ("m::current", "(int -> ['e] 'a) -> any -> ['e] 'a"),
            ("m::next", "(str -> ['e] 'a) -> any -> ['e] 'a"),
        ],
    );
    assert_eq!(
        compile(src).run(&mut Vec::new(), 128).unwrap(),
        ["21", "\"hello\""]
    );
}

#[test]
fn only_reachable_paths_are_public_and_globs_preserve_identity() {
    let src = "mod outer:
    my mod hidden:
        pub f a b = b
    our mod util:
        pub apply f x = f x
    pub take f x = hidden::f f x
use outer::util::*
our lifted g z = apply g z
my id x = x
lifted id 2";
    check(
        src,
        &[
            ("outer::util::apply", APPLY),
            ("outer::take", "any -> 'a -> 'a"),
            ("lifted", APPLY),
        ],
    );
    assert_eq!(compile(src).run(&mut Vec::new(), 128).unwrap(), ["2"]);
}

#[test]
fn recursion_can_cross_module_boundaries_and_observations() {
    let src = "mod a:
    pub left f x b = if b: f x else: c::right f x true
1
mod c:
    pub right f x b = a::left f x b
my id x = x
a::left id 3 false";
    let t = "('a -> ['e] 'b) -> 'a -> bool -> ['e] 'b";
    check(src, &[("a::left", t), ("c::right", t)]);
    assert_eq!(compile(src).run(&mut Vec::new(), 128).unwrap(), ["1", "3"]);
}

#[test]
fn optional_calls_and_spreads_use_the_qualified_scheme() {
    let src = r#"mod r:
    pub add r = {..r,x:2}
    pub get {x=0} y = x
our missing () = r::get(5)
our supplied () = r::get(5,x=true)
our keep () = (r::add {x:"s",}).x
missing()
supplied()
keep()"#;
    check(
        src,
        &[
            ("r::add", "{x?: 'a, ..} -> {x: ('a | int), ..}"),
            ("r::get", "{x?: 'a} -> any -> ('a | int)"),
            ("missing", "() -> int"),
            ("supplied", "() -> int | bool"),
            ("keep", "() -> str"),
        ],
    );
    assert_eq!(
        compile(src).run(&mut Vec::new(), 128).unwrap(),
        ["0", "true", "\"s\""]
    );
}

#[test]
fn unused_bodies_report_lookup_errors_at_the_reference() {
    for (src, cause) in [
        (
            "mod secret:
    my apply f x = f x
our bad f x = secret::apply f x",
            Cause::Unknown("apply".into()),
        ),
        (
            "mod one:
    pub foo f x = f x
mod two:
    pub foo x y = y
use one::*
use two::*
our bad f x = foo f x",
            Cause::Ambiguous("foo".into()),
        ),
        (
            "mod x:
    pub f g x = typo g x
our h f x = x",
            Cause::Unknown("typo".into()),
        ),
        (
            "mod a:
    pub apply f x = f x
    pub bad g x = unknown::call g x",
            Cause::Unknown("unknown".into()),
        ),
        (
            "mod m:
    pub f x y = base
my start = m::f 1 2
my base=20+22
start",
            Cause::BeforeInitialization("base".into()),
        ),
    ] {
        let error = Prelude::standard()
            .unwrap()
            .compile_script(src.into())
            .err()
            .unwrap_or_else(|| panic!("accepted {src}"));
        assert_eq!(error.cause, cause);
    }
}

#[test]
fn absent_closed_standard_members_are_rejected_in_unused_bodies() {
    let prelude = Prelude::standard().unwrap();
    for path in [
        "std::data::list",
        "std::text::bytes",
        "std::time",
        "std::text::regex",
        "std::text::path",
    ] {
        for body in [
            format!("{path}::not_exported()"),
            format!("if true: 1 else: {path}::not_exported()"),
        ] {
            for end in ["", "\n7", "\nbad()"] {
                let source = format!("pub bad() = {body}{end}");
                let err = prelude.inspect_script(source.clone().into()).err().unwrap();
                assert_eq!(err.cause, Cause::Unknown("not_exported".into()));
                assert_eq!(&source[err.range.clone()], "::not_exported");
                assert_eq!(prelude.compile_script(source.into()).err().unwrap(), err);
            }
        }
    }
    let default = "pub bad {v = std::data::list::not_exported()} = v\n7";
    let error = prelude.compile_script(default.into()).err().unwrap();
    assert_eq!(error.cause, Cause::Unknown("not_exported".into()));
    assert_eq!(&default[error.range], "::not_exported");
    for (source, result) in [
        (
            "pub f() = std::data::list::map [1,2] (\\x -> x + 1)\nf()",
            "[2, 3]",
        ),
        (
            "pub f() = (std::time::duration { nanos: 7 }).nanos\nf()",
            "7",
        ),
        (
            "mod std:\n    pub mod data:\n        pub mod list:\n            pub not_exported() = 7\npub f() = std::data::list::not_exported()\nf()",
            "7",
        ),
    ] {
        let compiled = prelude.compile_script(source.into()).unwrap();
        assert_eq!(compiled.run(&mut Vec::new(), 100).unwrap(), [result]);
    }
}
