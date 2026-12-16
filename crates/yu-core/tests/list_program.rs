#![cfg(feature = "syntax")]

use yu_core::{
    effect::nominal::syntax::{Cause, Diagnostic, Prelude},
    fatal::Exit,
    interval::list::program::{Argument, Atom, Image, Library},
};

fn compile(src: &str, lib: &Library) -> Result<Image, Diagnostic> {
    Prelude::standard().unwrap().compile_lists(src.into(), lib)
}

fn num(n: usize) -> Atom {
    Atom::Num(n.into())
}

fn ids() -> Library {
    let mut lib = Library::default();
    assert!(lib.link("int", "user_id", |x| {
        let Atom::Num(n) = x else {
            panic!("expected int")
        };
        Exit::Return(Atom::Num(n + 100))
    }));
    lib
}

#[test]
fn bare_empty_list_is_generalized_and_instantiated_per_use() {
    let src = "my e = []\nmy a: list int = e\nmy b: list str = e\nb";
    let img = compile(src, &Library::default()).unwrap();
    assert_eq!(img.result(), 1);
    assert_eq!(img.code().len(), 2);
    assert_eq!(img.code()[0].parameter, Argument::Expected("int".into()));
    assert_eq!(img.code()[1].parameter, Argument::Expected("str".into()));
    assert!(!img.generalized());
    assert_eq!(img.run(), Exit::Return(vec![]));
    for s in ["[]", "my e = []\ne", "my a: list int = e\nmy e = []\ne"] {
        assert!(compile(s, &Library::default()).unwrap().generalized());
    }
}

#[test]
fn the_same_empty_result_of_a_call_is_monomorphic() {
    let lib = Library::default();
    let f = "my empty x = []\nmy e = empty 1";
    let single = compile(&format!("{f}\ne"), &lib).unwrap();
    assert!(!single.generalized());
    let s = format!("{f}\nmy a: list int = e\nmy b: list str = e\nb");
    let err = compile(&s, &lib).unwrap_err();
    assert_eq!(err.cause, Cause::InconsistentTypes);
    assert_eq!(s[err.range].trim(), ": list str");
    let separate = "my empty x = []\nmy a: list int = empty 1\nmy b: list str = empty 1\na";
    assert_eq!(compile(separate, &lib).unwrap().code().len(), 2);
}

#[test]
fn late_annotation_converts_once_at_the_original_site() {
    use std::sync::atomic::{AtomicUsize, Ordering};
    static CALLS: AtomicUsize = AtomicUsize::new(0);
    let mut lib = Library::default();
    assert!(lib.link("int", "box_id", |v| {
        CALLS.fetch_add(1, Ordering::Relaxed);
        Exit::Return(v)
    }));
    assert!(!lib.link("int", "box_id", |_| panic!("duplicate")));
    let src = "my xs = [1]\nmy ys = xs\nmy zs: list box_id = ys\nmy zs: list box_id = zs\nxs";
    let image = compile(src, &lib).unwrap();
    assert_eq!(image.code().len(), 1);
    let plan = &image.code()[0];
    assert_eq!(plan.parameter, Argument::Expected("box_id".into()));
    assert_eq!(&src[plan.items[0].site.clone()], "1");
    assert!(plan.items[0].converts());
    assert_eq!(CALLS.load(Ordering::Relaxed), 0);
    assert_eq!(image.run(), Exit::Return(vec![num(1)]));
    assert_eq!(CALLS.load(Ordering::Relaxed), 1);
}

#[test]
fn conflict_rejects_in_both_orders_without_recasting_a_list() {
    let lib = ids();
    for (t, u) in [("int", "user_id"), ("user_id", "int")] {
        let s = format!("my xs = [1]\nmy ys = xs\nmy a: list {t} = ys\nmy b: list {u} = xs\na");
        assert_eq!(
            compile(&s, &lib).unwrap_err().cause,
            Cause::InconsistentTypes
        );
    }
    let bad = "my f x = [1, x]\nmy a = f true\nmy b: list user_id = a\na";
    let e = compile(bad, &lib).unwrap_err();
    assert_eq!(e.cause, Cause::InconsistentTypes);
    assert_eq!(bad[e.range].trim(), "x");
}

#[test]
fn generalized_builder_retains_sites_but_separates_calls() {
    let s = "my a = f \"x y\"\nmy f x = [1, x, x]\nmy b = f 2\nmy b: list user_id = b\nb";
    let image = compile(s, &ids()).unwrap();
    assert_eq!(image.code().len(), 2);
    let [a, b] = image.code() else { unreachable!() };
    assert_eq!(
        a.parameter,
        Argument::Union(vec!["str".into(), "int".into()])
    );
    assert!(a.items.iter().all(|i| !i.converts()));
    assert_eq!(a.items[1].value.as_ref(), &Atom::Text("x y".into()));
    assert_eq!(b.parameter, Argument::Expected("user_id".into()));
    assert_eq!(a.items[1].site, b.items[1].site);
    assert_ne!(a.site, b.site);
    assert_eq!(
        image.run(),
        Exit::Return(vec![num(101), num(102), num(102)])
    );
}

#[test]
fn later_computations_still_abort_in_source_order() {
    let mut lib = Library::default();
    assert!(lib.link("int", "reject", |a| {
        let Atom::Num(n) = a else { unreachable!() };
        Exit::Abort(format!("bad {n}").into())
    }));
    let s = "my e = [0]\nmy f x = [x, 2]\nmy a: list reject = f 1\nmy b: list reject = [3]\ne";
    assert_eq!(compile(s, &lib).unwrap().run(), Exit::Abort("bad 1".into()));
}

#[test]
fn shadowing_a_computation_with_a_scheme_does_not_rebind_prior_uses() {
    let s = "my e = [1]\nmy first = e\nmy e = []\nmy b: list str = e\nmy a: list user_id = first\nfirst";
    let img = compile(s, &ids()).unwrap();
    assert_eq!(img.result(), 0);
    assert_eq!(img.run(), Exit::Return(vec![num(101)]));
}

#[test]
fn literals_eof_and_invalid_inputs() {
    let mut lib = Library::default();
    lib.declare("frac");
    let s = "my q: list frac = []\n[1, true, \"abc\", 1.25, 1]";
    let img = compile(s, &lib).unwrap();
    assert_eq!(
        img.run(),
        Exit::Return(vec![
            num(1),
            Atom::Bit(true),
            Atom::Text("abc".into()),
            Atom::Float(1.25),
            num(1)
        ])
    );
    for s in [
        "my a = b\nmy b = [1]\na",
        "my a: list missing = []\na",
        "my e = [x]\ne",
        "my a: list int = [true]\na",
        "my a: list str = [\"x\", 1]\na",
    ] {
        assert!(compile(s, &lib).is_err(), "{s}");
    }
}

#[test]
fn escaped_content_is_never_silently_dropped() {
    let lib = Library::default();
    let escaped = compile(r#"["a\nb"]"#, &lib).unwrap();
    assert_eq!(escaped.run(), Exit::Return(vec![Atom::Text("a\nb".into())]));
    let p = compile(r#"["abc", " x y "]"#, &lib).unwrap();
    assert_eq!(
        p.run(),
        Exit::Return(vec![Atom::Text("abc".into()), Atom::Text(" x y ".into())])
    );
}
