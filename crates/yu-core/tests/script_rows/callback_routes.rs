//! §5.4. A grant belongs to a crossing, not to a variable name.
use super::*;
use yu_core::effect::infer::Row;

fn swap(params: &str) -> String {
    format!(
        "act ask:
    our get: () -> int
    our more: () -> int
my left ()=ask::more()+1
my right ()=ask::more()+2
our h({params},x:[ask] _)=catch x:
    ask::get(), k -> h(g,f,k (f ()))
    ask::more(), j -> h(f,g,j 7)
our run ()=h(left,right,ask::get()*10000+ask::get()*100+ask::get())
my outer (x:[ask] _)=catch x: ask::more(),j -> outer (j 42)
outer (run ())"
    )
}

fn roots(source: &str) -> Vec<String> {
    compile(source).run(&mut Vec::new(), 256).unwrap()
}

#[test]
fn returning_to_a_granted_parameter_never_undoes_an_intermediate_denial() {
    for (params, a, b, escapes, value) in [
        ("f: () -> [ask] int,g", "[ask]", "", true, "84443"),
        ("f,g: () -> [ask] int", "", "[ask]", true, "434443"),
        (
            "f: _ -> [ask] int,g: () -> [_] _",
            "[ask]",
            "[_]",
            false,
            "80908",
        ),
        ("f: () -> [ask] _,g: _ -> int", "[ask]", "", true, "84443"),
    ] {
        let src = swap(params);
        let h = format!(
            "(() -> ['e{a}] int) -> (() -> ['e1{b}] int) -> 'a [ask, 'r] -> ['e, 'r, 'e1] 'a"
        );
        let run = if escapes {
            "() -> [ask] int"
        } else {
            "() -> int"
        };
        let decl = src.split_once("\nmy outer").unwrap().0;
        check(decl, &[("h", &h), ("run", run)]);
        assert_eq!(roots(&src), [value]);
        if escapes {
            let err = Prelude::standard()
                .unwrap()
                .compile_script(format!("{decl}\nrun ()").into())
                .err()
                .unwrap();
            assert!(matches!(err.cause, Cause::Unhandled(_)));
        }
    }
}

#[test]
fn only_the_common_parent_is_handled_on_every_trip() {
    let source = "act ask:
    our get: () -> int
    our more: () -> int
act other:
    our read: () -> int
my left ()=other::read() + ask::more()
my right ()=other::read() + ask::more()
our h(f: () -> [ask,other] int,g: () -> [other] int,x:[ask,other] _)=catch x:
    ask::get(), k -> h(g,f,k (f ()))
    other::read(), l -> h(f,g,l 1)
    ask::more(), j -> h(f,g,j 7)
our run ()=h(left,right,ask::get()*10000+ask::get()*100+ask::get())
my outer (x:[ask,other] _)=catch x: ask::more(),j -> outer (j 42)
outer (run ())";
    for grant in ["[ask,other]", "[_]"] {
        let src = source.replacen("[ask,other]", grant, 1);
        let ty = if grant == "[_]" {
            "[_]"
        } else {
            "[ask, other]"
        };
        let h = format!(
            "(() -> ['e{ty}] int) -> (() -> ['e1[other]] int) -> 'a [ask, other, 'r] -> ['e, 'r, 'e1] 'a"
        );
        check(&src, &[("h", &h), ("run", "() -> [ask] int")]);
        assert_eq!(roots(&src), ["84343"]);
        let script = compile(&format!("{src}\nour both ()=left ()"));
        let schemes = script.schemes();
        let raw = schemes[2]
            .1
            .activate(&[], &[Row::new()])
            .unwrap()
            .steps
            .remove(0);
        assert_eq!(raw.len(), 2);
        let protected: Row = raw
            .iter()
            .cloned()
            .map(|mut m| {
                m.weight = vec![1, -1];
                m
            })
            .collect();
        let exposed = schemes[1]
            .1
            .activate(&[], &[Row::new()])
            .unwrap()
            .steps
            .remove(0);
        assert_eq!(exposed.len(), 1);
        for i in 0..2 {
            let mut args = [Row::new(), Row::new()];
            args[i] = &raw | &protected;
            let call = schemes[0]
                .1
                .activate(&args, &[Row::new(), Row::new(), Row::new()])
                .unwrap();
            assert_eq!(call.steps, [Row::new(), Row::new(), &protected | &exposed]);
        }
    }
}

#[test]
fn an_earlier_denial_stays_with_its_closure_when_the_other_parameter_is_visible() {
    let src = "act ask:
    our get: () -> int
    our more: () -> int
my left ()=ask::more()+1
my right ()=ask::more()+2
our h(f: () -> [ask] int,g: () -> [ask] int,x:[ask] _)=catch x:
    ask::get(), k -> h(g,f,k (f ()))
    ask::more(), j -> h(f,g,j 7)
my relay u=h(u,right,ask::get()*10000+ask::get()*100+ask::get())
our run ()=relay left
my outer (x:[ask] _)=catch x: ask::more(),j -> outer (j 42)
outer (run ())";
    assert_eq!(roots(src), ["430943"]);
}

#[test]
fn three_way_rotation_and_repeated_shots_preserve_old_and_new_callbacks() {
    let cycle = r"act ask:
    our get: () -> int
    our more: () -> int
my left ()=ask::more()+1
my right ()=ask::more()+2
our h(f: () -> [ask] int,g: () -> [_] int,w,x:[ask] _)=catch x:
    ask::get(), k -> h(g,w,f,k (f ()))
    ask::more(), j -> h(f,g,w,j 7)
our run ()=h(left,right,(\_ -> ask::more()+3),ask::get()*1000000+ask::get()*10000+ask::get()*100+ask::get())
my outer (x:[ask] _)=catch x: ask::more(),j -> outer (j 42)
outer (run ())";
    assert_eq!(roots(cycle), ["8094543"]);
    let branches = "act ask:
    our get: () -> int
    our more: () -> int
my left ()=ask::more()+1
my right ()=ask::more()+2
our h(f: () -> [ask] int,g,x:[ask] _)=catch x:
    ask::get(), k -> h(g,f,k (f ())) + h(f,g,k (f ()))
    ask::more(), j -> h(f,g,j 7)
our run ()=h(left,right,ask::get()*100+ask::get())
my outer (x:[ask] _)=catch x: ask::more(),j -> outer (j 42)
outer (run ())";
    assert_eq!(roots(branches), ["3304"]);
    let repeated = "act ask:
    our get: () -> int
    our more: () -> int
my left ()=ask::more()+1
my right ()=ask::more()+2
our h(f: () -> [ask] int,g,x:[ask] _)=catch x:
    ask::get(), k -> h(g,f,k (f ()))
    ask::more(), j -> h(f,g,j 7) + h(f,g,j 8)
our run ()=h(left,right,ask::get()*100+ask::get())
my outer (x:[ask] _)=catch x: ask::more(),j -> outer (j 42)
outer (run ())";
    assert_eq!(roots(repeated), ["1788"]);
}
