use super::*;
use std::cell::Cell;

thread_local! {
    pub(super) static OPEN: Cell<bool> = const { Cell::new(false) };
    pub(super) static PREPARED: Cell<usize> = const { Cell::new(0) };
    pub(super) static INITIALIZED: Cell<usize> = const { Cell::new(0) };
}

#[test]
fn read_each_header_once_and_evaluate_every_rhs_in_the_new_frame() {
    let lib = Prelude::standard().unwrap();
    let source = "my f x = {my y=x+1; my _=say y; my y=y+2; y}\nsay: (f 2,f 5,f 7)";
    PREPARED.set(0);
    INITIALIZED.set(0);
    let (code, _) = lib.inspect_at(source.into(), None).unwrap();
    let mut bytes = Vec::new();
    code.run(&mut bytes, 1024).unwrap();
    assert_eq!(String::from_utf8(bytes).unwrap(), "3\n6\n8\n(5, 8, 10)\n");
    assert_eq!(PREPARED.get(), 3);
    assert_eq!(INITIALIZED.get(), 9);
}

#[test]
fn compare_different_instantiations_restrictions_and_failures() {
    let lib = Prelude::standard().unwrap();
    for src in [
        "my f x = { my y=x; (y,x) }\nsay: (f 3,f true)",
        "my f x =\n    my y = [x]\n    my z = \\i -> y[i]\n    z 0\nsay: (f 1, f 2.5)",
        "my f x = { my y=x; my $z=y; &z=$z+1; $z }\nsay: (f 3,f 8)",
        "my f x = { my y=x; my z: int=y; z }\nsay: (f 1,f true)",
        "my f x = { my y=x; my _=say y; y+1 }\nsay: f true",
        "my f x = { my y=x; my z=abort \"fail\"; y }\nsay: f 3",
        "my f x = { my g = \\y -> (y,x); my h=g; (h true,h x) }\nsay: f 2",
        "my f x = { my a=[]; my b=a; my _=x; ([a,[1]], [b,[true]]) }\nsay: f 2",
        "my f x = { my z=x; my z=(z,false); my (a,b)=z; (b,a) }\nsay: f 1",
        "my f x = { my true=x; x }\nsay: f false",
    ] {
        let run = |open| {
            OPEN.set(open);
            let checked = lib.check_at(src.into(), None, true);
            let executed = lib.inspect_at(src.into(), None).map(|(script, types)| {
                let mut out = Vec::new();
                let result = script.run(&mut out, 1024);
                (types, format!("{result:?}"), out)
            });
            (checked, executed)
        };
        assert_eq!(run(true), run(false), "{src}");
    }
}
