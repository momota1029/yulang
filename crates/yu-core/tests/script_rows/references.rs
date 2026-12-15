use super::*;

#[test]
fn reads_expose_the_reference_row_and_local_aliases_discharge_it() {
    let src = "pub read &r = $r
pub alias x = {my $a=x; my &r = &a; read &r}
pub update () = {my $xs=[1,2]; &xs[1]=3; $xs}
alias 1
update()";
    check(
        src,
        &[
            ("read", "ref 'e 'a -> ['e] 'a"),
            ("alias", "'a -> 'a"),
            ("update", "() -> list int"),
        ],
    );
    assert_eq!(
        compile(src).run(&mut Vec::new(), 100).unwrap(),
        ["1", "[1, 3]"]
    );
}

#[test]
fn a_same_named_cell_cannot_discharge_an_escaped_reference() {
    check(
        "pub leak () = {my $x=0; &x}
pub caller () = {my $x=1; my &y = leak(); $y}
pub later () = {my $x=0; \\_ -> $x}",
        &[
            ("leak", "() -> ref '[&x] int"),
            ("caller", "() -> [&x] int"),
            ("later", "() -> any -> [&x] int"),
        ],
    );
}

#[test]
fn unused_code_checks_both_directions_of_the_reference_contents() {
    for source in [
        "pub useit &r = if $r: 1 else: 0\npub bad () = {my $x=1; useit &x}",
        "pub bad () = {my $x: int = 0; &x = true; $x}",
        "pub set &r = &r = true\npub bad () = {my $x: int = 0; set &x; $x}",
    ] {
        let prelude = Prelude::standard().unwrap();
        let d = prelude.inspect_script(source.into()).err().expect(source);
        assert_eq!(d.cause, Cause::InconsistentTypes, "{source}");
        assert_eq!(
            prelude
                .compile_script(source.into())
                .err()
                .expect(source)
                .cause,
            d.cause
        );
    }
}

#[test]
fn run_field_keeps_the_constructor_pure_and_the_read_effectful() {
    check(
        r"pub act ask:
    pub get: () -> int
pub make () = ref {run: \f -> { f (ask::get()); () }}
pub read () = (make()).get()",
        &[
            ("make", "() -> ref '[ask] int"),
            ("read", "() -> [ask] int"),
        ],
    );
    let src = r"pub both () = ref {run: \f -> {f true; f 7; ()}}
pub first () = (both()).get()
first()";
    check(
        src,
        &[
            ("both", "() -> ref '[] (int | bool)"),
            ("first", "() -> int | bool"),
        ],
    );
    assert_eq!(compile(src).run(&mut Vec::new(), 100).unwrap(), ["true"]);
}

#[test]
fn reading_escapes_before_storing_and_a_missed_callback_aborts() {
    let src = r"pub go () = {
        my $a = 0
        my &r = ref {run: \f -> {&a = f $a; &a = $a + 1}}
        &r = 41
        my observed = $r
        (observed,$a)
    }
go()";
    assert_eq!(
        compile(src).run(&mut Vec::new(), 100).unwrap(),
        ["(42, 42)"]
    );
    let ignored = compile(
        r"my r = ref {run: \_ -> ()}
r.get()",
    );
    assert!(
        matches!(ignored.run(&mut Vec::new(),100), Err(yu_core::effect::nominal::syntax::script::RunError::Abort(msg)) if &*msg=="ref.get: run returned without calling the callback")
    );
}

#[test]
fn run_field_and_update_share_the_contents_and_open_a_fresh_callback_row() {
    let src = r"pub act ask:
    pub get: () -> int
pub step &r f = (&r).update f
pub go () = {
    my $x = 1
    my &r = ref {run: \f -> &x = f $x}
    my change = (&x).run
    change (\_ -> 5)
    my first = $r
    step &r (\_ -> ask::get())
    (first,$x)
}
catch go(): ask::get(), k -> k 9";
    check(
        src,
        &[
            (
                "step",
                "ref 'e ('a | 'b) -> (('a | 'b) -> ['e1] 'b) -> ['e, 'e1] ()",
            ),
            ("go", "() -> [ask] (int, int)"),
        ],
    );
    assert_eq!(compile(src).run(&mut Vec::new(), 100).unwrap(), ["(5, 9)"]);
    for method in ["run", "update"] {
        let src = format!(r"pub bad () = {{my $x:int=1; (&x).{method} (\_ -> true); $x}}");
        let err = Prelude::standard()
            .unwrap()
            .inspect_script(src.into())
            .err()
            .unwrap();
        assert_eq!(err.cause, Cause::InconsistentTypes);
    }
}
