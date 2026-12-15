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
