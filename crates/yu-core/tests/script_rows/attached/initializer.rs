//! A declaration can still acquire new inputs after an alias has been
//! initialized. Committing to the int dictionary would hide [right].
use super::*;

const HEADER: &str = "act right:
    our pulse: () -> int
role F 'a:
    type output
    type effects
    our a.f: [effects] output
impl F int {type output=int; type effects=[]; our x.f=22}
impl F float {type output=int; type effects=[right]; our x.f=right::pulse()}";

#[test]
fn resolve_after_opening_an_alias_or_a_stored_callback() {
    let prelude = Prelude::standard().unwrap();
    for (value, call) in [
        ("pick", "w"),
        ("\\p -> pick p", "w"),
        ("(pick,1)", "w.0"),
        ("{f:pick,}", "w.f"),
    ] {
        let defs = format!(
            "{HEADER}
my pick ((x,y))=(if true: x else: 1).f
my w={value}"
        );
        let bad = format!("{defs}\nour read (): [] int={call} (2.0,1)");
        let err = prelude
            .compile_script(bad.as_str().into())
            .err()
            .unwrap_or_else(|| panic!("{bad}"));
        assert_eq!(err.cause, Cause::InconsistentTypes, "{bad}");

        let good = format!(
            "{defs}
our read ()={call} (2.0,1)
our other ()={call} (1,2.0)
catch read (): right::pulse(),_ -> 73
other ()"
        );
        check(
            &good,
            &[("read", "() -> [right] int"), ("other", "() -> int")],
        );
        assert_eq!(
            compile(&good).run(&mut Vec::new(), 128).unwrap(),
            ["73", "22"]
        );
    }
}
