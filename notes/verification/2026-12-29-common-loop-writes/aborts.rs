//! Exercise failed writes with the system allocator and without tracing.
use yu_core::effect::nominal::syntax::{Prelude, script::RunError};

fn main() {
    let lib = Prelude::standard().unwrap();
    for (start, zero, message) in [
        ("(-1)", 33001, "index -1 out of bounds for length 33000"),
        ("0", 33001, "index 33000 out of bounds for length 33000"),
        ("0", 33000, "division by zero"),
        ("3", 32999, "division by zero"),
    ] {
        let src = format!(
            r#"my $out = (0..<33000).map: \i -> i+i
say "before"
for i in {start}..<33002:
    if i < 1: &out[i] = i
    else: &out[i] = builtin::int_div 40 ({zero}-i)
say "after""#
        );
        let program = lib.compile_cps_program_at(src.into(), None).unwrap();
        let mut out = Vec::new();
        let result = program.run_to(&mut out, 65536);
        assert!(matches!(result, Err(RunError::Abort(ref m)) if m.as_ref() == message));
        assert_eq!(out, b"before\n");
    }
}
