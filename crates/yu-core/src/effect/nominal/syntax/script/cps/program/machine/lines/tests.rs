use super::*;

fn check(src: &str, expected: &str, done: usize) {
    use crate::effect::nominal::syntax::script::RunTarget;
    Prelude::standard()
        .unwrap()
        .run_selected(src.into(), None, false, true, |target| {
            let RunTarget::Registers(program) = target else {
                panic!("expected the register VM")
            };
            let mut report = Report::default();
            let result = execute::<false>(&program.0, 1024, &mut report, None).unwrap();
            assert_eq!(result, expected.as_bytes());
            // Tracing deliberately retains the individual calls.
            assert_eq!(program.observe(1024).unwrap().0, result);
            assert_eq!(report.reduced, done);
            Ok(Vec::new())
        })
        .unwrap();
}

#[test]
fn promotion_after_a_store_restarts_only_the_uncommitted_row() {
    let source = r#"my input i = if i == 0: ("ROWS", 1) else: ("", 2)
my $bins = [(0, 0), (0, 0)]
my before = $bins
my number (s: str) = case s.to_int:
    just n -> n
    nil -> builtin::abort "invalid"
my step (count, total) (line: str) =
    if line == "": (count, total)
    else: case line.split_once "|":
        nil -> builtin::abort "missing"
        just (key, value) ->
            my k = number key
            my v = number value.trim_end
            if v < 3: (count, total)
            else:
                my (n, s) = $bins[k]
                &bins[k] = (n+1, s+v)
                (count+1, total+v)
say (std::io::file::fold_chunk_lines 0 input (0, 0) step)
say ($bins, before)
"#;
    let rows = r"0|2\n0|3\r\n".repeat(10) + r"1|9223372036854775807\n0|4";
    check(
        &source.replace("ROWS", &rows),
        "(12, 9223372036854775841)\n([(11, 34), (1, 9223372036854775807)], [(0, 0), (0, 0)])\n",
        20,
    );
}

#[test]
fn a_failed_decimal_guard_resumes_at_the_nil_arm() {
    let source = r#"my input i = if i == 0: ("ROWS", 1) else: ("", 2)
my add total (line: str) = case line.trim_end.to_int:
    just n -> total + n
    nil -> total - 1
say (std::io::file::fold_chunk_lines 0 input 0 add)"#;
    let rows = r"3\n".repeat(18);
    check(&source.replace("ROWS", &rows), "53\n", 18);
    check(&source.replace("ROWS", &(rows + r"abc\n4\n")), "56\n", 18);
}
