use super::*;

fn check(src: &str, expected: &str, done: usize, fused: usize) {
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
            assert_eq!(report.grouped_steps, fused);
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
            if k < 0 or k > 1: builtin::abort "key"
            else if v < 3: (count, total)
            else:
                my (n, s) = $bins[k]
                &bins[k] = (n+1, s+v)
                (count+1, total+v)
say (std::io::file::fold_chunk_lines 0 input (0, 0) step)
say ($bins, before)
"#;
    let rows = r"0|2\n0|3\r\n".repeat(10) + r"1|9223372036854775807\n0|4";
    let source = source.replace("ROWS", &rows);
    let expected =
        "(12, 9223372036854775841)\n([(11, 34), (1, 9223372036854775807)], [(0, 0), (0, 0)])\n";
    // A snapshot requires copy-on-write on the first selected row.
    check(&source, expected, 20, 1);
    let unique = source.replace("before = $bins", "before = [(0, 0), (0, 0)]");
    check(&unique, expected, 20, 20);
}

#[test]
fn a_failed_decimal_guard_resumes_at_the_nil_arm() {
    let source = r#"my input i = if i == 0: ("ROWS", 1) else: ("", 2)
my add total (line: str) = case line.trim_end.to_int:
    just n -> total + n
    nil -> total - 1
say (std::io::file::fold_chunk_lines 0 input 0 add)"#;
    let rows = r"3\n".repeat(18);
    check(&source.replace("ROWS", &rows), "53\n", 18, 0);
    check(
        &source.replace("ROWS", &(rows + r"abc\n4\n")),
        "56\n",
        18,
        0,
    );
}

#[test]
fn column_order_and_reversed_tests_select_the_actual_increments() {
    let source = r#"my input i = if i == 0: ("ROWS", 1) else: ("", 2)
my number (s: str) = case s.to_int:
    just n -> n
    nil -> builtin::abort "bad"
my add (a,b) (line: str) =
    if line == "": (a,b)
    else: case line.split_once ":":
        nil -> builtin::abort "bad"
        just (x,y) ->
            my r = number y.trim
            my l = number x
            if 7 > r: (a+2,b)
            else: (a+l,b+r)
say (std::io::file::fold_chunk_lines 0 input (1,3) add)"#;
    let rows = r"1:4\n8:7\r\n".repeat(10);
    check(&source.replace("ROWS", &rows), "(101, 73)\n", 20, 20);
    let more = rows + r"2:+8\n9:10\n";
    check(&source.replace("ROWS", &more), "(112, 91)\n", 22, 20);
}

#[test]
fn a_discarded_addition_must_still_check_overflow() {
    // The last instruction returns the original pair even though the
    // intermediate addition requires a wider integer for this input.
    let mut plan = Plan {
        texts: vec!["", ",", "", ""],
        fields: Vec::new(),
        outputs: Vec::new(),
        words: vec![i64::MAX, 0, 0, 0],
        code: vec![
            Action::Partition(0, 1, 2),
            Action::Decimal(2, 2),
            Action::Binary(0, Arithmetic::Add, 2, 3),
            Action::Finish([0, 1], None),
        ],
    };
    let (block, _) = TextBlock::default().advance(&"1,2\n".into()).unwrap();
    assert_eq!(plan.aggregate(&block, &mut []), 0);
    assert!(plan.step("1,2\n", &mut []).is_none());
    assert_eq!(&plan.words[..2], &[i64::MAX, 0]);
}

#[test]
fn folded_fields_keep_empty_columns_and_retry_the_first_failed_row() {
    let source = r#"my add (s: str) = (s.split "|").fold 0 \t row ->
    my xs = row.split ":"
    if xs[0] == "a":
        case ((xs[2]).split "=")[1].to_int:
            just v -> t + v
            nil -> t - 1
    else: t
say (add "ROWS")"#;
    let rows = "a::x=5|b|".repeat(10);
    check(&source.replace("ROWS", &rows), "50\n", 21, 0);
    check(
        &source.replace("ROWS", &(rows + "a::x=abc|a::x=4")),
        "53\n",
        20,
        0,
    );
}

#[test]
fn folded_line_view_includes_the_empty_row_after_crlf() {
    let source = r#"say: "ROWS".lines.fold 0 (\n line -> if line == "": n + 1 else: n + 2)"#;
    check(&source.replace("ROWS", &r"x\r\n".repeat(18)), "37\n", 19, 0);
}

fn rendered(src: &str, expected: &str, mapped: usize) {
    let (script, program) = Prelude::standard()
        .unwrap()
        .compile_cps_at(src.into(), None)
        .unwrap();
    let mut out = Vec::new();
    script
        .run_with_host(
            &mut out,
            1024,
            crate::effect::nominal::syntax::script::Host::Preview,
        )
        .unwrap();
    assert_eq!(out, expected.as_bytes());
    let mut report = Report::default();
    let actual = execute::<false>(&program.0, 1024, &mut report, None).unwrap();
    assert_eq!(actual, out);
    assert_eq!(program.observe(1024).unwrap().0, out);
    assert_eq!(report.mapped, mapped);
}

#[test]
fn formatted_maps_choose_only_the_selected_fragments() {
    let src = r#"my item i = "日:"+(if std::int::mod i 3 == 0: "一" else: "二")+":"+(std::int::mod (i*13) 17).show+"!"
my rows=(0..<68).map item
say: rows.join "|"
say: rows[67]"#;
    let rows = (0..68)
        .map(|i| {
            format!(
                "日:{}:{}!",
                if i % 3 == 0 { "一" } else { "二" },
                i * 13 % 17
            )
        })
        .collect::<Vec<_>>();
    rendered(src, &format!("{}\n{}\n", rows.join("|"), rows[67]), 68);
}

#[test]
fn overflow_drops_the_partial_text_block() {
    let src = r#"my item i = "x="+(9223372036854775770+i).show
my rows=(0..<64).map item
say: rows[0]
say: rows[63]"#;
    rendered(src, "x=9223372036854775770\nx=9223372036854775833\n", 0);
}

#[test]
fn a_stateful_formatter_runs_once_per_element() {
    rendered(
        r#"my $seen = 0
my rows = (0..<48).map: \i ->
    &seen += 1
    "n=" + ($seen+i).show
say: (rows[47], $seen)"#,
        "(n=95, 48)\n",
        0,
    );
}

#[test]
fn early_columns_can_be_revisited_and_do_not_leak_to_another_row() {
    let mut xs = Columns::default();
    xs.start("0,1,2,3,4,5", ",");
    assert_eq!(xs.get(1), Some("1"));
    assert_eq!(xs.rest, Some("2,3,4,5"));
    assert_eq!(xs.get(0), Some("0"));
    for (row, separator) in [
        ("x,,z,", ","),
        ("", ","),
        (",", ","),
        ("abc", ""),
        ("a\r\nb\n", "\n"),
        ("one \u{301} two", " "),
        ("a雪b雪", "雪"),
        ("a::b::c", "::"),
        ("a=2", "="),
        ("a,b,c,d,e,f", ","),
    ] {
        let mut expected = Vec::new();
        if !primitive::split_with(row, separator, |x| expected.push(x)) {
            expected.push(row);
        }
        xs.start(row, separator);
        for i in [1, 0, 3, 1, 4, usize::MAX, 0, 5, 2] {
            assert_eq!(xs.get(i), expected.get(i).copied(), "{row:?} at {i}");
        }
    }
}
