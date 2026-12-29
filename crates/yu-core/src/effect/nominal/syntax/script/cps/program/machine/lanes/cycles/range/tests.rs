use super::*;

fn check(src: &str, expected: &str, committed: usize) {
    let program = Prelude::standard()
        .unwrap()
        .compile_cps_program_at(src.into(), None)
        .unwrap();
    let mut report = Report::default();
    let bytes = execute::<false>(&program.0, 65536, &mut report, None).unwrap();
    assert_eq!(bytes, expected.as_bytes(), "{src}");
    assert_eq!(program.observe(65536).unwrap().0, bytes);
    assert_eq!(report.local_native_steps, committed, "{src}");
    for depth in [0, 1, 2, 8] {
        assert_eq!(
            program.run(depth),
            program.observe(depth).map(|r| r.0),
            "{src} at {depth}"
        );
    }
}

const RUN: &str = r#"my walk(n:int,x:int):int =
    if n == 0: x
    else: walk(n-1,x+2)
my sum initial =
    my $t = initial
    for i in -64..<80: &t = $t + walk(2,i)
    $t
say: sum 3
"#;

#[test]
fn no_prefix_is_published_on_overflow() {
    check(RUN, "1659\n", 144);
    check(
        &RUN.replace("sum 3", "sum 9223372036854775800"),
        "9223372036854777456\n",
        0,
    );
    check(
        &RUN.replace("walk(2,i)", "walk(2,i+9223372036854775800)"),
        "1328165573307087716859\n",
        0,
    );
    check(&RUN.replace("walk(2,i)", "walk(2,5)"), "1299\n", 144);
}

#[test]
fn different_captures_and_small_windows() {
    let src = r#"my descend(k:int,x:float):int =
    if k == 0: 0
    else if x > 2.0: k
    else: descend(k-1,x+1.0)
my total n =
    my $s = 0
    for i in 0..<n: &s = $s + descend(3,4.0*i/n)
    $s
say: total 16
say: total 32
say: total 128
say: total 192
"#;
    check(src, "33\n69\n285\n429\n", 320);
}

#[test]
fn hidden_actions_and_non_tail_recursion_do_not_commit() {
    let action = RUN.replace("if n == 0: x", "if n == 0:\n        say 91\n        x");
    check(&action, &("91\n".repeat(144) + "1659\n"), 0);
    check(
        r#"my fib n = if n < 2: n else: fib(n-1) + fib(n-2)
my sum initial =
    my $t = initial
    for i in -64..<80: &t = $t + fib(4)
    $t
say: sum 3
"#,
        "435\n",
        0,
    );
    let extra = RUN.replace(
        "&t = $t + walk(2,i)",
        "\n        &t = $t + walk(2,i)\n        &t = $t + 1",
    );
    check(&extra, "1803\n", 0);
}
#[test]
fn successive_rows_refresh_both_coordinates() {
    check(
        r#"my escape(cr:float,ci:float,x:float,y:float,i:int):int =
    if i == 50: 50
    else if x*x + y*y > 4.0: i
    else: escape(cr,ci,x*x-y*y+cr,2.0*x*y+ci,i+1)
my total n =
    my $s = 0
    for a in 0..<n:
        for b in 0..<n:
            &s = $s + escape(3.0*b/n - 2.0,2.0*a/n - 1.0,0.0,0.0,0)
    $s
say: total 32
"#,
        "17888\n",
        29 * 32,
    );
}

#[test]
fn range_list_does_not_wrap_its_last_elements() {
    let large = RUN
        .replace(
            "-64..<80",
            "[..(9223372036854775750..<9223372036854775894)]",
        )
        .replace("if n == 0: x", "if n == 0: (if x < 0: 1 else: 2)")
        .replace("n-1,x+2", "n-1,x");
    check(&large, "291\n", 0);
}

#[test]
fn carried_unordered_values_and_signed_zero_only_control_integer_results() {
    let src = r#"my classify(n:int,x:float):int =
    if n == 0:
        if x == x: 1
        else: 5
    else: classify(n-1,x-x)
my total y =
    my $s = 0
    for i in 0..<144: &s = $s + classify(2,y)
    $s
say: total 0.0
say: total (0.0/0.0)
say: total (1.0/0.0)
say: total (-0.0)
"#;
    check(src, "144\n720\n720\n144\n", 4 * 144);
    let zeros = src
        .replace("x == x", "1.0 / x < 0.0")
        .replace("n-1,x-x", "n-1,x*1.0");
    check(&zeros, "720\n720\n720\n144\n", 4 * 144);
}
