//! Fixed layouts can survive more than one iteration and traversal.
use super::*;

#[test]
fn nested_rows_feed_a_second_map_and_fold_on_the_visible_window() {
    let r = trial(
        &format!(
            "{ROWS}{}",
            r"my ys = xs.map: \(x,y) -> [(x+y,y),(x,x+y)]
my trim items = case items:
    [_,..inside,_] -> inside
    _ -> []
my unpack row =
    my (a,b) = row[0]
    my (c,d) = row[1]
    (a+c, b+d)
my zs = (trim (trim ys)).map unpack
say: (ys[0], ys[130], zs.fold 1 \s (x,y) -> s+x*7+y)"
        ),
        &format!(
            "([(1, 1), (0, 1)], [(261, 131), (130, 261)], {})\n",
            1 + (2..129).map(|i| (3 * i + 1) * 7 + 3 * i + 2).sum::<i32>()
        ),
    );
    assert_eq!(r.ssa_steps, 131 + 127 + 127);
}

#[test]
fn records_with_different_key_orders_rebind_at_one_consumer() {
    let r = trial(
        &format!(
            "{ROWS}{}",
            r"my first = xs.map: \(x,y) -> {left:x,right:y}
my second = xs.map: \(x,y) -> {right:x,left:y}
my read rows = rows.fold 0 \s row -> s+row.left-row.right
say: (read first, read second, read first, second[12].left)"
        ),
        "(-131, 131, -131, 13)\n",
    );
    assert_eq!(r.ssa_steps, 5 * 131);
}

#[test]
fn retaining_a_nested_row_after_an_overflow_retries_all_rows() {
    let r = trial(
        &format!(
            "{ROWS}{}",
            r"my ys = xs.map: \(x,y) -> {point:[(x,y)], n:y+9223372036854775677}
say: (ys[0].point,ys[130].n)"
        ),
        "([(0, 1)], 9223372036854775808)\n",
    );
    assert_eq!((r.ssa_steps, r.ssa_rollbacks), (0, 1));
}

#[test]
fn singleton_rows_remain_independent_when_updated() {
    let r = trial(
        &format!(
            "{ROWS}{}",
            r"my ys = xs.map: \p -> [p]
my run rows =
    my $t = rows
    &t[8] = [(70,71)]
    ($t[8], rows[8])
say: (run ys, ys[8])"
        ),
        "(([(70, 71)], [(8, 9)]), [(8, 9)])\n",
    );
    assert_eq!(r.ssa_steps, 131);
}

#[cfg(all(feature = "jit", target_arch = "x86_64", target_os = "linux"))]
#[test]
fn native_three_word_rows_retain_the_first_and_last_fields() {
    let src = r"my xs = (0..<32768).map: \i -> (i,i+1)
my ys = xs.map: \(x,y) -> {point:[(y,x)], n:x+y}
say: (ys[0].point, ys[32767].point, ys[32767].n)";
    let p = Prelude::standard()
        .unwrap()
        .compile_cps_program_at(src.into(), None)
        .unwrap();
    for _ in 0..2 {
        let (out, r) = p.evaluate_ssa(65536).unwrap();
        assert_eq!(out, b"([(1, 0)], [(32768, 32767)], 65535)\n");
        assert_eq!(r.ssa_native_steps, 65536);
    }
}

#[test]
fn internal_range_expansion_still_supports_a_nested_fold() {
    let r = trial(
        &format!(
            "{ROWS}{}",
            r"my ys = xs.map: \(x,y) -> (x, (0..<2).fold y \s i -> s+i)
say: (ys[0],ys[130])"
        ),
        "((0, 2), (130, 132))\n",
    );
    assert_eq!(r.ssa_steps, 131);
}

#[test]
fn a_change_in_row_width_never_exposes_the_private_prefix() {
    let r = trial(
        &format!(
            "{ROWS}{}",
            r"my ys = xs.map: \(x,y) -> if x < 130: [x] else: [x,y]
say: (ys[0],ys[129],ys[130])"
        ),
        "([0], [129], [130, 131])\n",
    );
    assert_eq!(r.ssa_steps, 131);
}

#[test]
fn a_cut_inside_a_record_map_drops_every_pending_row() {
    let src = send(131, 141)
        .replace("-> out::give (x+y)", "-> {item:[(y,x)],n:out::give (x+y)}")
        .replace("s+x\nmy total", "s+x.n\nmy total");
    let r = trial(&src, "70\n");
    assert_eq!((r.ssa_requests, r.ssa_stops), (71, 1));
}

#[test]
fn element_conversions_still_reach_the_second_level() {
    trial(
        &format!(
            "{ROWS}{}",
            r"my ys = xs.map: \(x,y) -> [x,y]
my read (rows: list (list float)) = rows[129]
say: read ys"
        ),
        "[129.0, 130.0]\n",
    );
}

#[cfg(all(feature = "jit", target_arch = "x86_64", target_os = "linux"))]
#[test]
fn native_row_with_sixteen_words_stays_inside_its_output() {
    let src = r"my xs = (0..<32768).map: \i -> (i,i+1)
my ys = xs.map: \(x,y) -> [y,x,x,x,x,y,y,x,y,x,y,x,y,x,y,x]
say: (ys[0][0], ys[1][15], ys[32767][0], ys[32767][15])";
    let p = Prelude::standard()
        .unwrap()
        .compile_cps_program_at(src.into(), None)
        .unwrap();
    let (out, r) = p.evaluate_ssa(65536).unwrap();
    assert_eq!(out, b"(1, 1, 32768, 32767)\n");
    assert_eq!(r.ssa_native_steps, 65536);
}
