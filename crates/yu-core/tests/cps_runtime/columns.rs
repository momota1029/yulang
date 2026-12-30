//! Ordered reads can share a traversal only across immutable inputs.
use super::*;

#[path = "columns/computed.rs"]
mod computed;

#[test]
fn a_short_packed_selection_keeps_both_ends_and_skips_empty_partitions() {
    let mut before = 0;
    for size in [0, 15, 16, 17, 127, 255, 256] {
        let expected = (0..size).filter(|&i| i < 2 || i > 11).collect::<Vec<_>>();
        let report = check(
            &format!(
                r#"my xs = (0..<521).map: \i -> 520-i
my ys = xs.fold []: \a x -> if x < {size}: a+[x] else: a
say: ys.fold []: \a x -> if x < 2 or x > 11: a+[x] else: a"#
            ),
            &format!("{:?}\n", expected.into_iter().rev().collect::<Vec<_>>()),
        );
        if size == 0 {
            before = report.grouped_steps;
        }
        assert_eq!(
            report.grouped_steps - before,
            if size < 16 { 0 } else { size },
            "size {size}",
        );
    }
}

#[test]
fn boolean_columns_keep_their_type_and_the_absorbing_bit() {
    let report = check(
        r#"my xs = (0..<521).map: \i -> i < 517
my ys = xs.map: \b -> not b
my all = xs.fold true: \s b -> s and b
my any = ys.fold false: \s b -> s or b
say (all,any,xs[517],ys[516],ys[518])
say: xs.fold false: \s b -> s and b
say: ys.fold true: \s b -> s or b
say: builtin::length: [true]+xs+[false]"#,
        "(false, true, false, false, true)\nfalse\ntrue\n523\n",
    );
    assert!(report.grouped_steps >= 6 * 480);
}

#[test]
fn short_circuiting_a_boolean_fold_still_skips_a_late_abort() {
    check(
        r#"my test i =
    if i==500: builtin::abort "skipped"
    i<491
say: (0..<521).fold true: \ok i -> ok and test i"#,
        "false\n",
    );
}

#[test]
fn captured_columns_are_rebound_for_each_invocation_and_each_shape() {
    let mut expected = String::new();
    for k in [2_i64, -3] {
        let dot = (7..35001).map(|i| (k * i) * (i + 1)).sum::<i64>();
        expected.push_str(&format!("{dot}.0\n"));
    }
    let src = r#"my run k =
    my xs = (0..<35001).map: \i -> 1.0*i*k
    my ys = (0..<35001).map: \i -> i+1
    say: (7..<35001).fold 0.0: \s i -> s+xs[i]*ys[i]
run 2
run (-3)"#;
    let lib = Prelude::standard().unwrap();
    let p = lib.compile_cps_program_at(src.into(), None).unwrap();
    let (out, t) = p.observe(65536).unwrap();
    assert_eq!(out, expected.as_bytes());
    assert_eq!(p.run(65536).unwrap(), out);
    assert_eq!(t.reduced, 2 * 34994);
    #[cfg(all(feature = "jit", target_pointer_width = "64"))]
    assert!(t.native_steps >= 2 * (34994 + 34950), "{t:?}");
}

#[test]
fn global_columns_and_nonmonotone_indices_keep_repeated_reads() {
    let mut expected = String::new();
    let ys = (0..523)
        .map(|i| if i < 301 { 51 } else { 522 - i })
        .map(|i| i * 7 - 15)
        .collect::<Vec<_>>();
    expected.push_str(&format!("{ys:?}\n{}\n", ys.iter().fold(2, |a, x| x - a)));
    let t = check(
        r#"my data = (0..<523).map: \i -> i*7-15
my ids = (0..<523).map: \i -> if i<301: 51 else: 522-i
say: ids.map: \i -> data[i]
say: ids.fold 2: \a i -> data[i]-a"#,
        &expected,
    );
    assert_eq!(t.reduced, 523);
    assert!(t.mapped >= 523 * 2);
}

#[test]
fn a_checked_inner_tuple_can_receive_indexed_terms() {
    let t = check(
        r#"my move (s,t) (x:float) = (s+x,t+s)
my xs = (0..<521).map: \i -> 0.25*i
my ys = (0..<521).map: \i -> 4.0+i*0.0
my step a i = move a: xs[i]*ys[i]
say: (0..<521).fold (0.0,0.0) step"#,
        "(135460.0, 23434580.0)\n",
    );
    assert_eq!(t.reduced, 521);
}

#[test]
fn a_bad_index_on_an_unselected_arm_is_silent() {
    let t = check(
        r#"my xs = (0..<518).map: \i -> i*2
say: ((-4)..<521).fold 0: \s i -> if i < 0 or i > 517: s else: s+xs[i]"#,
        "267806\n",
    );
    assert_eq!(t.reduced, 0);
}

#[test]
fn a_curried_tuple_stage_can_read_a_column_after_destructuring() {
    let t = check(
        r#"my xs = (0..<521).map: \i -> i+1
my step (s,n) i = (s+xs[i],n+1)
say: (0..<521).fold (0,0) step"#,
        "(135981, 521)\n",
    );
    assert_eq!(t.reduced, 521);
    assert!(t.grouped_steps >= 521);
}

#[test]
fn selection_keeps_the_prefix_and_the_order_of_transformed_items() {
    let expected = [9, 8]
        .into_iter()
        .chain((0..523).filter(|&i| i < 2 || i > 509).map(|i| 2 * i + 1))
        .collect::<Vec<_>>();
    let t = check(
        r#"my bits = (0..<523).map: \i -> i<2 or i>509
my pick ids i = if bits[i]: ids+[2*i+1] else: ids
my start = [9,8]
say: (0..<523).fold start pick
say start
my none ids i = if i<0: ids+[i] else: ids
say: (0..<523).fold [] none"#,
        &format!("{expected:?}\n[9, 8]\n[]\n"),
    );
    assert_eq!(t.reduced, 1046);
}

#[test]
fn selection_discards_the_partial_result_on_overflow() {
    let t = check(
        r#"my pick ids i =
    if i<519: ids
    else: ids+[i+9223372036854775807]
say: (0..<521).fold [2] pick"#,
        "[2, 9223372036854776326, 9223372036854776327]\n",
    );
    assert_eq!(t.reduced, 0);
}

#[test]
fn an_append_that_observes_a_prior_append_keeps_its_list() {
    let t = check(
        r#"my step ids i =
    if builtin::length ids < 4: ids+[i]
    else: ids
say: (0..<521).fold [43] step"#,
        "[43, 0, 1, 2]\n",
    );
    assert_eq!(t.reduced, 0);
}

#[test]
fn a_final_write_carries_the_cell_through_both_arms() {
    let t = check(
        r#"my run xs =
    my $best = 0.0
    for x in xs:
        if x < 0.0: builtin::abort "negative"
        if x > 0.0 and ($best == 0.0 or x < $best): &best = x
    say $best
run: (0..<521).map: \i -> if i<6: 0.0 else: 521.0-i"#,
        "1.0\n",
    );
    assert_eq!(t.checked_steps, 521);
}

#[test]
fn the_first_write_returns_to_the_same_item_even_in_a_later_window() {
    let t = check(
        r#"my run n keep =
    my $found = n
    for i in 0..<n:
        if not (keep i):
            &found = i
            last
    say $found
my flags = (0..<4401).map: \i -> i<4123
run 4401: \i -> flags[i]
run 521: \i -> flags[i]
run 521: \i -> i>0"#,
        "4123\n521\n0\n",
    );
    assert_eq!(t.checked_steps, 4123 + 521);
}

#[test]
fn failed_search_and_failed_fold_keep_state_and_order() {
    let t = check(
        r#"my run xs =
    my $found = 0
    for i in 0..<521:
        if xs[i] > 490:
            &found = i
            last
    my $total = 9223372036854775805
    for i in 0..<521:
        if i>516: &total = $total + 1
    say ($found,$total)
run: (0..<500).map: \i -> i+1"#,
        "(490, 9223372036854775809)\n",
    );
    assert_eq!(t.checked_steps, 0);
}

#[test]
fn an_intermediate_store_can_change_a_later_read() {
    check(
        r#"my run n =
    my $s = 0
    my $t = 0
    for i in 0..<n:
        &s = $s + 1
        &t = $t + $s
    say ($s,$t)
run 521"#,
        "(521, 135981)\n",
    );
}

#[test]
fn a_closed_numeric_map_does_not_wait_for_a_mixed_callback() {
    let t = check(
        r#"my square (x:float) = x*x
my xs = (0..<521).map: \i -> 0.5*i
my ys = xs.map square
say (ys[3],ys[520])"#,
        "(2.25, 67600.0)\n",
    );
    assert!(t.grouped_steps > 2 * 480);
}

#[test]
fn signed_integer_quotients_and_remainders_can_build_irregular_columns() {
    let mut expected = String::new();
    for d in [-131_i64, 41] {
        let mut total = 0;
        for i in -17_500..17_501 {
            total += (i * 79 % d) * (i / d);
        }
        expected.push_str(&format!("{total}.0\n"));
    }
    let lib = Prelude::standard().unwrap();
    let src = r#"my run d =
    my xs = ((-17500)..<17501).map: \i -> std::int::mod(79*i,d)*1.0
    my ys = ((-17500)..<17501).map: \i -> builtin::int_div(i,d)
    say: (0..<35001).fold 0.0: \a i -> a+xs[i]*ys[i]
run (-131)
run 41"#;
    let p = lib.compile_cps_program_at(src.into(), None).unwrap();
    let (out, t) = p.observe(65536).unwrap();
    assert_eq!(out, expected.as_bytes());
    assert_eq!(p.run(65536).unwrap(), out);
    assert!(t.grouped_steps >= 6 * 34950, "{t:?}");
    #[cfg(all(feature = "jit", target_pointer_width = "64"))]
    assert!(t.native_steps >= 6 * 34950, "{t:?}");
}

#[test]
fn division_guards_replay_only_the_selected_integer_operation() {
    check(
        r#"my run i =
    if i == 487: 71
    else: std::int::mod(17,i-487)
my xs = (0..<521).map run
say (xs[487],xs[481],xs[493])
my q = (0..<521).map: \i ->
    builtin::int_div(if i==511: -9223372036854775808 else: i, -1)
say (q[510],q[511],q[512])"#,
        "(71, 5, 5)\n(-510, 9223372036854775808, -512)\n",
    );
    let lib = Prelude::standard().unwrap();
    let src = r#"say: (0..<521).map: \i -> builtin::int_div(i+1, i-502)"#;
    let unused = r#"my step (s,c) i =
    my discarded = std::int::mod(i+1,s-502)
    (s+1,c+i)
say: (0..<521).fold (0,0) step"#;
    for program in [src, unused] {
        let p = lib.compile_cps_program_at(program.into(), None).unwrap();
        assert_eq!(
            p.run(64),
            Err(RuntimeError::Abort("division by zero".into()))
        );
    }
}

#[test]
fn a_skipped_index_can_select_a_real_or_boolean_payload() {
    let stats = check(
        r#"my xs = (0..<523).map: \i -> i*0.25-0.5
my take a i = if xs[i] < 0.25: a+[xs[i]] else: a
my flipped a i = if xs[i] > 0.0: a else: a+[xs[i]<0.0]
my nested a i =
    if xs[i]<1.0:
        if xs[i]>0.0: a+[xs[i]*2.0] else: a
    else: a
my none a i = if xs[i] < -100.0: a+[xs[i]] else: a
my prior = [5.5,-1.0]
say: (0..<523).fold prior take
say prior
say: (0..<523).fold [] flipped
say: (0..<523).fold [] nested
say: (0..<523).fold [] none"#,
        "[5.5, -1.0, -0.5, -0.25, 0.0]\n[5.5, -1.0]\n[true, true, false]\n[0.5, 1.0, 1.5]\n[]\n",
    );
    assert_eq!(stats.reduced, 4 * 523);
}

#[test]
fn choosing_the_payload_does_not_skip_checked_operands_or_expose_dead_reads() {
    let stats = check(
        r#"my xs = (0..<523).map: \i -> 0.5*i
my bounds a i = if i<2: a+[xs[i]] else: a
my exact a i = if i<2: a+[1.0*(i+9223372036854775807)] else: a
say: (0..<530).fold [] bounds
say: (0..<523).fold [] exact"#,
        "[0.0, 0.5]\n[9223372036854775808.0, 9223372036854775808.0]\n",
    );
    assert_eq!(stats.reduced, 0);
}

#[test]
fn selected_columns_preserve_the_numeric_list_annotation_and_the_previous_result() {
    let stats = check(
        r#"my choose (bits:list bool) (xs:list float) (initial:list float) =
    my take a i = if bits[i]: a+[xs[i]] else: a
    (0..<521).fold initial take
my bits = (0..<521).map: \i -> i<3 or i>519
my xs = (0..<521).map: \i -> 0.5*i
my prior = [10.25,-3.5]
my first = choose bits xs prior
say first
say: choose bits xs first
say prior
say: choose bits xs []"#,
        "[10.25, -3.5, 0.0, 0.5, 1.0, 260.0]\n[10.25, -3.5, 0.0, 0.5, 1.0, 260.0, 0.0, 0.5, 1.0, 260.0]\n[10.25, -3.5]\n[0.0, 0.5, 1.0, 260.0]\n",
    );
    assert_eq!(stats.reduced, 3 * 521);
    assert_eq!(stats.copied_items, 0);
}

#[test]
fn a_list_conversion_in_a_selection_never_elides_a_failed_guard() {
    let stats = check(
        r#"my choose (xs:list float) =
    my take a i = if i<2: a+[xs[i]] else: a
    (0..<521).fold [31.5] take
say: choose [2,7]
my large (xs:list int) =
    my append a i = if i>518: a+[xs[i]+9223372036854775807] else: a
    (0..<521).fold [20] append
say: large: (0..<521).map: \i -> i"#,
        "[31.5, 2.0, 7.0]\n[20, 9223372036854776326, 9223372036854776327]\n",
    );
    assert_eq!(stats.reduced, 0);
}

#[test]
fn a_branch_appending_in_reverse_order_can_keep_the_same_list_storage() {
    let stats = check(
        r#"my collect (xs:list float) =
    my first a i = if i<5: a+[xs[std::int::mod(520-i,521)]] else: a
    my last_ a i = if not (i<5): a else: a+[xs[std::int::mod(520-i,521)]]
    say: (0..<521).fold [] first
    say: (0..<521).fold [] last_
collect: (0..<521).map: \i -> 0.5*i"#,
        "[260.0, 259.5, 259.0, 258.5, 258.0]\n[260.0, 259.5, 259.0, 258.5, 258.0]\n",
    );
    assert_eq!(stats.reduced, 0);
    assert_eq!(stats.copied_items, 0);
    assert!(stats.reused_lists >= 8);
}

#[test]
fn the_prefix_in_another_owner_is_unchanged_after_a_conditional_append() {
    check(
        r#"my build (prior:list float) =
    my step a i =
        if i<3:
            my next = a+[i+0.5]
            next+[0.25*(builtin::length a)]
        else: a
    say: (0..<521).fold prior step
    say prior
build [8.5,9.5]"#,
        "[8.5, 9.5, 0.5, 0.5, 1.5, 1.0, 2.5, 1.5]\n[8.5, 9.5]\n",
    );
}

#[test]
fn a_typed_prefix_is_only_copied_while_it_is_still_shared() {
    let stats = check(
        r#"my pick (column:list float) =
    my add a i = if i<7: a+[column[std::int::mod(520-i,521)]] else: a
    my initial = (0..<1).map: \i -> column[std::int::mod(520-i,521)]
    my result = (2..<521).fold initial add
    say initial
    say result
pick: (0..<521).map: \i -> 0.5*i"#,
        "[260.0]\n[260.0, 259.0, 258.5, 258.0, 257.5, 257.0]\n",
    );
    assert_eq!(stats.copied_items, 1);
    assert!(stats.reused_lists >= 4);
}

#[test]
fn a_strict_list_annotation_passes_the_accumulator_on_to_the_body() {
    let stats = check(
        r#"my build (column:list float) =
    my add(a:list float, i:int): list float =
        if i<8: a+[column[std::int::mod(520-i,521)]] else: a
    my first = (0..<1).map: \i -> column[520-i]
    say: (1..<521).fold first add
    say first
build: (0..<521).map: \i -> i*0.5"#,
        "[260.0, 259.5, 259.0, 258.5, 258.0, 257.5, 257.0, 256.5]\n[260.0]\n",
    );
    assert_eq!(stats.copied_items, 1);
    assert!(stats.reused_lists >= 6);
}

#[test]
fn a_typed_first_argument_can_select_without_changing_the_shared_prefix() {
    let stats = check(
        r#"my build (column:list float) =
    my add(a:list float, i:int): list float =
        if i<8: a+[column[520-i]] else: a
    my first = (0..<1).map: \i -> column[520-i]
    say: (1..<521).fold first add
    say first
build: (0..<521).map: \i -> i*0.5"#,
        "[260.0, 259.5, 259.0, 258.5, 258.0, 257.5, 257.0, 256.5]\n[260.0]\n",
    );
    assert_eq!(stats.reduced, 520);
    assert_eq!(stats.copied_items, 0);
}

#[test]
fn list_casts_leave_the_partial_application_and_other_arguments_intact() {
    check(
        r#"my grow(a:list float, b:list float, n:int) =
    my both = a+[n+0.5]
    (both,b,a)
my f = grow [1,2]
my g = f [4.5]
say (g 3)
say (g 6)
my x = [7.0,8.0]
say (grow x x 2)
say x"#,
        "([1.0, 2.0, 3.5], [4.5], [1.0, 2.0])\n([1.0, 2.0, 6.5], [4.5], [1.0, 2.0])\n([7.0, 8.0, 2.5], [7.0, 8.0], [7.0, 8.0])\n[7.0, 8.0]\n",
    );
}

#[test]
fn resuming_after_a_list_cast_keeps_the_converted_argument_for_each_reply() {
    let stats = check(
        r#"act ask:
    our get: () -> int
my submit (x:[ask] _) = catch x:
    ask::get(), k -> k 1 + k 2
my run (a:list float) =
    my i = ask::get()
    my b = a+[0.5*i]
    b[0]+b[1]
say: submit: run [2]"#,
        "5.5\n",
    );
    assert_eq!(stats.resumes, 2);
}

#[test]
fn shifted_and_reversed_columns_can_share_an_input_without_sharing_positions() {
    let t = check(
        r#"my adjacent xs k =
    (0..<521).fold 0: \s i -> s + xs[k+i] - xs[i]
my xs = (0..<523).map: \i -> i*i
say (adjacent xs 1, adjacent xs 2)
my pair i = xs[522-i] - xs[i+1]
my ys = (0..<521).map pair
say (ys[0],ys[260],ys[520])"#,
        "(271441, 543924)\n(272483, 523, -271437)\n",
    );
    assert_eq!(t.reduced, 2 * 521);
    assert!(t.grouped_steps >= 3 * 521);
}

#[test]
fn shifted_views_use_logical_offsets_and_preserve_permutations() {
    let t = check(
        r#"my xs = (0..<526).map: \i -> 0.25*i
case xs:
    [_,_,..rest] ->
        my ids = (0..<521).map: \i -> std::int::mod(i*67,521)+1
        my step s i = s + rest[i-1] - rest[522-i]
        say: ids.fold 0.0 step
    _ -> say 0.0"#,
        "-130.25\n",
    );
    assert_eq!(t.reduced, 521);
}

#[test]
fn failed_shifted_gathers_replay_the_original_branch_and_first_abort() {
    let t = check(
        r#"my xs = (0..<521).map: \i -> i
my a s i = if i>519: s else: s+xs[i+1]
my b s i = if i<2: s else: s+xs[i-2]
my c s i = if i>518: s else: s+xs[518-i]
say: (0..<521).fold 0 a
say: (0..<521).fold 0 b
say: (0..<521).fold 0 c"#,
        "135460\n134421\n134421\n",
    );
    assert_eq!(t.reduced, 0);
    let lib = Prelude::standard().unwrap();
    for (index, message) in [
        ("i+2", "index 521 out of bounds for length 521"),
        ("519-i", "index -1 out of bounds for length 521"),
        (
            "i+9223372036854775807",
            "index 9223372036854775807 out of bounds for length 521",
        ),
    ] {
        let src =
            format!("my xs = (0..<521).map: \\i -> i\nsay: (0..<521).map: \\i -> xs[{index}]");
        let p = lib.compile_cps_program_at(src.into(), None).unwrap();
        assert_eq!(p.run(64), Err(RuntimeError::Abort(message.into())));
    }
}

#[test]
fn an_index_calculated_from_a_branch_or_the_seed_keeps_per_row_values() {
    let t = check(
        r#"my xs = (0..<522).map: \i -> i
my read s i =
    my shift = if i>517: 1 else: 0
    s+xs[i+shift]
say: (0..<521).fold 0 read"#,
        "135463\n",
    );
    // Lowering duplicates the read into both arms. Each arm has a
    // checked, constant shift, but the row still chooses the arm.
    assert_eq!(t.reduced, 521);
    let t = check(
        r#"my xs = (0..<522).map: \i -> i
my step s i = xs[i+std::int::mod(s,2)]
say: (0..<521).fold 0 step"#,
        "520\n",
    );
    assert_eq!(t.reduced, 0);
}

#[test]
fn checked_subscripts_are_kept_for_other_consumers() {
    let n = 521_i64;
    let expected = (0..n)
        .map(|i| (n - i) * (n - i + 17) + if i == n - 1 { n + 17 } else { n - i })
        .sum::<i64>();
    let t = check(
        r#"my run n xs =
    my add s i =
        my pos = n-i
        my j = i+1
        if j>520: s + xs[pos]*pos + xs[j] else: s + xs[pos]*pos + pos
    say: (0..<n).fold 0 add
run 521: (0..<522).map: \i -> i+17"#,
        &format!("{expected}\n"),
    );
    assert_eq!(t.reduced, 521);
}

#[test]
fn reverse_selections_group_either_branch_and_preserve_the_initial_list() {
    let t = check(
        r#"my collect (xs:list float) =
    my first a i = if i<5: a+[xs[520-i]] else: a
    my last_ a i = if not (i<5): a else: a+[xs[520-i]]
    my initial = (0..<1).map: \i -> xs[520-i]
    say: (0..<521).fold [] first
    say: (1..<521).fold initial last_
    say initial
collect: (0..<521).map: \i -> 0.5*i"#,
        "[260.0, 259.5, 259.0, 258.5, 258.0]\n[260.0, 259.5, 259.0, 258.5, 258.0]\n[260.0]\n",
    );
    assert_eq!(t.reduced, 521 + 520);
}

#[test]
fn integer_batch_still_handles_the_global_and_captured_cell() {
    let t = check(
        r#"my $total = 2
for i in 0..<521:
    &total = $total+i
say $total
my run start =
    my $s = start
    my sum n =
        for i in 0..<n:
            &s = $s+i
        say $s
    sum 521
    sum 523
run 17
run 0"#,
        "135462\n135477\n271980\n135460\n271963\n",
    );
    assert_eq!(t.batch_elements, 521 + 2 * (521 + 523));
}

#[test]
fn a_loop_with_a_second_reference_keeps_the_updates_in_order() {
    let t = check(
        r#"my $a = 0
my $b = 3
for i in 0..<521:
    &a = $a + $b
    &b = $b + 1
say ($a,$b)
my &alias = &a
for i in 0..<521:
    &alias = $a+i
say ($alias,$a)"#,
        "(137023, 524)\n(272483, 272483)\n",
    );
    assert_eq!(t.checked_steps, 0);
}

#[test]
fn a_top_level_update_replays_before_a_late_effect_or_a_wide_integer() {
    let t = check(
        r#"my $value = 9223372036854775805
for i in 0..<521:
    if i>516: &value = $value + 1
say $value
my $total = 0
for i in 0..<521:
    if i==519: say $total
    &total = $total + 1
say $total"#,
        "9223372036854775809\n519\n521\n",
    );
    assert_eq!(t.checked_steps, 0);
}

#[test]
fn a_loop_resolves_the_global_or_captured_cell_at_each_entry() {
    let t = check(
        r#"my xs = (0..<524).map: \i -> 0.5*i
my $total = 2.0
for i in 0..<521:
    &total = $total + xs[i+1] - xs[i]
say $total
my run start =
    my $s = start
    my sum n =
        for i in 0..<n:
            &s = $s + xs[i+1] - xs[i]
        say $s
    sum 521
    sum 523
run 17.0
run 0.0"#,
        "262.5\n277.5\n539.0\n260.5\n522.0\n",
    );
    assert_eq!(t.checked_steps, 521 + 2 * (521 + 523));
}

#[test]
fn extending_a_selection_at_the_front_preserves_the_initial_order() {
    let t = check(
        r#"my build (xs:list float) =
    my prepend(a:list float,i:int):list float =
        if i<4: [xs[i]]+a else: a
    my spread(a:list float,i:int):list float =
        if i<4: [xs[i],..a] else: a
    my back(a:list float,i:int):list float =
        if i<4: [..a,xs[i]] else: a
    my none a i = if i>600: [xs[i]]+a else: a
    my prior = [100.5,200.5,300.5]
    say: (0..<521).fold prior prepend
    say: (0..<521).fold prior spread
    say: (0..<521).fold prior back
    say: (0..<521).fold prior none
    say prior
build: (0..<521).map: \i -> i+0.5"#,
        concat!(
            "[3.5, 2.5, 1.5, 0.5, 100.5, 200.5, 300.5]\n",
            "[3.5, 2.5, 1.5, 0.5, 100.5, 200.5, 300.5]\n",
            "[100.5, 200.5, 300.5, 0.5, 1.5, 2.5, 3.5]\n",
            "[100.5, 200.5, 300.5]\n[100.5, 200.5, 300.5]\n"
        ),
    );
    assert_eq!(t.reduced, 4 * 521);
}

#[test]
fn a_selection_cannot_conflate_its_two_ends_or_discard_an_observation() {
    let t = check(
        r#"my xs = (0..<521).map: \i -> i
my both a i =
    if i<2: [xs[i]]+a else: if i>518: [..a,xs[i]] else: a
my read a i = if i<2: [builtin::length a,..a] else: a
say: (0..<521).fold [17,21] both
say: (0..<521).fold [17,21] read"#,
        "[1, 0, 17, 21, 519, 520]\n[3, 2, 17, 21]\n",
    );
    assert_eq!(t.reduced, 0);
}

#[test]
fn prepending_to_a_selected_list_uses_the_source_order_for_aborts() {
    let t = check(
        r#"my xs = (0..<521).map: \i -> i<3
my step a i = if i<4: [xs[i],..a] else: a
say: (0..<521).fold [] step"#,
        "[false, true, true, true]\n",
    );
    assert_eq!(t.reduced, 521);
    let lib = Prelude::standard().unwrap();
    let src = r#"my xs = (0..<521).map: \i -> i
my step a i = [xs[i+1],..a]
say: (0..<524).fold [] step"#;
    let p = lib.compile_cps_program_at(src.into(), None).unwrap();
    assert_eq!(
        p.run(64),
        Err(RuntimeError::Abort(
            "index 521 out of bounds for length 521".into()
        ))
    );
}

#[test]
fn counted_steps_keep_large_integers_and_conditional_decrements() {
    check(
        r#"my xs = (0..<521).map: \i -> i-260
my $count = 9223372036854775806
for i in 0..<521:
    if xs[i]>0: &count = $count+1
say $count
my $total = 53
for i in 0..<521:
    if not (0<xs[i]): &total = $total-3
say $total
my flags = xs.map: \x -> x<0
say: flags.fold 4: \a x -> if x: a else: 2+a
say: xs.fold 2: \a x -> if x>0: a+x else: a"#,
        "9223372036854776066\n-730\n526\n33932\n",
    );
}

#[test]
fn an_incomplete_permutation_replays_the_first_failed_read() {
    let lib = Prelude::standard().unwrap();
    for at in [256, 257, 258, 259, 520] {
        let src = format!(
            r#"my xs = (0..<521).map: \i -> i
my ids = (0..<521).map: \i -> if i=={at}: 789 else: std::int::mod(67*i,521)
say: ids.map: \i -> xs[i]"#
        );
        let p = lib.compile_cps_program_at(src.into(), None).unwrap();
        assert_eq!(
            p.run(64),
            Err(RuntimeError::Abort(
                "index 789 out of bounds for length 521".into()
            ))
        );
    }
}

#[test]
fn direct_comparisons_resume_before_the_write_across_search_windows() {
    let t = check(
        r#"my run n jump =
    my xs = (0..<n).map: \i -> if i==jump: 0 else: i
    my $pos = n
    for i in 1..<n:
        if xs[i] < xs[i-1]:
            &pos = i
            last
    say $pos
run 4102 4096
run 4102 4097
run 4102 4101
run 4102 4102
run 521 2"#,
        "4096\n4097\n4101\n4102\n2\n",
    );
    let committed = 4095 + 4096 + 4100 + 4101 + 1;
    assert_eq!(t.checked_steps, committed);
    assert_eq!(t.streamed_steps, committed);
}

#[test]
fn first_comparison_preserves_nan_negation_signed_zero_and_rebound_values() {
    let t = check(
        r#"my run xs limit =
    my $where = 0
    for i in 0..<521:
        if not (xs[i] < limit):
            &where = i
            last
    say $where
my xs = (0..<521).map: \i -> if i==490: 0.0/0.0 else if i==452: -0.0 else: -1.0
run xs 1.0
run xs 0.0
run xs (0.0/0.0)
run xs (-1.0)"#,
        "490\n452\n0\n0\n",
    );
    assert_eq!(t.checked_steps, 490 + 452);
    assert_eq!(t.streamed_steps, 490 + 452);
}

#[test]
fn an_earlier_guard_still_runs_before_a_direct_comparison() {
    let t = check(
        r#"my run xs =
    my $found = 521
    for i in 1..<521:
        my _ = xs[i] + 9223372036854775807
        if xs[i-1] < xs[i]:
            &found = i
            last
    say $found
run: (0..<521).map: \i -> if i==493: 1 else: 0"#,
        "493\n",
    );
    assert_eq!(t.streamed_steps, 0);
}

#[test]
fn a_single_packed_check_keeps_the_seed_and_reads_the_current_limit() {
    let t = check(
        r#"my verify xs limit =
    for x in xs:
        if limit < x: builtin::abort "too large"
my xs = (0..<521).map: \i -> if i == 126: 12 else: i-250
verify xs 270
verify xs 271
my ys = (0..<521).map: \i -> 1.0/(i-249.5)
for x in ys:
    if not (x-x == 0.0): builtin::abort "nonfinite"
for i in 0..<521:
    if not (-0.0 == ys[i]-ys[i]): builtin::abort "difference"
say: (xs[520], ys[520] > 0.0)"#,
        "(270, true)\n",
    );
    assert_eq!(t.checked_steps, 4 * 521);
    assert_eq!(t.streamed_steps, 4 * 521);
}

#[test]
fn failed_packed_checks_replay_the_first_error_and_keep_prior_output() {
    use yu_core::effect::nominal::syntax::script::RunError;
    let lib = Prelude::standard().unwrap();
    for (bad, check) in [
        ("1.0/0.0", "x-x == 0.0"),
        ("(-1.0)/0.0", "0.0 == x-x"),
        ("0.0/0.0", "x-x == (-0.0)"),
        ("-1.0", "0.0 < x"),
        ("1.25", "x-1.0 == 0.0"),
    ] {
        let src = format!(
            r#"my xs = (0..<521).map: \i -> if i==505: {bad} else: 1.0
say "before"
for x in xs:
    if not ({check}): builtin::abort "bad"
say "after""#
        );
        let p = lib.compile_cps_program_at(src.into(), None).unwrap();
        let mut out = Vec::new();
        assert!(
            matches!(p.run_to(&mut out, 65536), Err(RunError::Abort(ref m)) if m.as_ref() == "bad"),
            "{check} on {bad}"
        );
        assert_eq!(out, b"before\n");
    }
    let p = lib
        .compile_cps_program_at(
            r#"my xs = (0..<521).map: \i -> if i==438: -1 else: i
for x in xs:
    if x < 0: builtin::abort "first"
    if x > 509: builtin::abort "later""#
                .into(),
            None,
        )
        .unwrap();
    assert_eq!(p.run(65536), Err(RuntimeError::Abort("first".into())));
}

#[test]
fn all_total_guards_share_one_unchanged_result() {
    let t = check(
        r#"my xs = (0..<521).map: \i -> 1.0/(i-239.5)
for x in xs:
    if x < -5.0: builtin::abort "low"
    if x > 5.0: builtin::abort "high"
    if not (x-x == 0.0): builtin::abort "not finite"
say: xs[240]"#,
        "2.0\n",
    );
    assert_eq!(t.checked_steps, 521);
    assert_eq!(t.streamed_steps, 521);
}

#[test]
fn an_earlier_row_can_fail_a_later_guard_first() {
    use yu_core::effect::nominal::syntax::script::RunError;
    let lib = Prelude::standard().unwrap();
    let p = lib
        .compile_cps_program_at(
            r#"my xs = (0..<521).map: \i -> if i == 290: 999 else if i == 510: -2 else: 0
say "before"
for x in xs:
    if x < 0: builtin::abort "negative"
    if x > 700: builtin::abort "large"
say "after""#
                .into(),
            None,
        )
        .unwrap();
    let mut out = Vec::new();
    assert!(matches!(p.run_to(&mut out,65536),Err(RunError::Abort(ref m)) if m.as_ref()=="large"));
    assert_eq!(out, b"before\n");
    assert_eq!(
        p.observe(65536).unwrap_err(),
        RuntimeError::Abort("large".into())
    );
}

#[test]
fn indexed_row_fields_keep_both_the_position_and_the_projection() {
    let report = check(
        r#"struct rec {key:int, other:int}
my xs = (0..<521).map: \i -> rec {key:i+1,other:7-i}
my $s = 0
for i in 0..<521:
    &s = $s + (xs[i].key + xs[i].other + xs[i].key)
say $s
my $delta = 0
for i in 0..<520:
    &delta = $delta + (xs[i+1].key-xs[i].key)
say $delta"#,
        "140149\n520\n",
    );
    assert_eq!(report.checked_steps, 521 + 520);

    let report = check(
        r#"my pairs = (0..<521).map: \i -> (i+1,7-i)
my $s = 0
for i in 0..<521:
    &s = $s + pairs[520-i].1
say $s"#,
        "-131813\n",
    );
    assert_eq!(report.checked_steps, 521);
}

#[test]
fn indexed_row_fields_check_the_view_and_large_values_before_committing() {
    let report = check(
        r#"struct rec {key:int, other:int}
my xs = (0..<521).map: \i -> rec {key:i+1,other:7-i}
my ys = case xs:
    [_,_,..rest] -> rest
    _ -> []
my $s = 0
for i in 0..<519:
    &s = $s + ys[i].key
say $s"#,
        "135978\n",
    );
    assert_eq!(report.checked_steps, 519);

    check(
        r#"struct rec {key:int, other:int}
my xs = (0..<521).map: \i -> rec {key:if i==480: 9223372036854775809 else: i,other:7-i}
my $s = 0
for i in 0..<521:
    &s = $s + xs[i].key
say $s"#,
        "9223372036854910789\n",
    );
}

#[test]
fn indexed_row_fields_do_not_report_an_unreached_error() {
    let src = r#"struct rec {key:int, other:int}
my xs = (0..<521).map: \i -> rec {key:i+1,other:7-i}
my $hit = 0
for i in 0..<521:
    if xs[i+1].key > 481:
        &hit = i
        last
say $hit"#;
    check(src, "480\n");
    let late = src.replace("> 481", "> 777");
    let p = Prelude::standard()
        .unwrap()
        .compile_cps_program_at(late.into(), None)
        .unwrap();
    assert_eq!(
        p.run(65536),
        Err(RuntimeError::Abort(
            "index 521 out of bounds for length 521".into()
        ))
    );
}
