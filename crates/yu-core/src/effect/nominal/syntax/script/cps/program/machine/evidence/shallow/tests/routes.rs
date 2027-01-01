//! Dispatch must follow the selected path on each invocation. A second
//! reader in another branch must never borrow a consumed continuation.
use super::check;

#[test]
fn a_branch_in_the_operation_arm_selects_one_reply() {
    let t = check(
        r#"act ask:
    our get: int -> int
my one i = catch (ask::get i * 2 + 1):
    ask::get x, k -> if x < 4: k x else: k (x+3)
    v -> v * 100
say: one 3
say: one 4"#,
        b"7\n15\n",
        2,
    );
    assert_eq!(t.captures, 0);
}

#[test]
fn both_branches_can_reply_through_the_same_parameter() {
    let t = check(
        r#"act ask:
    our get: int -> int
my send k x = if x < 4: k x else: k (x+3)
my one i = catch (ask::get i * 2 + 1):
    ask::get x, k -> send k x
    v -> v * 100
say: one 4
say: one 3"#,
        b"15\n7\n",
        2,
    );
    assert_eq!(t.captures, 0);
}

#[test]
fn a_stopping_branch_does_not_run_the_suffix() {
    let t = check(
        r#"act ask:
    our get: int -> int
my send k x = if x < 4: 7 else: k x
my one i = catch (ask::get i * 2 + 1):
    ask::get x, k -> send k x
    v -> v * 100
say: one 1
say: one 4
say: one 2"#,
        b"7\n9\n7\n",
        1,
    );
    assert_eq!((t.captures, t.resumes), (0, 1));
}

#[test]
fn both_the_test_and_the_reply_use_the_computed_prefix() {
    let t = check(
        r#"act ask:
    our get: int -> int
my send k x =
    my delta = 3*x - 10
    if delta < 0: k (0-delta) else: k delta
my one i = catch (ask::get i * 2 + 1):
    ask::get x, k -> send k x
say: one 2
say: one 5"#,
        b"9\n11\n",
        2,
    );
    assert_eq!(t.captures, 0);
}

#[test]
fn each_branch_can_choose_a_different_slot_in_the_next_function() {
    let t = check(
        r#"act ask:
    our get: int -> int
my same k x = k x
my adjust x k = k (x+3)
my send k x = if x < 4: same k x else: adjust x k
my one i = catch (ask::get i * 2 + 1):
    ask::get x, k -> send k x
say: one 2
say: one 5"#,
        b"5\n17\n",
        2,
    );
    assert_eq!(t.captures, 0);
}

#[test]
fn a_captured_addend_is_read_from_the_current_closure() {
    let t = check(
        r#"act ask:
    our get: int -> int
my one i =
    my send k x = if x < 4: k (x+i) else: k (i+2)
    catch (ask::get i * 2 + 1):
        ask::get x, k -> send k x
say: one 1
say: one 5
say: one 3"#,
        b"5\n15\n13\n",
        3,
    );
    assert_eq!(t.captures, 0);
}

#[test]
fn a_tail_cycle_may_repeat_before_its_only_reply() {
    let t = check(
        r#"act ask:
    our get: int -> int
my send k x n = if n == 0: k x else: send k (x+1) (n-1)
my one i = catch (ask::get i * 2 + 1):
    ask::get x, k -> send k x 48
say: one 3"#,
        b"103\n",
        1,
    );
    assert_eq!(t.batched_tails, 48);
    assert_eq!(t.finished_suffixes, 1);
    assert_eq!((t.captures, t.resumes), (0, 1));
}

#[test]
fn mutual_tail_calls_keep_their_depth_and_moving_parameter() {
    // At each pair of edges the argument increases by three. The odd
    // exit is in pong, where the callback is the third parameter.
    let t = check(
        r#"act ask:
    our get: int -> int
my ping n k x = if n == 0: k x else: pong (x+1) (n-1) k
my pong x n k = if n == 0: k (x+10) else: ping (n-1) k (x+2)
my one i =
    my steps = if i < 4: 8 else: 9
    catch (ask::get i * 2 + 1):
        ask::get x, k -> ping steps k x
say: one 3
say: one 5"#,
        b"31\n57\n",
        2,
    );
    assert_eq!((t.captures, t.resumes), (0, 2));
}

#[test]
fn a_second_reader_needs_the_original_suffix_only_on_its_branch() {
    let t = check(
        r#"act ask:
    our get: int -> int
my send k x = if x < 4: k x + k (x+1) else: k x
my one i = catch (ask::get i * 2 + 1):
    ask::get x, k -> send k x
say: one 4
say: one 2
say: one 5"#,
        b"9\n12\n11\n",
        2,
    );
    assert_eq!((t.captures, t.resumes), (1, 4));
}

#[test]
fn an_effect_before_the_callback_executes_once_on_the_packet_path() {
    let t = check(
        r#"act ask:
    our get: int -> int
my send k x n = if n == 0: {say x; k x} else: send k (x+1) (n-1)
my one i = catch (ask::get i * 2 + 1):
    ask::get x, k -> send k x 8
say: one 3"#,
        b"11\n23\n",
        0,
    );
    assert_eq!((t.captures, t.resumes), (1, 1));
}

#[test]
fn early_stop_keeps_pending_arm_code_but_discards_the_suffix() {
    let t = check(
        r#"act ask:
    our get: int -> int
my send k x = if x < 4: 7 else: k x
my one i = catch ({my j = ask::get i; say j; j * 2}):
    ask::get x, k -> send k x + x
    v -> v * 100
say: one 3
say: one 5"#,
        b"10\n5\n15\n",
        1,
    );
    assert_eq!(t.captures, 0);
}

#[test]
fn compressed_guards_survive_a_second_request_and_a_mobile_result() {
    let t = check(
        r#"act ask:
    our get: int -> int
my send k x n = if n == 0: k x else: send k (x+1) (n-1)
my inner i = catch (ask::get i * 10 + ask::get i):
    ask::get x, k -> send k x 17
    v -> v*100
say: catch inner 1:
    ask::get x, k -> k 7 + k 9
    v -> 999"#,
        b"376\n",
        1,
    );
    assert_eq!((t.batched_tails, t.captures, t.resumes), (17, 1, 3));
    let t = check(
        r#"act ask:
    our get: int -> int
my send k x n = if n == 0: k x else: send k (x+n) (n-1)
my one i = catch ({my j = ask::get i; \y -> j+y}):
    ask::get x, k -> send k x 17
say: (one 3) 4"#,
        b"160\n",
        1,
    );
    assert_eq!(t.batched_tails, 17);
}

#[test]
fn batch_checks_both_the_endpoint_and_the_selected_exit() {
    let t = check(
        r#"act ask:
    our get: int -> int
my send n k x = if n == 0: k x else: send (n-1) k (x+n)
my one i n = catch (ask::get i + 1):
    ask::get x, k -> send n k x
say: one 2 0
say: one 3 1
say: one 9223372036854775806 2"#,
        b"3\n5\n9223372036854775810\n",
        2,
    );
    assert_eq!((t.batched_tails, t.captures), (1, 1));

    let t = check(
        r#"act ask:
    our get: int -> int
my send k x n =
    if n == 0: if x < 4: k x + k (x+1) else: k x
    else: send k x (n-1)
my one i = catch (ask::get i * 2 + 1):
    ask::get x, k -> send k x 8
say: one 4
say: one 2
say: one 5"#,
        b"9\n12\n11\n",
        2,
    );
    assert_eq!((t.batched_tails, t.captures, t.resumes), (16, 1, 4));
}

#[test]
fn a_short_suffix_can_finish_without_a_join() {
    let t = check(
        r#"act ask:
    our get: int -> int
my one i = catch (ask::get i * 2 + i):
    ask::get x, k -> k (x+1) + x
    v -> v*100
say: one 3"#,
        b"14\n",
        1,
    );
    assert_eq!(t.finished_suffixes, 1);
    let t = check(
        r#"act ask:
    our get: int -> int
my step i = ask::get i + i
my one i = catch (step i):
    ask::get x, k -> k 4
    v -> v*100
say: one 3"#,
        b"7\n",
        1,
    );
    assert_eq!(t.finished_suffixes, 1);
}

#[test]
fn a_late_overflow_restarts_at_the_original_reply() {
    let t = check(
        r#"act ask:
    our get: int -> int
my send k x = k x
my one i = catch ((ask::get i + 2) * 2):
    ask::get x, k -> send k x
    v -> v*100
say: one 3
say: one 9223372036854775804"#,
        b"10\n18446744073709551612\n",
        2,
    );
    assert_eq!((t.finished_suffixes, t.captures), (1, 0));
}

#[test]
fn a_helper_with_pending_work_keeps_its_return_address() {
    let t = check(
        r#"act ask:
    our get: int -> int
my send k x = k x + x
my one i = catch (ask::get i * 2 + i):
    ask::get x, k -> send k x + x
    v -> v*100
say: one 3"#,
        b"15\n",
        1,
    );
    assert_eq!((t.finished_suffixes, t.captures), (0, 0));
}

#[test]
fn forwarding_skips_the_offer_but_keeps_the_handler_in_both_resumptions() {
    let t = check(
        r#"act ask:
    our get: int -> int
my inner i = catch (ask::get i * 10 + ask::get (0-1)):
    ask::get x, k if x < 0 -> k 3
my outer (t: [ask] int) = catch t:
    ask::get x, k -> outer(k 4) + outer(k 5)
say: outer(inner 1)"#,
        b"96\n",
        2,
    );
    assert_eq!((t.forwarded, t.captures, t.resumes), (1, 1, 4));
}

#[test]
fn a_whole_cycle_carries_the_old_arguments_across_both_permutations() {
    let t = check(
        r#"act ask:
    our get: int -> int
my ping n k a b = if n == 0: k b else: pong (a+n) (b+a) (n-1) k
my pong a b n k = if n == 0: k (b+10) else: ping (n-1) k (a+n) (b+a)
my one i n = catch (ask::get i * 2 + 1):
    ask::get x, k -> ping n k x 5
say: one 3 48
say: one 3 49"#,
        b"73995\n78725\n",
        2,
    );
    assert_eq!(
        (t.batched_tails, t.captures, t.finished_suffixes),
        (96, 0, 2)
    );
}

#[test]
fn a_positive_guard_batches_four_difference_columns() {
    let t = check(
        r#"act ask:
    our get: int -> int
my walk n a b k c = if n > 0: walk (n-1) (a+n) (b+a) k (c-b) else: k c
my one i = catch (ask::get i * 2 + 1):
    ask::get x, k -> walk 64 x 5 k 7
say: one 3"#,
        b"-4074961\n",
        1,
    );
    assert_eq!((t.batched_tails, t.captures), (64, 0));
}

#[test]
fn alternating_guards_need_the_original_packet_for_a_second_request() {
    let t = check(
        r#"act ask:
    our get: int -> int
my ping n k a = if n == 0: k a else: pong (a+1) (n-1) k
my pong a n k = if n == 0: k a else: ping (n-1) k (a+2)
my inner i n = catch (ask::get i * 10 + ask::get i):
    ask::get x, k -> ping n k x
my outer (t: [ask] int) = catch t:
    ask::get x, k -> k 7 + k 9
    v -> 999
say: outer(inner 1 8)
say: outer(inner 1 48)"#,
        b"276\n1476\n",
        1,
    );
    assert_eq!((t.batched_tails, t.captures, t.resumes), (8, 3, 6));
}

#[test]
fn a_cancelled_overflow_inside_a_period_is_still_an_overflow() {
    let t = check(
        r#"act ask:
    our get: int -> int
my ping n k x = if n == 0: k x else: pong (x+1) (n-1) k
my pong x n k = if n == 0: k x else: ping (n-1) k (x-1)
my one i = catch (ask::get i - 1):
    ask::get x, k -> ping 48 k x
say: one 9223372036854775807"#,
        b"9223372036854775806\n",
        0,
    );
    assert_eq!((t.batched_tails, t.captures), (0, 1));
}

#[test]
fn a_periodic_rotation_carries_the_shot_without_inspecting_it() {
    let t = check(
        r#"act ask:
    our get: int -> int
my go n a k b = if n == 0: k a else: go (n-1) b k (0-a)
my one i = catch (ask::get i * 2 + 1):
    ask::get x, k -> go 1027 x k 5
say: one 3"#,
        b"-9\n",
        1,
    );
    assert_eq!((t.batched_tails, t.captures, t.resumes), (1027, 0, 1));
}
