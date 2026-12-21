use super::lower::Analysis;
use super::{
    Code, Mode, Stats,
    source::{execute, original},
};
use yu_core::effect::nominal::syntax::{Cause, Prelude, script::cps::Error};

fn check(text: &str, expected: &[u8], captures: usize, resumes: usize) {
    let lib = Prelude::standard().unwrap();
    let (script, input) = lib.compile_cps_input(text.into()).unwrap();
    assert_eq!(original(&script).unwrap(), expected);
    assert_eq!(super::source::compare(&script, &input).unwrap(), expected);
    let mut reference = None;
    for selective in [false, true] {
        for code in [
            Code::from_input(&input, selective),
            Code::with_analysis(&input, selective, Analysis::Effectful),
            Code::with_analysis(&input, selective, Analysis::Selected),
            Code::with_analysis(&input, selective, Analysis::Known),
            Code::with_analysis(&input, selective, Analysis::Calls),
            Code::with_analysis(&input, selective, Analysis::Packed),
            Code::with_analysis(&input, selective, Analysis::Guarded),
        ] {
            for mode in Mode::ALL {
                let mut stats = Stats::default();
                assert_eq!(
                    execute(&code, &input, mode, &mut stats).unwrap(),
                    expected,
                    "{selective} {mode:?}"
                );
                assert_eq!((stats.captures, stats.resumes), (captures, resumes));
                assert_eq!(stats.chosen.len(), captures);
                let trace = reference.get_or_insert_with(|| stats.chosen.clone());
                assert_eq!(*trace, stats.chosen, "{selective} {mode:?}");
            }
        }
    }
}

#[test]
fn unit_as_output_is_distinct_from_the_end_of_the_output_sequence() {
    check(
        "my x = ()\nsay x\nsay (if true: () else: x)\nsay 4",
        b"()\n()\n4\n",
        0,
        0,
    );
}

#[test]
fn escaped_continuation_returns_to_each_caller() {
    check(include_str!("examples/escape.yu"), b"701\n802\n", 3, 4);
}

#[test]
fn answer_can_be_used_twice() {
    check(include_str!("examples/multishot.yu"), b"27\n", 1, 2);
}

#[test]
fn payload_and_conditional() {
    check(include_str!("examples/payload.yu"), b"12\n", 1, 1);
}

#[test]
fn checked_but_unsupported_and_unhandled_are_distinct() {
    let lib = Prelude::standard().unwrap();
    let invalid = include_str!("examples/escape.yu")
        .replace("(catch (k 2): ask::get(), k2 -> k2 8)", "(k 2)");
    assert!(
        matches!(lib.compile_cps_input(invalid.into()), Err(Error::Script(e)) if matches!(e.cause, Cause::Unhandled(_)))
    );
    assert!(
        matches!(lib.compile_cps_input("say \"abc\"".into()), Err(Error::OutsideSubset(e)) if e.range == (4..9))
    );
}

#[test]
fn ignored_argument_still_requests_and_repeated_use_forces_once() {
    for (body, result) in [("9", "9\n"), ("x + x", "14\n")] {
        let s = format!(
            "act ask:\n    our get: () -> int\nour f x = {body}\nsay (catch (f (ask::get())): ask::get(), k -> k 7)"
        );
        check(&s, result.as_bytes(), 1, 1);
    }
}

#[test]
fn payload_identifiers_shadow_outer_bindings() {
    check(
        "act count:\n    our get: int -> int\nmy n = 17\nmy f n = n * 3\nsay (catch (count::get 4): count::get n, k -> k (f n))\nsay n",
        b"12\n17\n",
        1,
        1,
    );
}

#[test]
fn requesting_the_same_operation_again_is_shallow() {
    check(
        "act ask:\n    our get: () -> int\nsay (catch (catch (ask::get() * 10 + ask::get()): ask::get(), k -> k 1): ask::get(), j -> j 2)",
        b"12\n",
        2,
        2,
    );
}

#[test]
fn body_and_value_arm_can_resume_under_a_different_family() {
    check(
        "act a:\n    our read: () -> int\nact b:\n    our read: () -> int\nsay (catch (catch (a::read() + b::read()):\n    b::read(), k -> k 7\n    v -> v * 100): a::read(), k -> k 3)",
        b"10\n",
        2,
        2,
    );
}

#[test]
fn arithmetic_precedence_and_scalars() {
    check(
        "say (true == false)\nsay (true == true)",
        b"false\ntrue\n",
        0,
        0,
    );
    check(
        "say (4 + 3 * 2 - 1)\nsay (3 > 2)\nsay (3 == 4)\nsay (if false: 0 else: 7)",
        b"9\ntrue\nfalse\n7\n",
        0,
        0,
    );
}

#[test]
fn inner_handler_cannot_steal_a_callback_request() {
    check(
        r"act ask:
    our get: () -> int
our g h = catch (h 0 + ask::get()):
    ask::get(), k -> k 1
say (catch (g (\i -> ask::get() * 100)): ask::get(), k2 -> k2 5)",
        b"501\n",
        2,
        2,
    );
}

#[test]
fn callback_protection_survives_an_inner_resumption() {
    check(include_str!("examples/protected.yu"), b"501\n", 2, 2);
}

#[test]
fn a_returned_argument_is_no_longer_in_its_original_activation() {
    check(
        r"act ask:
    our get: () -> int
my id x = x
my f = id (\x -> x + ask::get())
say (catch (f 3): ask::get(), k -> k 6)",
        b"9\n",
        1,
        1,
    );
}

#[test]
fn callee_is_evaluated_before_the_argument() {
    check(
        r"act ask:
    our get: () -> int
my add x = x + 10
my mul x = x * 10
say (catch (catch ((if ask::get() == 1: add else: mul) (ask::get())): ask::get(), k -> k 1): ask::get(), j -> j 2)",
        b"12\n",
        2,
        2,
    );
}

#[test]
fn normal_return_arm_runs_after_crossing_an_unrelated_handler() {
    check(
        r"act a:
    our read: () -> int
act b:
    our read: () -> int
say (catch (catch (a::read() + 2):
    b::read(), k -> k 7
    v -> v * 100): a::read(), k -> k 3)",
        b"500\n",
        1,
        1,
    );
}

#[test]
fn operations_of_the_same_family_have_distinct_slots() {
    check(
        r"act choose:
    our first: () -> int
    our second: () -> int
say (catch (catch (choose::first() * 10 + choose::second()): choose::second(), k -> k 7): choose::first(), j -> j 4)",
        b"47\n",
        2,
        2,
    );
}

#[test]
fn opposite_crossings_restore_the_callback_owner() {
    check(include_str!("examples/reentry.yu"), b"10050\n", 2, 2);
    check(
        include_str!("examples/reentry.yu")
            .replace("f 0 + ask::get() * 10", "ask::get() * 10 + f 0")
            .as_str(),
        b"10050\n",
        2,
        2,
    );
}

#[test]
fn a_resumer_passed_to_a_higher_order_function_keeps_its_caller() {
    check(include_str!("examples/forward.yu"), b"501\n", 2, 2);
}

#[test]
fn forwarding_before_the_initial_call_returns() {
    check(
        r"act ask:
    our get: () -> int
our fire f = catch (f 1):
    ask::get(), j -> j 1000
our g h = catch (ask::get() + h 0):
    ask::get(), k -> fire k
say (catch (g (\i -> ask::get() * 100)): ask::get(), k2 -> k2 5)",
        b"501\n",
        2,
        2,
    );
}

#[test]
fn both_shots_reenter_the_original_owner() {
    check(
        r"act ask:
    our get: () -> int
our g h = catch (h (\j -> ask::get() * 10)):
    ask::get(), k -> k 1000 + k 2
say (catch (g (\f -> f 0)): ask::get(), k2 -> k2 5)",
        b"10020\n",
        1,
        2,
    );
}

#[test]
fn an_inner_handler_answers_only_its_own_request() {
    check(
        r"act ask:
    our get: () -> int
our g h = catch (h (\j -> ask::get() * 10)):
    ask::get(), k -> k 1000
say (catch (g (\f -> (catch (ask::get() + f 0): ask::get(), k -> k 7) + ask::get() * 10)): ask::get(), k2 -> k2 5)",
        b"10057\n",
        3,
        3,
    );
}

#[test]
fn a_callable_result_crosses_in_the_original_direction() {
    check(
        r"act ask:
    our get: () -> int
our g h = catch ((h 0) 0):
    ask::get(), k -> k 1000
say (catch (g (\x -> \j -> ask::get())): ask::get(), k2 -> k2 5)",
        b"5\n",
        1,
        1,
    );
}

#[test]
fn returning_the_same_callback_cancels_the_inverse_crossing() {
    check(
        r"act ask:
    our get: () -> int
our g h = catch ((h (\j -> ask::get())) 0):
    ask::get(), k -> k 1000
say (catch (g (\x -> x)): ask::get(), k2 -> k2 5)",
        b"1000\n",
        1,
        1,
    );
}

#[test]
fn another_higher_order_call_keeps_the_older_protection() {
    check(
        r"act ask:
    our get: () -> int
our g h = catch (h (\j -> ask::get() * 10)):
    ask::get(), k -> k 1000
our bounce f = catch (f 0):
    ask::get(), k -> k 41
say (catch (g (\f -> bounce f + ask::get() * 10)): ask::get(), k2 -> k2 5)",
        b"10050\n",
        2,
        2,
    );
}

#[test]
fn output_mismatch_cannot_fall_back_to_script() {
    let lib = Prelude::standard().unwrap();
    let (script, _) = lib.compile_cps_input("say 8".into()).unwrap();
    let (_, other) = lib.compile_cps_input("say 9".into()).unwrap();
    assert_eq!(
        super::source::compare(&script, &other).unwrap_err(),
        "CPS output disagrees with Script"
    );
}
