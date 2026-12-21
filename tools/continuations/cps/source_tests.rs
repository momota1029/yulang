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
    for selective in [false, true] {
        let code = Code::from_input(&input, selective);
        for mode in Mode::ALL {
            let mut stats = Stats::default();
            assert_eq!(
                execute(&code, &input, mode, &mut stats).unwrap(),
                expected,
                "{selective} {mode:?}"
            );
            assert_eq!((stats.captures, stats.resumes), (captures, resumes));
        }
    }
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

// Independently mark every hidden interval on the logical stack. Include
// stale shields, repeated activation identities and crossing intervals.
#[test]
fn provisional_choice_agrees_with_marking_complete_intervals() {
    use super::{Env, Frame, Op, Saved, Term, V, Word, evidence::Context, route::Route};
    let term = Term::new(vec![Op::Lit(Word::Unit), Op::Request((0, 0), 0)]).unwrap();
    let code = Code::lower(&term, true);
    for mut n in 0..5usize.pow(6) {
        let frames: [Frame; 6] = std::array::from_fn(|_| {
            let tag = n % 5;
            n /= 5;
            match tag {
                0 => Frame::Handler {
                    slot: 0,
                    ret: 0,
                    arm: 0,
                    env: Env::default(),
                },
                1 | 2 => Frame::Shield(tag - 1),
                _ => Frame::Activation(tag - 3),
            }
        });
        let mut hidden = [false; 6];
        for (top, frame) in frames.iter().enumerate() {
            if let Frame::Shield(id) = frame
                && let Some(base) = frames[..top]
                    .iter()
                    .rposition(|f| matches!(f, Frame::Activation(i) if i == id))
            {
                hidden[base..top].fill(true);
            }
        }
        let expected = (0..frames.len())
            .rev()
            .find(|&i| !hidden[i] && matches!(frames[i], Frame::Handler { .. }));
        let saved = Saved::Flat(frames.into());
        for mode in [Mode::Scan, Mode::JumpIndex, Mode::Slices] {
            let mut ctx = Context::new(&code, mode);
            let mut stats = Stats::default();
            ctx.invoke(&saved, V::Leaf(Word::Unit), &mut stats);
            assert_eq!(
                ctx.find(&code, 0, Route::Outer(0), &mut stats).ok(),
                expected
            );
        }
    }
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
