//! Each resumption must dispatch on the values it obtained, including
//! when another answer for the same continuation needs a different path.
use super::{Code, Mode, Stats, elide::known::Site, lower::Analysis, source};
use yu_core::effect::nominal::syntax::Prelude;

fn check(text: &str, expected: &[u8], counts: (usize, usize, usize)) {
    let lib = Prelude::standard().unwrap();
    let (script, input) = lib.compile_cps_input(text.into()).unwrap();
    assert_eq!(source::original(&script).unwrap(), expected);
    let previous = Code::with_analysis(&input, true, Analysis::Known);
    let current = Code::from_input(&input, true);
    for mode in Mode::ALL {
        let run = |code: &Code<'_>| {
            let mut stats = Stats::default();
            assert_eq!(
                source::execute(code, &input, mode, &mut stats).unwrap(),
                expected
            );
            stats
        };
        let before = run(&previous);
        let after = run(&current);
        assert_eq!(before.chosen, after.chosen);
        assert_eq!((before.captures, before.resumes), (counts.0, counts.1));
        assert_eq!(
            (after.captures, after.resumes, after.selected),
            counts,
            "{mode:?}"
        );
    }
}

#[test]
fn each_resume_selects_its_own_callback_once() {
    let text = include_str!("examples/selected.yu");
    check(text, b"2840\n", (1, 2, 2));
    check(
        &text.replace("k true * 100 + k false", "k false * 100 + k true"),
        b"4028\n",
        (1, 2, 2),
    );
}

#[test]
fn effectful_sibling_keeps_the_original_return_path() {
    check(include_str!("examples/partial.yu"), b"614\n", (2, 3, 1));
}

#[test]
fn the_function_itself_can_be_chosen_on_resumption() {
    let text = r"act pick:
    our flag: () -> bool
my inc n = n + 1
my twice n = n * 2
say (catch ((if pick::flag(): inc else: twice) 7):
    pick::flag(), k -> k true * 100 + k false)";
    check(text, b"814\n", (1, 2, 2));
}

#[test]
fn a_strict_alias_selects_before_the_inner_calls() {
    let text = include_str!("examples/repeated.yu").replace(
        "say (fold selected)",
        "my alias = selected\nsay (fold alias)",
    );
    check(&text, b"36\n", (0, 0, 0));
    check(&text.replace("if true", "if false"), b"56\n", (0, 0, 0));
    let (_, input) = Prelude::standard()
        .unwrap()
        .compile_cps_input(text.into())
        .unwrap();
    let code = Code::from_input(&input, true);
    assert_eq!(
        (0..code.source.len())
            .filter(|&i| matches!(code.known.at(i), Site::Select(_)))
            .count(),
        1
    );
}

#[test]
fn a_suspended_argument_preserves_the_chosen_receiver() {
    // (2, 10) for once, then (7, 50) for twice. Swapping any two
    // selections changes the answer.
    check(include_str!("examples/both.yu"), b"2100750\n", (3, 6, 4));
}

#[test]
fn computed_capture_uses_the_original_closure_on_a_miss() {
    let text = r"act pick:
    our flag: () -> bool
my z = 3 + 4
my inc x = x + 1
my add x = x + z
our run f = f 1
say (catch (run (if pick::flag(): inc else: add)):
    pick::flag(), k -> k true * 100 + k false)";
    check(text, b"208\n", (1, 2, 1));
}

#[test]
fn too_many_alternatives_leave_a_valid_fallback() {
    let text = r"act pick:
    our flag: () -> bool
my a x = x + 1
my b x = x + 2
my c x = x + 3
my d x = x + 4
my e x = x + 5
our run f = f 1
say (catch (run (if pick::flag(): a else: (if false: b else: (if false: c else: (if false: d else: e))))):
    pick::flag(), k -> k true * 100 + k false)";
    check(text, b"206\n", (1, 2, 1));
}

#[test]
fn a_miss_keeps_the_guard_against_a_local_handler() {
    let text = r"act ask:
    our get: () -> int
our plain f = f 0
our guarded f = catch (f 0 + ask::get()): ask::get(), k -> k 1
my receiver = if false: plain else: guarded
my cb = if false: (\x -> x + 1) else: (\x -> ask::get() * 100)
say (catch (receiver cb): ask::get(), j -> j 5)";
    check(text, b"501\n", (2, 2, 0));
    let (_, input) = Prelude::standard()
        .unwrap()
        .compile_cps_input(text.into())
        .unwrap();
    let code = Code::from_input(&input, true);
    use super::lower::{Action, Finish};
    assert!(code.joins.iter().any(|j| matches!(
        j.action,
        Action::Left(
            Finish::Select {
                unprotected: false,
                ..
            },
            _
        )
    )));
}

#[test]
fn a_crossing_or_continuation_is_not_a_bare_closure() {
    use super::{Crossing, Env, Op, Saved, V};
    let (_, input) = Prelude::standard()
        .unwrap()
        .compile_cps_input(include_str!("examples/repeated.yu").into())
        .unwrap();
    let code = Code::from_input(&input, true);
    let table = (0..code.source.len())
        .find_map(|i| match code.known.at(i) {
            Site::Select(id) => Some(id),
            _ => None,
        })
        .unwrap();
    let mut funs = code.source.iter().filter_map(|op| match *op {
        Op::Lam(i) => Some(V::Closure(i, Env::default())),
        _ => None,
    });
    let receiver = funs.next().unwrap();
    let callback = funs.next().unwrap();
    let lookup = |f: &V, x: &V| code.known.selected(table, f, x);
    assert!(lookup(&receiver, &callback).is_some());
    let cross = |v: &V| v.clone().transported(Crossing::Guard(3));
    let resume = V::Resume(Saved::Flat([].into()));
    assert!(lookup(&cross(&receiver), &callback).is_none());
    assert!(lookup(&receiver, &cross(&callback)).is_none());
    assert!(lookup(&resume, &callback).is_none());
    assert!(lookup(&receiver, &resume).is_none());
}

#[test]
fn selecting_after_a_request_respects_the_native_depth_limit() {
    use super::{
        Op::*,
        Term, Word,
        lower::{Action, DIRECT_LIMIT, Entry, Finish},
    };
    use yu_core::effect::nominal::syntax::script::cps::Input;
    for n in [29, 30, 256] {
        let mut ops = vec![Var(0), Lam(0)];
        let mut bindings = vec![1];
        for _ in 0..n {
            let i = ops.len();
            ops.extend([Var(1), Var(0), App(i, i + 1), Lam(i + 2)]);
            bindings.push(i + 3);
        }
        // (λf. f ()) (if request () then last else last)
        // Duplicate candidates should generate a single row.
        let i = ops.len();
        ops.extend([
            Var(0),
            Lit(Word::Unit),
            App(i, i + 1),
            Lam(i + 2),
            Lit(Word::Unit),
            Request((0, 0), i + 4),
            Var(0),
            Var(0),
            Branch(i + 5, i + 6, i + 7),
            App(i + 3, i + 8),
        ]);
        let site = i + 9;
        for rhs in bindings.into_iter().rev() {
            ops.push(LetE(rhs, ops.len() - 1));
        }
        let input = Input {
            graph: Term::new(ops).unwrap(),
            binaries: vec![],
            outputs: 0,
        };
        let code = Code::from_input(&input, true);
        let Entry::Then { join, .. } = code.blocks[site].entry else {
            panic!("the condition must retain its suspension point");
        };
        let fits = n + 3 <= usize::from(DIRECT_LIMIT);
        assert_eq!(
            matches!(
                code.joins[join].action,
                Action::Left(Finish::Select { .. }, _)
            ),
            fits
        );
        assert_eq!(
            code.known.choice_counts(),
            if fits { (1, 1) } else { (0, 0) }
        );
    }
}

#[test]
fn resumed_scalar_is_evaluated_even_when_the_selected_body_ignores_it() {
    let text = r"act pick:
    our flag: () -> bool
act read:
    our number: () -> int
my inc n = n + 1
my three n = 3
say (catch (catch ((if pick::flag(): inc else: three) (read::number())):
    read::number(), j -> j 1 * 100 + j 4):
    pick::flag(), k -> k true * 10000 + k false)";
    // Both calls to read must occur. Only the first receiver uses the answers.
    check(text, b"2050303\n", (3, 6, 4));
}
