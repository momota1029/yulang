//! A shared code entry must never share an argument value or a continuation.
use super::elide::known::{Node, Operand, Site};
use super::lower::Analysis;
use super::{Code, Mode, Op, Stats, source};
use yu_core::effect::nominal::syntax::Prelude;

fn check(text: &str, expected: &[u8], inspect: impl FnOnce(&Code<'_>)) {
    let lib = Prelude::standard().unwrap();
    let (script, input) = lib.compile_cps_input(text.into()).unwrap();
    assert_eq!(source::original(&script).unwrap(), expected);
    let packed = Code::with_analysis(&input, true, Analysis::Packed);
    let known = Code::from_input(&input, true);
    inspect(&known);
    for mode in Mode::ALL {
        let run = |code: &Code<'_>| {
            let mut stats = Stats::default();
            let bytes = source::execute(code, &input, mode, &mut stats).unwrap();
            assert_eq!(bytes, expected);
            (stats.chosen, stats.captures, stats.resumes, stats.joins)
        };
        assert_eq!(run(&packed), run(&known));
    }
}

fn calls(code: &Code<'_>) -> Vec<Operand> {
    (0..code.source.len())
        .filter_map(|i| match code.known.at(i) {
            Site::Call { body, .. } => Some(body),
            _ => None,
        })
        .collect()
}

#[test]
fn relay_skips_all_function_bindings_and_shares_nested_code() {
    check(include_str!("examples/relay.yu"), b"36\n", |code| {
        let Site::Closed(end) = code.known.at(code.source.len() - 1) else {
            panic!()
        };
        assert!(matches!(code.source[end], Op::Pair(..)));
        let entries = calls(code);
        assert_eq!(entries.len(), 1);
        let nodes = &code.known.nodes;
        let Operand::Expr(entry) = entries[0] else {
            panic!()
        };
        let Node::Binary(_, Operand::Expr(a), Operand::Expr(b)) = nodes[entry] else {
            panic!()
        };
        let (Node::Enter(x), Node::Enter(y)) = (nodes[a], nodes[b]) else {
            panic!()
        };
        assert_eq!(x, y);
        // Only inc and twice take a scalar parameter.
        let params = nodes
            .iter()
            .filter(|n| {
                matches!(
                    n,
                    Node::Binary(_, Operand::Param, _)
                        | Node::Call {
                            arg: Operand::Param,
                            ..
                        }
                )
            })
            .count();
        assert_eq!(params, 2);
    });
}

#[test]
fn aliases_share_versions_but_distinct_callbacks_do_not() {
    check(
        include_str!("examples/variants.yu"),
        b"7\n17\n7\n",
        |code| {
            let sites = calls(code);
            assert_eq!(sites.len(), 3);
            assert_eq!(sites[0], sites[2]);
            assert_ne!(sites[0], sites[1]);
        },
    );
}

#[test]
fn scalar_arguments_are_values_not_specialization_keys() {
    check(
        "our square n = n * n\nsay (square 3)\nsay (square 8)",
        b"9\n64\n",
        |code| {
            let sites = calls(code);
            assert_eq!(sites.len(), 2);
            assert_eq!(sites[0], sites[1]);
        },
    );
}

#[test]
fn full_version_table_keeps_earlier_entries_and_falls_back() {
    let text = r"our run f = f 2
my a x = x + 1
my b x = x + 2
my c x = x + 3
my d x = x + 4
my e x = x + 5
say (run a)
say (run b)
say (run c)
say (run d)
say (run e)
say (run a)";
    check(text, b"3\n4\n5\n6\n7\n3\n", |code| {
        let sites = calls(code);
        assert_eq!(sites.len(), 5);
        assert_eq!(sites[0], sites[4]);
    });
}

#[test]
fn computed_captures_and_conditional_targets_keep_their_environment() {
    check(
        "my z = 1 + 2\nour add x = x + z\nour run f = f 5\nsay (run add)",
        b"8\n",
        |code| {
            assert!(calls(code).is_empty());
        },
    );
    check(include_str!("examples/repeated.yu"), b"36\n", |code| {
        assert!(calls(code).is_empty());
    });
}

#[test]
fn scalar_payload_is_read_at_each_call_and_branch() {
    check(include_str!("examples/payload.yu"), b"12\n", |code| {
        assert_eq!(calls(code).len(), 1);
    });
    let src = include_str!("examples/payload.yu").replace("put(4)", "put(7)");
    check(&src, b"5\n", |code| assert_eq!(calls(code).len(), 1));
}

#[test]
fn one_forwarding_body_still_accepts_a_suspending_callback() {
    check(include_str!("examples/mixed.yu"), b"14\n116\n", |code| {
        assert_eq!(calls(code).len(), 1);
    });
}

#[test]
fn effectful_choice_is_evaluated_even_when_the_argument_is_unused() {
    let src = r"act ask:
    our get: () -> bool
our ignore f = 3
say (catch (ignore (if ask::get(): (\x -> x + 1) else: (\x -> x + 2))): ask::get(), k -> k true + k false)";
    check(src, b"6\n", |code| assert!(calls(code).is_empty()));
}

#[test]
fn repeated_subcalls_share_code_but_still_consume_fuel() {
    use super::Stop;
    use std::fmt::Write;
    let mut src = "our f0 x = x\n".to_owned();
    for i in 1..=9 {
        let j = i - 1;
        writeln!(src, "our f{i} x = f{j} x + f{j} x").unwrap();
    }
    src.push_str("say (f9 1)");
    check(&src, b"512\n", |code| {
        assert_eq!(calls(code).len(), 1);
        assert!(code.known.nodes.len() <= 9 * 3);
        assert!(matches!(
            code.run(Mode::Adaptive, &mut Stats::default(), 150),
            Err(Stop::Fuel)
        ));
    });
}

#[test]
fn specialized_values_survive_overflow_and_boolean_results() {
    let src = r"our twice n = n + n
our large f = f 18446744073709551616
our check x = if x == true: 3 else: 7
say (large twice)
say (check false)";
    check(src, b"36893488147419103232\n7\n", |code| {
        assert_eq!(calls(code).len(), 2)
    });
}

#[test]
fn a_closed_suffix_reenters_under_each_resumption() {
    let src = r"act choose:
    our get: () -> int
our inc n = n + 1
our apply f = f 10
say (catch (choose::get() + apply inc): choose::get(), k -> k 3 + k 4)";
    check(src, b"29\n", |code| assert_eq!(calls(code).len(), 1));
}
