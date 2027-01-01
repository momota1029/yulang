use super::*;

fn check(source: &str, expected: &[u8], count: usize) -> Report {
    let (s, p) = Prelude::standard()
        .unwrap()
        .compile_cps_at(source.into(), None)
        .unwrap();
    let mut out = Vec::new();
    s.run_with_host(&mut out, 64, Host::Preview).unwrap();
    assert_eq!(out, expected);
    let (actual, report) = p.observe(64).unwrap();
    assert_eq!(actual, out);
    assert_eq!(p.run(64).unwrap(), out);
    assert_eq!(
        report.shallow_resumes, count,
        "{:?} {:?} {:?}",
        p.0.handlers, p.0.code, p.0.operands
    );
    let mut general = Report::default();
    // Disable direct replies and exercise the ordinary packet path.
    assert_eq!(
        execute_with::<true>(&p.0, 64, &mut general, None, true, |_| true).unwrap(),
        out
    );
    assert_eq!(general.shallow_resumes, 0);
    assert_eq!(report.chosen, general.chosen);
    assert_eq!(report.resumes, general.resumes);
    for depth in [0, 1, 2, 8] {
        let plain = execute_with::<true>(&p.0, depth, &mut Report::default(), None, true, |_| true);
        assert_eq!(p.run(depth), plain);
    }
    #[cfg(not(target_family = "wasm"))]
    {
        let mut bytes = vec![];
        p.encode(&mut bytes).unwrap();
        let decoded = crate::effect::nominal::syntax::script::cps::Program::decode(&bytes).unwrap();
        let (result, t) = decoded.observe(64).unwrap();
        assert_eq!(result, actual);
        assert_eq!(t.shallow_resumes, count);
    }
    report
}

#[test]
fn shallow_result_skips_the_normal_arm() {
    let t = check(
        r#"act ask:
    our get: int -> int
say: catch (ask::get 4):
    ask::get x, k -> k x
    v -> v*100"#,
        b"4\n",
        1,
    );
    assert_eq!(
        (t.captures, t.saved_registers, t.restored_registers),
        (0, 0, 0)
    );
}

#[test]
fn strict_computation_and_the_caller_survive_a_deep_suffix() {
    let t = check(
        r#"act ask:
    our get: int -> int
my go n i = if n == 0: ask::get i else: 1 + go (n-1) i
my one i = catch (go 8 i + i):
    ask::get x, k -> k (x*2 + i)
    v -> v*100
say: one 3"#,
        b"20\n",
        1,
    );
    assert_eq!(t.captures, 0);
}

#[test]
fn another_request_finds_the_outer_installation() {
    check(
        r#"act ask:
    our get: () -> int
my twice () = ask::get()*10 + ask::get()
my inner () = catch twice():
    ask::get(), k -> k 3
    v -> v*100
say: catch inner():
    ask::get(), k -> k 7
    v -> 999"#,
        b"37\n",
        1,
    );
}

#[test]
fn two_shots_keep_the_first_snapshot_and_move_the_last() {
    let t = check(
        r#"act ask:
    our get: int -> int
my one i = catch (ask::get i + 1):
    ask::get x, k -> k x + k (x+1)
say: one 3"#,
        b"9\n",
        0,
    );
    assert_eq!((t.captures, t.resumes, t.consumed), (1, 2, 1));
}

#[test]
fn the_arm_can_use_the_payload_after_resuming() {
    for (body, answer) in [
        ("ask::get i", &b"7\n"[..]),
        ("ask::get i * 2", b"11\n"),
        ("step i", b"12\n"),
    ] {
        let t = check(
            &format!(
                r#"act ask:
    our get: int -> int
my step i = ask::get i * 2 + 1
my one i = catch ({body}):
    ask::get x, k -> k (x+1) + x
say: one 3"#
            ),
            answer,
            1,
        );
        assert_eq!(t.captures, 0);
    }
}

#[test]
fn a_named_but_unread_shot_needs_no_snapshot() {
    let t = check(
        r#"act ask:
    our get: int -> int
my one i = catch (ask::get i + 1):
    ask::get x, k -> x
say: one 3"#,
        b"3\n",
        0,
    );
    assert_eq!((t.captures, t.resumes), (0, 0));
}

#[test]
fn a_call_that_receives_the_shot_can_resume_it_twice() {
    let t = check(
        r#"act ask:
    our get: int -> int
my both f x = f x + f (x+1)
my one i = catch (ask::get i + 1):
    ask::get x, k -> both k x
say: one 3"#,
        b"9\n",
        0,
    );
    assert_eq!((t.captures, t.resumes), (1, 2));
}

#[test]
fn a_younger_cell_moves_and_an_older_cell_stays_shared() {
    check(
        r#"act ask:
    our get: int -> int
my one i = {
    my $old = 5
    my result = catch ({my $new = 2; my v = ask::get i; &new = $new + v; &old = $old + v; $new}):
        ask::get x, k -> k x
    result*10 + $old
}
say: one 3"#,
        b"58\n",
        1,
    );
}
