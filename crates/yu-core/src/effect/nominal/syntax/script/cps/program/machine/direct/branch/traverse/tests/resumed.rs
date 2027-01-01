use super::*;

fn compare(p: &Program, len: usize, depth: usize) {
    let run = |debug| {
        let mut state = (0, 0, 0, 0);
        let mut report = Report::default();
        let out = execute_with::<false>(p, depth, &mut report, None, debug, |m| {
            state = (m.serial, m.activation, m.boundaries, m.crossings);
            true
        });
        (out, state, report.grouped_steps)
    };
    let (out, state, done) = run(false);
    let (ordinary, expected, _) = run(true);
    assert_eq!(out, ordinary, "depth {depth}");
    if out.is_ok() {
        assert_eq!(state, expected);
        assert_eq!(done, len);
    } else {
        assert_eq!(done, 0);
    }
}

const ONE: &str = r#"act ask:
    our get: int -> int
my walk n k a b = if n == 0: k b else: walk (n-1) k (a+n) (b+a)
my one i = catch (ask::get i * 2 + 1):
    ask::get x, k -> walk 64 k x 5
    v -> v * 100
say: (0..<512).fold 0: \s i -> s + one i"#;

#[test]
fn a_local_request_preserves_serials_and_guard_counts() {
    let p = Prelude::standard()
        .unwrap()
        .compile_cps_program_at(ONE.into(), None)
        .unwrap();
    compare(&p.0, 512, 65536);
    check(ONE, "106206720\n", 512);
}

fn verify(src: &str, len: usize) {
    let p = Prelude::standard()
        .unwrap()
        .compile_cps_program_at(src.into(), None)
        .unwrap();
    compare(&p.0, len, 65536);
    assert_eq!(p.run(65536).unwrap(), p.observe(65536).unwrap().0);
    #[cfg(not(target_family = "wasm"))]
    {
        let mut bytes = vec![];
        p.encode(&mut bytes).unwrap();
        let restored =
            crate::effect::nominal::syntax::script::cps::Program::decode(&bytes).unwrap();
        compare(&restored.0, len, 65536);
    }
}

#[test]
fn odd_mutual_tail_uses_its_own_slot_depth_and_reply_thunk() {
    let src = r#"act ask:
    our get: int -> int
my ping n k a b = if n == 0: k b else: pong (a+n) (b+a) (n-1) k
my pong a b n k = if n == 0: k (b+10) else: ping (n-1) k (a+n) (b+a)
my one i = catch (ask::get i * 2 + 1):
    ask::get x, k -> ping 49 k x 5
    v -> v * 100
say: (0..<128).fold 0: \s i -> s + one i"#;
    check(src, "10835712\n", 128);
    verify(&src.replace("ping 49 k", "ping 1 k"), 128);
    let mut p = Prelude::standard()
        .unwrap()
        .compile_cps_program_at(src.into(), None)
        .unwrap();
    for depth in [0, 1, 23, 24, 25, 26, 27, 64] {
        compare(&p.0, 128, depth);
    }
    let grant = p.0.functions[0].grants + 1;
    p.0.permissions[grant] = Permission::Glob;
    compare(&p.0, 128, 65536);
}

#[test]
fn a_range_and_an_unsorted_list_use_the_same_reply() {
    let begin = ONE.split_once("say:").unwrap().0;
    for (name, inputs) in [
        ("range", "((-30)..<98)".to_owned()),
        (
            "mixed",
            format!(
                "[{}]",
                (0..128)
                    .map(|i| ((i * 7) % 23 - 11).to_string())
                    .collect::<Vec<_>>()
                    .join(",")
            ),
        ),
        ("same", format!("[{}]", ["3"; 128].join(","))),
    ] {
        let src = format!("{begin}my {name} = {inputs}\nsay: {name}.map one");
        verify(&src, 128);
        let src = format!("{begin}my {name} = {inputs}\nsay: {name}.fold 71: \\s i -> s - one i");
        verify(&src, 128);
    }
}

#[test]
fn batch_and_cyclic_updates_keep_both_integer_width_checks() {
    let src = r#"act ask:
    our get: int -> int
my go k x n = if n == 0: k x else: go k (x+n) (n-1)
my one i = catch (ask::get i + 1):
    ask::get x, k -> go k x 16
say: (0..<128).fold 7: \s i -> s + one i"#;
    verify(src, 128);
    verify(
        &src.replace("0..<128", "9223372036854775544..9223372036854775671"),
        0,
    );
    verify(
        &src.replace("0..<128", "(-200)..(-72)")
            .replace("fold 7", "fold 9223372036854775807")
            .replace("s + one", "s - one"),
        0,
    );
    verify(
        &ONE.replace("0..<512", "9223372036854775679..9223372036854775807"),
        0,
    );
}

#[test]
fn sampling_matching_endpoints_never_justifies_interior_branches_or_products() {
    let src = ONE.replace("0..<512", "0..<128");
    for other in [
        src.replace("k b else:", "k (b*b) else:"),
        src.replace("k b else:", "(if b == 91461: k 9 else: k b) else:"),
        src.replace("walk 64 k", "walk x k"),
        src.replace("i * 2", "i * i"),
        src.replace("k b else:", "k b + a else:"),
    ] {
        verify(&other, 0);
    }
}

#[test]
fn an_indexed_slice_keeps_its_offset_and_the_order_of_subtraction() {
    let begin = ONE.split_once("say:").unwrap().0;
    let src = format!(
        "{begin}my xs = ((-57)..<100).map: \\j -> j\nsay: (17..<90).fold 9: \\s i -> one xs[i] - s"
    );
    verify(&src, 73);
    verify(&src.replace("17..<90", "17..<80"), 63);
    verify(&src.replace("17..<90", "17..<24"), 0);
}

#[test]
fn intermediate_overflow_before_cancellation_abandons_the_group() {
    let src = ONE.replace("i * 2 + 1", "i * 2000000000 * 2000000000 * 0");
    verify(&src, 0);
}

const SEGMENTS: &str = r#"act ask:
    our get: int -> int
my ping n k x = if n == 0: k x else: pong (x+1) (n-1) k
my pong x n k = if n == 0: k (x+10) else: ping (n-1) k (x+2)
my one i =
    my steps = if i < 512: 8 else: 9
    catch (ask::get i * 2 + 1):
        ask::get x, k -> ping steps k x
        v -> v * 100
say: (0..<1024).fold 0: \s i -> s + one i"#;

#[test]
fn both_sides_charge_their_own_guards_and_depth_before_commit() {
    verify(SEGMENTS, 1024);
    let prefix = SEGMENTS.split_once("say:").unwrap().0;
    for predicate in [
        "i < 0", "i < 1", "i > 0", "i > 21", "i > 22", "i > 23", "i < 24",
    ] {
        let src = format!(
            "{}say: (0..<24).map one",
            prefix.replace("i < 512", predicate)
        );
        verify(&src, 24);
    }
    let src = SEGMENTS
        .replace("0..<1024", "504..<520")
        .replace("8 else: 9", "1 else: 23")
        .replace("s + one", "s - one");
    let p = Prelude::standard()
        .unwrap()
        .compile_cps_program_at(src.into(), None)
        .unwrap();
    for depth in 0..=15 {
        compare(&p.0, 16, depth);
    }
    verify(&SEGMENTS.replace("8 else: 9", "8 else: 0"), 0);
    verify(&SEGMENTS.replace("i < 512", "i == 512"), 0);
}

#[test]
fn a_direct_tail_reply_needs_no_helper_depth() {
    let src = ONE.replace("walk 64 k x 5", "k x");
    // The sum of the first 512 odd numbers is 512 squared.
    check(&src, "262144\n", 512);
    let fixed = SEGMENTS
        .replace("ping steps k x", "k steps")
        .replace("ask::get i * 2 + 1", "ask::get i + steps");
    check(&fixed, "17408\n", 1024);
    verify(&src.replace("0..<512", "0..<8"), 8);
    verify(&src.replace("0..<512", "0..<7"), 0);
    verify(&src.replace("k x\n", "k x + 1\n"), 0);
    verify(&src.replace("k x\n", "k x + k x\n"), 0);
}
