//! Independent oracle: for every candidate, compute the signed sum of
//! all crossings above it with a matching activation below it. A nearer
//! installation of the same id ends that history.
use super::{
    Code, Crossing, Env, Frame, Mode, Op, Saved, Stats, Term, V, Word, evidence::Context,
    route::Route,
};

fn visible(frames: &[Frame], i: usize) -> bool {
    if !matches!(frames[i], Frame::Handler { .. }) {
        return false;
    }
    (0..2).all(|id| {
        let installed = |frame: &Frame| matches!(frame, Frame::Activation(j) if *j == id);
        if !frames[..i].iter().any(installed) {
            return true;
        }
        frames[i + 1..]
            .iter()
            .take_while(|f| !installed(f))
            .map(|f| match f {
                Frame::Crossing(Crossing::Guard(j)) if *j == id => 1,
                Frame::Crossing(Crossing::Release(j)) if *j == id => -1,
                _ => 0,
            })
            .sum::<i32>()
            == 0
    })
}

#[test]
fn every_six_frame_path_agrees_with_per_handler_signed_visibility() {
    let term = Term::new(vec![Op::Lit(Word::Unit), Op::Request((0, 0), 0)]).unwrap();
    let code = Code::lower(&term, true);
    for pattern in 0..7usize.pow(6) {
        let mut n = pattern;
        let frames: [Frame; 6] = std::array::from_fn(|_| {
            let tag = n % 7;
            n /= 7;
            match tag {
                0 => Frame::Handler {
                    installation: 0,
                    slot: 0,
                    ret: 0,
                    arm: 0,
                    env: Env::default(),
                },
                1 | 2 => Frame::Crossing(Crossing::Guard(tag - 1)),
                3 | 4 => Frame::Crossing(Crossing::Release(tag - 3)),
                _ => Frame::Activation(tag - 5),
            }
        });
        let expected = (0..frames.len()).rev().find(|&i| visible(&frames, i));
        let saved = Saved::Flat(frames.into());
        for mode in [Mode::Scan, Mode::JumpIndex, Mode::Slices] {
            let mut ctx = Context::new(&code, mode);
            let mut stats = Stats::default();
            ctx.invoke(&saved, V::Leaf(Word::Unit), &mut stats);
            assert_eq!(
                ctx.find(&code, 0, Route::Outer(0), &mut stats).ok(),
                expected,
                "pattern {pattern} mode {mode:?}"
            );
        }
    }
}

#[test]
fn added_guards_alone_never_need_another_candidate() {
    use super::crossing::Visibility;
    let mut search = Visibility::default();
    search.cross(Crossing::Guard(0));
    for frame in (1..=4096).rev() {
        assert!(!search.offer(frame));
        if frame == 2048 {
            search.cross(Crossing::Guard(1));
        }
    }
    assert_eq!(search.retained(), 1);
    search.activate(0);
    assert!(!search.offer(0));
    assert_eq!(search.retained(), 2);
    // The second activation escaped. Its guard alone cannot deny frame 0.
    assert_eq!(search.select(), Some(0));
}

#[test]
fn a_balanced_path_can_still_disqualify_an_earlier_candidate() {
    use super::crossing::Visibility;
    for installed in [true, false] {
        let mut search = Visibility::default();
        search.cross(Crossing::Guard(4));
        assert!(!search.offer(3));
        search.cross(Crossing::Release(4));
        assert!(!search.offer(1));
        if installed {
            search.activate(4);
        }
        assert_eq!(search.select(), Some(if installed { 1 } else { 3 }));
    }
}
