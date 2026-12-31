use super::*;

fn guard(first: usize, len: usize, stride: usize) -> GuardRun {
    GuardRun {
        first: Transport {
            edge: Crossing::Guard(first),
            grant: 1,
        },
        len,
        stride,
    }
}

// Oldest to newest, recording which layers can be removed by lexical exit.
fn unpack(mut v: &V) -> Vec<(Crossing, usize, bool)> {
    let mut layers = vec![];
    while let V::Crossed(pair, source) = v {
        let run = pair.0;
        for i in (0..run.len).rev() {
            let t = run.first.at(i * run.stride);
            layers.push((t.edge, t.grant, matches!(source, Boundary::Parameter)));
        }
        v = &pair.1;
    }
    assert!(matches!(v, V::Function(3)));
    layers.reverse();
    layers
}

fn protected(run: GuardRun) -> V {
    let mut v = V::Function(3);
    for i in 0..run.len {
        v = v.wrap(
            GuardRun::single(run.first.at(i * run.stride)),
            Boundary::Parameter,
        );
    }
    v
}

#[test]
fn forwarding_a_shared_parameter_extends_one_layer_and_exits_split_it() {
    let run = guard(2, 33, 3);
    let v = protected(run);
    assert!(
        matches!(&v, V::Crossed(pair, _) if pair.0.len == 33 && pair.0.stride == 3
        && matches!(pair.1, V::Function(3)))
    );
    let all = unpack(&v);
    for start in 0..=100 {
        for end in start..=101 {
            let left = v.clone().released(start, end);
            let expected = all
                .iter()
                .copied()
                .filter(|(e, _, _)| !matches!(e, Crossing::Guard(i) if (start..end).contains(i)));
            assert!(unpack(&left).into_iter().eq(expected));
        }
    }
    assert!(unpack(&v) == all);
}

#[test]
fn incoming_reverses_and_inverts_then_repays_a_mobile_field() {
    let run = guard(4, 128, 5);
    let mut pair = V::components([V::Small(10), V::Function(3)].into_iter().collect());
    run.incoming(&mut pair);
    let V::Tuple(xs, true) = &pair else { panic!() };
    assert!(matches!(xs[0], V::Small(10)));
    assert!(matches!(&xs[1], V::Crossed(data, _) if data.0.len == 128));
    assert!(
        unpack(&xs[1]).into_iter().eq((0..128).rev().map(|j| (
            Crossing::Release(4 + j * 5),
            1,
            false
        )))
    );
    let V::Tuple(xs, true) = pair.transported(run) else {
        panic!()
    };
    assert!(matches!(xs[1], V::Function(3)));
}

#[test]
fn bulk_transport_matches_a_stack_of_single_signed_edges() {
    for stride in 1..=4 {
        let v = protected(guard(3, 9, stride));
        let last = 3 + stride * 8;
        for step in 1..=4 {
            for len in 1..=1 + last / step {
                for grant in [1, 2] {
                    let run = GuardRun {
                        first: Transport {
                            edge: Crossing::Release(last),
                            grant,
                        },
                        len,
                        stride: step,
                    };
                    let mut expected = unpack(&v);
                    for i in 0..len {
                        let id = last - i * step;
                        if expected.last() == Some(&(Crossing::Guard(id), grant, true)) {
                            expected.pop();
                        } else {
                            expected.push((Crossing::Release(id), grant, false));
                        }
                    }
                    let out = v.clone().transported(run);
                    assert!(unpack(&out) == expected);
                    let left = out.released(0, usize::MAX);
                    assert!(
                        unpack(&left)
                            .into_iter()
                            .eq(expected.into_iter().filter(|x| !x.2))
                    );
                }
            }
        }
    }
}

#[test]
fn a_release_is_not_a_guard_and_an_incomplete_interval_is_not_enough() {
    let run = guard(7, 20, 4);
    assert!(run.first.covered(20, 4, 7, 77));
    assert!(!run.first.covered(20, 4, 7, 76));
    assert!(!run.first.covered(20, 4, 8, 99));
    assert!(!run.outer().inverse().covered(20, 4, 0, 100));
    assert!(guard(0, 2, usize::MAX).extend(run.first).is_none());
}
