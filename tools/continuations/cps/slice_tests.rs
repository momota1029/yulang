use super::{Env, Frame, Saved, Stats, slices::Views};

fn frame(i: usize) -> Frame {
    Frame::Join(i, Env::default())
}

fn index(f: &Frame) -> usize {
    let Frame::Join(i, _) = f else { panic!() };
    *i
}

// Each two-frame group is private or a shared slice. Exercise adjacent
// slices, empty sides, interior cuts, and fresh pushes between two calls.
#[test]
fn every_cut_and_lookup_in_mixed_storage() {
    const N: usize = 12;
    for mask in 0..(1 << (N / 2)) {
        for start in 0..=N {
            let mut stats = Stats::default();
            let mut private = vec![];
            let mut views = Views::default();
            let mut owners = vec![];
            for i in (0..N).step_by(2) {
                if mask & (1 << (i / 2)) == 0 {
                    private.extend([frame(i), frame(i + 1)]);
                } else {
                    let saved = Saved::Flat(vec![frame(i), frame(i + 1)].into());
                    views.install(&private, &saved, &mut stats);
                    owners.push((i, saved));
                }
            }
            for i in 0..N {
                assert_eq!(index(views.get(&private, i)), i);
                assert_eq!(
                    views.find(&private, start, |f| index(f) == i),
                    (i < start).then_some(i)
                );
            }
            let suffix = views.take(&mut private, start, &mut stats);
            assert_eq!(views.len(&private), start);
            assert_eq!(suffix.len(), N - start);
            let expected = (start..N).filter(|i| mask & (1 << (i / 2)) != 0).count();
            assert_eq!(stats.recut, expected);
            // Address equality distinguishes sharing from a complete copy.
            for (base, saved) in &owners {
                saved.visit(|fs, range| {
                    for j in range {
                        let i = base + j;
                        if i < start {
                            assert!(std::ptr::eq(&fs[j], views.get(&private, i)));
                        } else {
                            let mut shared = false;
                            suffix.visit(|part, range| {
                                shared |= part[range].iter().any(|f| std::ptr::eq(&fs[j], f));
                            });
                            assert!(shared);
                        }
                    }
                });
            }
            for marker in [90, 91] {
                private.push(frame(marker));
                views.install(&private, &suffix, &mut stats);
                for i in (start..N).rev() {
                    assert_eq!(index(&views.pop(&mut private, &mut stats).unwrap()), i);
                }
                assert_eq!(index(&views.pop(&mut private, &mut stats).unwrap()), marker);
            }
            for i in (0..start).rev() {
                assert_eq!(index(&views.pop(&mut private, &mut stats).unwrap()), i);
            }
            assert!(views.pop(&mut private, &mut stats).is_none());
        }
    }
}

#[test]
fn a_second_cut_can_cross_three_older_invocations() {
    let mut stats = Stats::default();
    let mut private = vec![frame(0)];
    let mut views = Views::default();
    let original = Saved::Flat((1..=5).map(frame).collect::<Vec<_>>().into());
    for i in 6..=8 {
        views.install(&private, &original, &mut stats);
        private.push(frame(i));
    }
    let once = views.take(&mut private, 2, &mut stats);
    views.install(&private, &once, &mut stats);
    let twice = views.take(&mut private, 3, &mut stats);
    drop(once);
    drop(original);
    views.install(&private, &twice, &mut stats);
    drop(twice);
    let mut popped = vec![];
    while let Some(f) = views.pop(&mut private, &mut stats) {
        popped.push(index(&f));
    }
    assert_eq!(
        popped,
        [8, 5, 4, 3, 2, 1, 7, 5, 4, 3, 2, 1, 6, 5, 4, 3, 2, 1, 0]
    );
}

#[test]
fn partial_capture_pins_the_array_only_until_the_last_reader() {
    use std::rc::Rc;
    let mut views = Views::default();
    let mut private = vec![];
    let mut stats = Stats::default();
    let frames: Rc<[_]> = (0..64).map(frame).collect::<Vec<_>>().into();
    let backing = Rc::downgrade(&frames);
    views.install(&private, &Saved::Flat(frames), &mut stats);
    let one = views.take(&mut private, 63, &mut stats);
    assert_eq!(one.len(), 1);
    drop(views);
    assert_eq!(backing.upgrade().unwrap().len(), 64);
    let mut second = Views::default();
    second.install(&private, &one, &mut stats);
    drop(one);
    assert_eq!(index(&second.pop(&mut private, &mut stats).unwrap()), 63);
    assert!(backing.upgrade().is_none());
}

#[test]
fn compacting_every_suffix_keeps_the_contents_and_bounds_backing_storage() {
    use std::rc::Rc;
    for n in 1..=64 {
        let mut views = Views::default();
        let mut private = vec![];
        let mut stats = Stats::default();
        let frames: Rc<[_]> = (0..64).map(frame).collect::<Vec<_>>().into();
        let backing = Rc::downgrade(&frames);
        views.install(&private, &Saved::Flat(frames), &mut stats);
        private.push(frame(64));
        let suffix = views
            .take(&mut private, 64 - n, &mut stats)
            .compact(&mut stats);
        drop(views);
        let mut storage = 0;
        let mut contents = vec![];
        suffix.visit(|frames, range| {
            storage += frames.len();
            contents.extend(frames[range].iter().map(index));
        });
        assert_eq!(contents, (64 - n..=64).collect::<Vec<_>>());
        assert!(storage <= 2 * suffix.len());
        assert_eq!(stats.compacted, if n < 32 { n } else { 0 });
        assert_eq!(backing.upgrade().is_none(), n < 32);
    }
}
