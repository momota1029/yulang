use super::*;

#[test]
fn an_empty_prefix_agrees_with_signed_callback_search() {
    // Either direction through a callback, singleton owners, repeated
    // and out-of-order activations including a compressed pair.
    let mut accepted = 0;
    for mut code in 0..7_usize.pow(6) {
        let mut exact = Visibility::default();
        let mut pending = Pending::default();
        let mut handled = true;
        for _ in 0..6 {
            let digit = code % 7;
            code /= 7;
            match digit {
                0..=3 => {
                    let edge = if digit < 2 {
                        Crossing::Guard(digit)
                    } else {
                        Crossing::Release(digit - 2)
                    };
                    exact.callback(edge);
                    handled &= pending.cross(edge, 1, 1);
                }
                _ => {
                    let first = usize::from(digit == 5);
                    let n = 1 + usize::from(digit == 6);
                    for id in (first..first + n).rev() {
                        exact.activate(id);
                    }
                    pending.activate(first, n);
                }
            }
        }
        if handled && pending.0.is_empty() {
            assert!(exact.offer(42));
            assert_eq!(exact.select(), Some(42));
            accepted += 1;
        }
    }
    assert!(accepted > 1000);
}

#[test]
fn gaps_capacity_and_unpaired_guards_decline_conservatively() {
    let mut p = Pending::default();
    assert!(p.cross(Crossing::Guard(3), 16, 4));
    assert!(!p.cross(Crossing::Guard(67), 1, 1));
    p.activate(4, 60);
    assert_eq!(p.0.as_slice(), &[3]);
    p.activate(3, 1);
    assert!(p.0.is_empty());
    assert!(!p.cross(Crossing::Release(3), 1, 1));
    assert!(!p.cross(Crossing::Guard(1), usize::MAX, 1));
    assert!(p.cross(Crossing::Guard(1), 2, 2));
    p.activate(1, 1);
    p.activate(3, 1);
    assert_eq!(p.0.as_slice(), &[1]);
}
