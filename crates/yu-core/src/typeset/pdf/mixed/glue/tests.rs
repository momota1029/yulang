use super::*;

fn claims() -> [Claim; 3] {
    [(1, 1, Some(9)), (1, 3, Some(12)), (0, 1, None)].map(|(order, weight, limit)| Claim {
        at: 0,
        flex: Flex {
            order,
            weight,
            limit,
        },
    })
}

#[test]
fn capped_shares_saturate_before_lower_orders() {
    for (room, expected) in [
        (20, [8, 12, 0]),
        (25, [9, 12, 4]),
        (2, [1, 1, 0]),
        (1, [0, 1, 0]),
    ] {
        let mut claims = claims();
        for (i, c) in claims.iter_mut().enumerate() {
            c.at = i;
        }
        let mut widths = [0; 3];
        assert_eq!(distribute(&mut claims, room, &mut widths, false), 0);
        assert_eq!(widths, expected);
    }
}

#[test]
fn shrinking_is_bounded_and_uses_the_same_weighted_rule() {
    let mut cs = claims();
    cs[1].at = 1;
    let mut widths = [10, 14];
    assert_eq!(distribute(&mut cs[..2], 23, &mut widths, true), 2);
    assert_eq!(widths, [1, 2]);
}

fn ends(widths: &[u64], keep: bool, shrink: u32) -> Vec<usize> {
    let mut sum = 0;
    let pieces: Vec<_> = widths
        .iter()
        .enumerate()
        .map(|(i, &width)| {
            let start_column = sum;
            sum += width;
            typeset::Piece {
                end: i + 1,
                visible: i + 1,
                start_column,
                end_column: sum,
                hard: i + 1 == widths.len(),
                last: i + 1 == widths.len(),
                heading: false,
                tracks_start: 0,
                tracks_end: 0,
            }
        })
        .collect();
    let slot = Slot {
        word: false,
        byte: widths.len() - 1,
        glyph: widths.len() - 1,
        glue: Glue {
            width: 100,
            keep,
            stretch: Flex {
                order: 1,
                weight: 1,
                limit: None,
            },
            shrink: Flex {
                order: 0,
                weight: 1,
                limit: Some(shrink),
            },
        },
    };
    wrap(&pieces, &[slot], 0, |_| 1000)
        .unwrap()
        .lines
        .iter()
        .map(|l| l.source.end)
        .collect()
}

#[test]
fn prefer_reflow_to_a_detached_mark_but_allow_a_standalone_mark() {
    assert_eq!(ends(&[400, 500, 100], false, 0), [2, 3]);
    assert_eq!(ends(&[400, 500, 100], true, 0), [1, 3]);
    assert_eq!(ends(&[900, 100], true, 0), [1, 2]);
    assert_eq!(ends(&[800, 100], true, 0), [2]);
}

#[test]
fn include_the_available_shrink_in_the_break_decision() {
    assert_eq!(ends(&[850, 100], false, 50), [2]);
    assert_eq!(ends(&[851, 100], false, 50), [1, 2]);
}

#[test]
fn every_unit_is_accounted_for_even_at_equal_remainders() {
    for cap in 0..=5 {
        for weight in 1..=4 {
            for room in 0..=30 {
                let mut claims = [
                    Claim {
                        at: 1,
                        flex: Flex {
                            order: 0,
                            weight,
                            limit: Some(7),
                        },
                    },
                    Claim {
                        at: 0,
                        flex: Flex {
                            order: 0,
                            weight: 1,
                            limit: Some(cap),
                        },
                    },
                ];
                let mut w = [0, 0];
                let extra = distribute(&mut claims, room, &mut w, false);
                assert_eq!(w[0] + w[1] + extra, room);
                assert_eq!(extra, room.saturating_sub(u64::from(cap) + 7));
                assert!(w[0] <= u64::from(cap) && w[1] <= 7);
                if weight == 1 && room == 1 && cap > 0 {
                    assert_eq!(w, [1, 0]);
                }
            }
        }
    }
}
