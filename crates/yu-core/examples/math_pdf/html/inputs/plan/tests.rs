use super::*;
use serde_json::{Value, json};

fn count() -> Value {
    json!(["d", "次元", 2, 4, 3])
}

fn terms() -> Value {
    json!(["k", "項数", 1, 4, 2])
}

fn part(tree: Value) -> String {
    format!("{OPEN}{tree}{CLOSE}")
}

#[test]
fn a_cell_joins_only_reachable_answers_even_in_reverse_order() {
    let d = part(json!([[count()], 2, ["2", "3", "4"]]));
    let k = part(json!([[count(), terms()], 1, ["1", "2", "3", "4"]]));
    for text in [format!("{d}/{k}/{d}"), format!("{k}/{d}/{k}")] {
        let mut controls = Controls::default();
        let rows = Variants::prepare(&mut controls, &text).unwrap();
        assert_eq!(rows.content.len(), 9);
        assert_eq!(controls.axes.len(), 2);
        assert_eq!(controls.axes[1].parent, Some(0));
        let choice = &controls.slots[0].choice;
        for i in 2..=4 {
            for j in 1..=4 {
                let n = choice.select(|a| [i, j][a]);
                if i < j {
                    assert!(n.is_none());
                } else {
                    let expected = if text.starts_with(&d) {
                        format!("{i}/{j}/{i}")
                    } else {
                        format!("{j}/{i}/{j}")
                    };
                    assert_eq!(rows.content[n.unwrap()], expected);
                }
            }
        }
        assert_eq!(Some(rows.initial), choice.select(|a| [3, 2][a]));
    }
}

#[test]
fn changing_the_set_of_reads_does_not_cross_branches() {
    let text = part(json!([
        [count()],
        2,
        [
            "fixed",
            [[count(), terms()], 1, ["same", "a", "same"]],
            [[count(), terms()], 1, ["b", "b", "c", "d"]]
        ]
    ]));
    let mut controls = Controls::default();
    let rows = Variants::prepare(&mut controls, &text).unwrap();
    assert_eq!(rows.content, ["fixed", "same", "a", "b", "c", "d"]);
    assert_eq!(rows.content[rows.initial], "a");
    let choice = &controls.slots[0].choice;
    let fixed = choice
        .select(|i| {
            assert_eq!(i, 0);
            2
        })
        .unwrap();
    assert_eq!(rows.content[fixed], "fixed");
}

#[test]
fn independent_large_ranges_do_not_create_a_cartesian_product() {
    let mut controls = Controls::default();
    for i in 0..10 {
        let answers: Vec<_> = (1..=100).map(|n| n.to_string()).collect();
        let text = part(json!([
            [[format!("x{i}"), "Input", 1, 100, 42]],
            1,
            answers
        ]));
        let rows = Variants::prepare(&mut controls, &text).unwrap();
        assert_eq!(rows.content.len(), 100);
        assert_eq!(rows.content[rows.initial], "42");
    }
    assert_eq!(controls.slots.len(), 10);
}

#[test]
fn ancestors_and_siblings_work_in_every_read_order() {
    // c <= a <= d and b <= d. In particular a and b need not be ordered.
    let d = json!(["d", "D", -1, 1, 0]);
    let a = json!(["a", "A", -2, 1, 0]);
    let b = json!(["b", "B", -2, 1, 0]);
    let c = json!(["c", "C", -3, 1, 0]);
    let inputs = [
        part(json!([[d], -1, ["-1", "0", "1"]])),
        part(json!([[d, a], -2, ["-2", "-1", "0", "1"]])),
        part(json!([[d, b], -2, ["-2", "-1", "0", "1"]])),
        part(json!([[d, a, c], -3, ["-3", "-2", "-1", "0", "1"]])),
    ];
    let mut legal = Vec::new();
    for d in -1..=1 {
        for a in -2..=d {
            for b in -2..=d {
                for c in -3..=a {
                    legal.push([d, a, b, c]);
                }
            }
        }
    }
    let names = ["d", "a", "b", "c"];
    for i in 0..4 {
        for j in (0..4).filter(|&j| j != i) {
            for k in (0..4).filter(|&k| k != i && k != j) {
                let order = [i, j, k, 6 - i - j - k];
                let mut controls = Controls::default();
                let text = order.map(|p| inputs[p].as_str()).join("/");
                let rows = Variants::prepare(&mut controls, &text).unwrap();
                let indices: Vec<_> = controls
                    .axes
                    .iter()
                    .map(|axis| names.iter().position(|&s| s == axis.key).unwrap())
                    .collect();
                assert_eq!(rows.content.len(), legal.len());
                for values in &legal {
                    let n = controls.slots[0]
                        .choice
                        .select(|p| values[indices[p]])
                        .unwrap();
                    assert_eq!(
                        rows.content[n],
                        order.map(|p| values[p].to_string()).join("/")
                    );
                }
            }
        }
    }
}

#[test]
fn incomplete_or_inconsistent_decisions_fail_before_publication() {
    for request in [
        json!([[count()], 2, ["only", "two"]]),
        json!([[count()], 1, ["too", "low", "here"]]),
        json!([[count(), count()], 2, ["a", "b", "c"]]),
        json!([[["d", "", 1, 2, 1]], 1, ["a", "b"]]),
        json!([[["bad&key", "x", 1, 2, 1]], 1, ["a", "b"]]),
        json!([[count(), ["k", "k", 3, 4, 3]], 3, ["a", "b"]]),
        json!([[count(), ["k", "k", 1, 4, 4]], 1, ["a", "b", "c", "d"]]),
        json!([[count()], 2, ["a", "b", "<yu-choices>"]]),
    ] {
        assert!(Variants::prepare(&mut Controls::default(), &part(request)).is_err());
    }
    let mut controls = Controls::default();
    Variants::prepare(&mut controls, &part(json!([[count()], 2, ["2", "3", "4"]]))).unwrap();
    let other = part(json!([[["d", "別の次元", 2, 4, 3]], 2, ["2", "3", "4"]]));
    assert!(Variants::prepare(&mut controls, &other).is_err());
}
