use super::*;

fn leaf(items: &[usize]) -> Rc<Closure> {
    Rc::new(Closure {
        tag: 0,
        fields: Fields::Pack(
            items
                .iter()
                .map(|&tag| {
                    Slot::Closure(Rc::new(Closure {
                        tag,
                        fields: Fields::Pack(Box::default()),
                    }))
                })
                .collect(),
        ),
    })
}

fn concatenate(
    x: &Rc<Closure>,
    a: usize,
    b: usize,
    y: &Rc<Closure>,
    c: usize,
    d: usize,
) -> Option<Rc<Closure>> {
    let number = |v: usize| Slot::scalar(Value::Num(v.into()));
    append(
        &[
            Slot::Closure(x.clone()),
            number(a),
            number(b),
            Slot::Closure(y.clone()),
            number(c),
            number(d),
        ],
        1,
        [[0, 1, 2], [3, 4, 5]],
    )
}

fn tag(xs: &Closure, i: usize) -> Option<usize> {
    Some(array(xs.array_item(i)?)?.tag)
}

#[test]
fn addresses_skip_whole_subtrees_only() {
    let row = leaf(&[0, 1, 2, 3, 4]);
    let mut root = row.clone();
    let mut expected = vec![0, 1, 2, 3, 4];
    let mut saved = Vec::new();
    for k in 0..2075 {
        let n = expected.len();
        let lo = usize::from(k % 101 == 0);
        let hi = n - usize::from(k % 43 == 0);
        root = if k % 3 == 1 {
            expected = [vec![1, 2], expected[lo..hi].to_vec()].concat();
            concatenate(&row, 1, 3, &root, lo, hi)
        } else {
            expected = [expected[lo..hi].to_vec(), vec![3, 4]].concat();
            concatenate(&root, lo, hi, &row, 3, 5)
        }
        .unwrap();
        if k % 257 == 0 {
            saved.push((root.clone(), expected.clone()));
        }
    }
    saved.push((root, expected));
    for (xs, values) in saved {
        assert_eq!(xs.array_len(), values.len());
        assert!(xs.array_item(values.len()).is_none());
        for (i, value) in values.into_iter().enumerate() {
            assert_eq!(tag(&xs, i), Some(value));
        }
    }
}

#[test]
fn bounds_and_huge_sharing_do_not_require_flattening() {
    let mut xs = leaf(&[1, 2]);
    assert!(concatenate(&xs, 1, 0, &xs, 0, 2).is_none());
    assert!(concatenate(&xs, 0, 3, &xs, 0, 2).is_none());
    for _ in 1..usize::BITS - 1 {
        let n = xs.array_len();
        xs = concatenate(&xs, 0, n, &xs, 0, n).unwrap();
    }
    let n = xs.array_len();
    assert_eq!(n, 1usize << (usize::BITS - 1));
    assert!(concatenate(&xs, 0, n, &xs, 0, n).is_none());
    let small = concatenate(&xs, n - 3, n, &xs, 1, 2).unwrap();
    assert_eq!(tag(&small, 0), Some(2));
    assert_eq!(tag(&small, 1), Some(1));
    assert_eq!(tag(&small, 3), Some(2));
    assert_eq!(tag(&small, 4), None);
}

#[test]
fn long_left_and_right_chains_drop_iteratively() {
    let one = leaf(&[42]);
    let mut left = leaf(&[17]);
    let mut right = left.clone();
    for n in 1..=32768 {
        left = concatenate(&left, 0, n, &one, 0, 1).unwrap();
        right = concatenate(&one, 0, 1, &right, 0, n).unwrap();
    }
    assert_eq!(tag(&left, 0), Some(17));
    assert_eq!(tag(&right, 32768), Some(17));
    assert_eq!(tag(&left, 32767), Some(42));
    assert_eq!(tag(&right, 1), Some(42));
}
