use super::*;

fn cast(xs: V, base: Base) -> V {
    xs.widen(Some(&Shape::List(Arc::new(Shape::Number(base)))))
        .unwrap()
}

fn same_storage(xs: &V, ys: &V) -> bool {
    matches!((xs, ys), (V::List(i, l), V::List(j, r)) if i == j && Rc::ptr_eq(l, r))
}

#[test]
fn stable_scalars_on_both_ends_keep_the_checked_storage() {
    let big = V::pack(Value::Num(BigInt::from(1) << 100));
    let q = big.clone().widen(Some(&Shape::Number(Base::Rat))).unwrap();
    for (base, value) in [
        (Base::Float, V::Float((-0.0_f64).to_bits())),
        (Base::Float, V::Float(0x7ff8_0000_0000_0123)),
        (Base::Int, V::Small(-5)),
        (Base::Int, big),
        (Base::Bool, V::Bit(true)),
        (Base::Rat, q),
    ] {
        let initial = cast(
            V::flat(VecDeque::from([value.clone(), value.clone()])),
            base,
        );
        let after = initial.clone().append(V::single(value.clone())).unwrap();
        let both = V::single(value.clone()).append(after).unwrap();
        assert_eq!(initial.len().unwrap(), 2);
        assert_eq!(both.len().unwrap(), 4);
        assert!(same_storage(&both, &cast(both.clone(), base)));
        if let V::Float(bits) = value {
            for i in 0..4 {
                assert!(matches!(both.at(i), Ok(V::Float(b)) if b == bits));
            }
        }
    }
}

#[test]
fn a_different_base_still_converts_the_new_item_and_preserves_aliases() {
    let n = V::Small((1 << 53) + 1);
    let before = cast(
        V::flat(VecDeque::from([V::Small(1), V::Small(2)])),
        Base::Float,
    );
    for front in [true, false] {
        let xs = if front {
            V::single(n.clone())
                .append(cast(
                    V::flat(VecDeque::from([V::Small(1), V::Small(2)])),
                    Base::Float,
                ))
                .unwrap()
        } else {
            before.clone().append(V::single(n.clone())).unwrap()
        };
        let at = if front { 0 } else { 2 };
        let ys = cast(xs.clone(), Base::Float);
        assert!(matches!(xs.at(at), Ok(V::Small(_))));
        assert!(
            matches!(ys.at(at), Ok(V::Float(bits)) if f64::from_bits(bits) == (1_u64 << 53) as f64)
        );
    }
    let mut kind = Elements::Numbers(Base::Rat);
    kind.add(&n, false);
    assert!(matches!(kind, Elements::Plain));
}
