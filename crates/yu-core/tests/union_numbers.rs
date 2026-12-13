use yu_core::{
    interval::{Base, Rational},
    recursive::branch::{Union, Value},
};

#[test]
fn numeric_lattice_preserves_non_numeric_alternatives() {
    use Base::*;
    let t = Union::atom;
    assert_eq!(Base::from_name("frac"), Some(Rat));
    assert_eq!(t(Int).lub(t(Float)), t(Float));
    assert_eq!(t(Rat).meet(t(Float)), t(Rat));
    assert_eq!(t(Float).meet(t(Bool)), Union::NEVER);
    assert_eq!(t(Rat).join(t(Str)).meet(t(Float)), t(Rat));
    let mut masks = vec![Union::NEVER];
    for k in [Int, Bool, Str, Rat, Float] {
        masks.extend(masks.clone().into_iter().map(|m| m.join(t(k))));
        for x in [Int, Bool, Str, Rat, Float] {
            assert_eq!(t(k).is_subtype_of(t(x)), k.below(x));
        }
    }
    for &p in &masks {
        assert_eq!(p.canonical().downward(), p.downward());
        for &q in &masks {
            for &r in &masks {
                assert_eq!(
                    p.lub(q).is_subtype_of(r),
                    p.is_subtype_of(r) && q.is_subtype_of(r)
                );
                assert_eq!(
                    r.is_subtype_of(p.meet(q)),
                    r.is_subtype_of(p) && r.is_subtype_of(q)
                );
            }
        }
    }
}

#[test]
fn saved_values_use_normalized_rationals_and_binary64_words() {
    for invalid in [
        r#"["1","0"]"#,
        r#"["1","-1"]"#,
        r#"["2","4"]"#,
        r#"["01","3"]"#,
    ] {
        assert!(serde_json::from_str::<Rational>(invalid).is_err());
    }
    for v in [
        Value::Rat(Rational::new((-2).into(), (-4).into()).unwrap()),
        Value::float(-0.0),
        Value::float(f64::INFINITY),
        Value::Float(0x7ff8_0000_0000_0021),
    ] {
        assert_eq!(
            serde_json::from_slice::<Value>(&serde_json::to_vec(&v).unwrap()).unwrap(),
            v
        );
    }
}

#[cfg(feature = "syntax")]
mod source {
    use super::*;
    use yu_core::{
        effect::nominal::syntax::{Cause, Prelude},
        fatal::Exit,
        interval::list::program::{Atom, Library},
        recursive::branch::{Image, Outcome},
    };

    fn run(s: &str, ty: &str, want: Exit<Outcome>) {
        let p = Prelude::standard()
            .unwrap()
            .compile_program(s.into())
            .unwrap_or_else(|e| panic!("{s}: {e:?}"));
        assert_eq!(
            p.image().result_type(0, Base::Bool).as_deref(),
            Some(ty),
            "{s}"
        );
        let loaded = serde_json::from_slice::<Image>(&serde_json::to_vec(p.image()).unwrap())
            .unwrap()
            .link()
            .unwrap();
        let arg = Value::Bit(false);
        assert_eq!(p.run(0, arg.clone(), 32).as_ref(), Some(&want), "{s}");
        assert_eq!(loaded.run(0, arg, 32), Some(want), "{s}");
    }

    fn check(s: &str, ty: &str, v: Value) {
        run(s, ty, Exit::Return(Outcome::Value(v)));
    }

    fn ratio(n: i32, d: i32) -> Value {
        Value::Rat(Rational::new(n.into(), d.into()).unwrap())
    }

    #[test]
    fn division_and_widening_through_calls_captures_and_recursive_results() {
        check("my id x = x\nid (1 / 2) + 1", "rat", ratio(3, 2));
        check("my x: frac = 4\nx / 6", "rat", ratio(2, 3));
        check("my q = 1 / 3\nmy f x = q + x\nf 1", "rat", ratio(4, 3));
        check("my f x = x + 0.25\nf (1 / 2)", "float", Value::float(0.75));
        check(
            "my f n = if n == 0: 0.5 else: (f (n - 1)) + 1\nf 2",
            "float",
            Value::float(2.5),
        );
        check(
            "my xs: list float = [1, 1 / 2]\nxs[1]",
            "float",
            Value::float(0.5),
        );
        check("my xs: list rat = [2, 3]\nxs[0]", "rat", ratio(2, 1));
        check("my r: rat = 5\nr", "rat", ratio(5, 1));
        check("my x: float = 1 / 3\nx", "float", Value::float(1.0 / 3.0));
        check("if true: 1 else: 2.5", "float", Value::Num(1.into()));
        check(
            "my x: float = if true: 1 else: 2.5\nx",
            "float",
            Value::float(1.0),
        );
        check("1 + 2 * 3", "int", Value::Num(7.into()));
        check("(7 / 4) - (1 / 2) * 3", "rat", ratio(1, 4));
        check("(1 / 2) == 0.5", "bool", Value::Bit(true));
        check("(1 / 3) == (2 / 6)", "bool", Value::Bit(true));
    }

    #[test]
    fn literal_overflow_fatal_division_and_ieee_arithmetic_are_distinct() {
        let lib = Prelude::standard().unwrap();
        assert!(matches!(
            lib.compile_program("1.0e309".into()).unwrap_err().cause,
            Cause::FloatRange
        ));
        for bad in [
            "my q: rat = 1.0\nq",
            "my n: int = 2 / 1\nn",
            "1.5 + true",
            "1 / \"s\"",
        ] {
            assert!(lib.compile_program(bad.into()).is_err(), "{bad}");
        }
        for s in ["1 / 0", "(1 / 2) / 0", "1 / ((1 / 2) - (2 / 4))"] {
            run(s, "rat", Exit::Abort("division by zero".into()));
        }
        check("1.0 / (-0.0)", "float", Value::float(f64::NEG_INFINITY));
        check("1.0e308 * 10", "float", Value::float(f64::INFINITY));
        check("(0.0 / 0) == (0.0 / 0)", "bool", Value::Bit(false));
        check("0.0 == (-0.0)", "bool", Value::Bit(true));
        check(
            "9007199254740993 as float",
            "float",
            Value::float(9007199254740992.0),
        );
        check(
            "9007199254740995 as float",
            "float",
            Value::float(9007199254740996.0),
        );
        let huge = format!("1{}", "0".repeat(340));
        check(
            &format!("{huge} as float"),
            "float",
            Value::float(f64::INFINITY),
        );
        check(
            &format!("({huge} / {huge}1) as float"),
            "float",
            Value::float(0.1),
        );
    }

    #[test]
    fn standalone_list_conversion_uses_the_same_alias_and_lattice() {
        let lib = Prelude::standard().unwrap();
        for ty in ["rat", "frac", "float"] {
            let img = lib
                .compile_lists(
                    format!("my a: list {ty} = [1]\na").into(),
                    &Library::default(),
                )
                .unwrap();
            let v = if ty == "float" {
                Atom::Float(1.0)
            } else {
                Atom::Rat(Rational::from_integer(1.into()))
            };
            assert_eq!(img.run(), Exit::Return(vec![v]));
        }
    }
}
