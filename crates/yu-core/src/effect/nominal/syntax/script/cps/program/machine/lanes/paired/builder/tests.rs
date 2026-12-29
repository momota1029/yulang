use super::*;

const TEXT: &str = r#"my fill(n: int, s0: int, xs: list int): list int =
    if n == 0: xs
    else:
        my s = std::int::mod (s0*7+1) 2147483648
        fill(n-1,s,xs+[s])
say: fill(37,-5,[])"#;

#[test]
fn append_either_the_input_or_the_output_of_the_exact_update() {
    for src in [
        TEXT.to_owned(),
        TEXT.replace("xs+[s]", "xs+[s0]"),
        TEXT.replace("n == 0", "n < 1").replace("2147483648", "127"),
        TEXT.replace("n: int, s0: int", "s0: int, n: int")
            .replace("n-1,s,", "s,n-1,")
            .replace("37,-5,", "-5,37,"),
        TEXT.replace("mod", "div"),
    ] {
        let program = Prelude::standard()
            .unwrap()
            .compile_cps_program_at(src.clone().into(), None)
            .unwrap();
        let mut report = Report::default();
        let got = execute::<false>(&program.0, 16, &mut report, None).unwrap();
        assert_eq!(got, program.observe(16).unwrap().0);
        assert_eq!(report.reduced, 1, "{src}");
        for depth in 0..=3 {
            let standard = program.observe(depth).map(|v| v.0);
            assert_eq!(
                format!("{:?}", program.run(depth)),
                format!("{standard:?}"),
                "{src}"
            );
        }
    }
}

#[test]
fn a_prefix_is_never_committed_before_the_last_checked_operation() {
    for src in [
        TEXT.replace("2147483648", "0"),
        TEXT.replace("std::int::mod (s0*7+1) 2147483648", "s0*7+1"),
        TEXT.replace("xs+[s]", "xs+[s0]").replace("2147483648", "0"),
        TEXT.replace("37,-5,[]", "37,-5,[3]"),
        TEXT.replace("37,-5,[]", "0,-5,[]"),
        TEXT.replace("37,-5,[]", "15,-5,[]"),
        TEXT.replace("n-1,s,", "n-1,s0,"),
        TEXT.replace("xs+[s]", "xs+[s,s]"),
        TEXT.replace("xs+[s]", "[s]+xs"),
    ] {
        let program = Prelude::standard()
            .unwrap()
            .compile_cps_program_at(src.clone().into(), None)
            .unwrap();
        let mut report = Report::default();
        let got = execute::<false>(&program.0, 16, &mut report, None);
        let standard = program.observe(16).map(|v| v.0);
        assert_eq!(format!("{got:?}"), format!("{standard:?}"), "{src}");
        assert_eq!(report.reduced, 0, "{src}");
    }
}

#[test]
fn an_unread_last_state_is_still_evaluated() {
    let plan = Generate {
        count: 0,
        state: 1,
        ops: SmallVec::from_slice(&[Update::Add(1)]),
        before: true,
    };
    let mut private = vec![];
    assert_eq!(plan.write(i64::MAX - 15, 16, &mut private), None);
    assert_eq!(private.len(), 15);
    for y in [-19, -1, 0, 1, 11] {
        for x in [i64::MIN, -23, 0, 23, i64::MAX] {
            assert_eq!(
                Update::Divide(real::IntegerDivision::Remainder, y).apply(x),
                x.checked_rem(y)
            );
            assert_eq!(
                Update::Divide(real::IntegerDivision::Quotient, y).apply(x),
                x.checked_div(y)
            );
        }
    }
}
