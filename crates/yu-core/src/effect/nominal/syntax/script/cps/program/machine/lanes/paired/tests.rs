use super::*;

const WALK: &str = r#"my combine(out, a, b) = case (a, b):
    ([], _) -> out + b
    (_, []) -> out + a
    ([x, ..xs], [y, ..ys]) ->
        if x < y: combine(out + [x],xs,b)
        else: combine(out + [y],a,ys)
say: combine([], [9,-4,2], [1,1,6])"#;

fn compile(src: &str) -> Option<Plan> {
    let program = Prelude::standard()
        .unwrap()
        .compile_cps_program_at(src.into(), None)
        .unwrap();
    let p = &program.0;
    let id = p
        .functions
        .iter()
        .position(|f| f.charged && f.arity == 3)
        .unwrap() as u32;
    lower::plan(p, id, 0)
}

fn apply(plan: &Plan, a: &V, b: &V) -> Option<Vec<i64>> {
    let values = plan.run([Cursor::new(a)?, Cursor::new(b)?])?;
    let (src, n) = Source::from(&values)?;
    (0..n)
        .map(|i| match src.word(i)? {
            Word::Int(n) => Some(n),
            _ => None,
        })
        .collect()
}

#[test]
fn empty_cases_and_the_original_comparison_choose_each_successor() {
    let plan = compile(WALK).unwrap();
    let reversed = compile(&WALK.replace("x < y", "x > y")).unwrap();
    let a = V::packed(Base::Int, vec![9, -4, 2], None);
    let b = V::packed(Base::Int, vec![1, 1, 6], None);
    assert_eq!(apply(&plan, &a, &b).unwrap(), [1, 1, 6, 9, -4, 2]);
    assert_eq!(apply(&reversed, &a, &b).unwrap(), [9, 1, 1, 6, -4, 2]);
    assert_eq!(apply(&plan, &V::Empty, &b).unwrap(), [1, 1, 6]);
    assert_eq!(apply(&plan, &a, &V::Empty).unwrap(), [9, -4, 2]);
    assert!(apply(&plan, &V::Empty, &V::Empty).unwrap().is_empty());
    assert!(matches!(
        plan.pair[1],
        Action::Step {
            emit: Some(1),
            advance: [false, true]
        }
    ));
    let opposite = compile(&WALK.replace("x < y", "not (y < x)")).unwrap();
    assert!(matches!(
        opposite.pair[1],
        Action::Step {
            emit: Some(0),
            advance: [true, false]
        }
    ));
}

#[test]
fn both_heads_can_advance_and_either_side_can_be_skipped() {
    let src = r#"my common(out, a, b) = case (a, b):
    ([], _) -> out
    (_, []) -> out
    ([x, ..xs], [y, ..ys]) ->
        if x == y: common(out+[x],xs,ys)
        else if x < y: common(out,xs,b)
        else: common(out,a,ys)
say: common([], [2,2,3,4,7], [1,2,2,4,6])"#;
    let plan = compile(src).unwrap();
    let a = V::packed(Base::Int, vec![i64::MIN, 2, 2, 3, 4, 7], None);
    let V::List(_, data) = &a else { unreachable!() };
    let b = V::list(
        [1, 2, 2, 4, 6].map(V::Small).into(),
        value::Elements::Numbers(Base::Int),
    );
    assert_eq!(
        apply(&plan, &V::List(1, data.clone()), &b).unwrap(),
        [2, 2, 4]
    );
    assert_eq!(apply(&plan, &a, &V::single(V::Small(2))).unwrap(), [2]);
    assert_eq!(apply(&plan, &a, &a).unwrap(), [i64::MIN, 2, 2, 3, 4, 7]);
    let p = Prelude::standard()
        .unwrap()
        .compile_cps_program_at(src.into(), None)
        .unwrap();
    assert_eq!(p.run(1).unwrap(), b"[2, 2, 4]\n");
    assert_eq!(p.observe(1).unwrap().0, p.run(1).unwrap());
}

#[test]
fn unsupported_paths_and_late_non_integer_values_do_not_commit() {
    let plan = compile(WALK).unwrap();
    let a = V::packed(Base::Int, vec![i64::MIN, i64::MAX], None);
    let b = V::list([V::Small(4), V::Float(0)].into(), value::Elements::Plain);
    assert!(apply(&plan, &a, &b).is_none());
    assert_eq!(
        apply(&plan, &a, &a).unwrap(),
        [i64::MIN, i64::MIN, i64::MAX, i64::MAX]
    );
    for src in [
        WALK.replace("if x < y:", "if x+1 < y:"),
        WALK.replace("-> out + a", "->\n        say a\n        out + a"),
        WALK.replace("[x],xs,b", "[x],a,b"),
        WALK.replace("[x],xs,b", "[x],b,xs"),
        WALK.replace("[x],xs,b", "[x+1],xs,b"),
    ] {
        assert!(compile(&src).is_none(), "{src}");
    }
}

#[test]
fn an_empty_literal_enters_the_two_cursor_path_from_source() {
    let program = Prelude::standard()
        .unwrap()
        .compile_cps_program_at(WALK.into(), None)
        .unwrap();
    let mut report = Report::default();
    let bytes = execute::<false>(&program.0, 64, &mut report, None).unwrap();
    assert_eq!(bytes, b"[1, 1, 6, 9, -4, 2]\n");
    assert_eq!(report.reduced, 1);
    assert_eq!(program.observe(64).unwrap().0, bytes);
}
