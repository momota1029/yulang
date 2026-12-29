use super::*;

const SOURCE: &str = r#"my cut(n: int, xs: list int, out: list int): (list int, list int) =
    if n == 0: (out,xs)
    else: case xs:
        [] -> (out,[])
        [x, ..rest] -> cut(n-1,rest,out+[x])
my walk(a: list int, b: list int, out: list int): list int = case (a,b):
    ([], _) -> out+b
    (_, []) -> out+a
    ([x, ..xs], [y, ..ys]) ->
        if y < x: walk(a,ys,out+[y])
        else: walk(xs,b,out+[x])
my divide(n: int, xs: list int): list int =
    if n < 2: xs
    else:
        my m = std::int::div n 2
        my (a,b) = cut(m,xs,[])
        walk(divide(m,a),divide(n-m,b),[])
say: divide(17,[18,6,-1,2,3,0,2,1,7,6,3,1,4,10,9,6,-5])"#;

fn inspect(src: &str, check: impl FnOnce(&Program, u32)) {
    let program = Prelude::standard()
        .unwrap()
        .compile_cps_program_at(src.into(), None)
        .unwrap();
    let p = &program.0;
    let id = p
        .functions
        .iter()
        .position(|f| f.charged && f.arity == 2)
        .unwrap() as u32;
    check(p, id);
}

#[test]
fn guard_rejects_wrong_lengths_repeated_children_and_unchecked_emissions() {
    for src in [
        SOURCE.replace("divide(n-m,b)", "divide(m,b)"),
        SOURCE.replace("divide(n-m,b)", "divide(m,a)"),
        SOURCE.replace("divide(m,a)", "divide(m,b)"),
        SOURCE.replace("walk(xs,b,out+[x])", "walk(xs,b,out+[x+1])"),
        SOURCE.replace("cut(m,xs,[])", "cut(m,xs,[1])"),
        SOURCE.replace("div n 2", "div n 3"),
        SOURCE.replace("div n 2", "div n 1"),
        SOURCE.replace("n < 2: xs", "n < 2: []"),
    ] {
        inspect(&src, |p, id| {
            assert!(lower_tree::read(p, id, true).is_none(), "{src}")
        });
    }
}

#[test]
fn the_list_traversal_keeps_call_depth_order_and_the_original_input() {
    for src in [
        SOURCE.to_owned(),
        SOURCE
            .replace("n < 2", "n < 4")
            .replace("div n 2", "div n 3"),
        SOURCE.replace("y < x", "y > x"),
        SOURCE.replace(
            "walk(divide(m,a),divide(n-m,b)",
            "walk(divide(n-m,b),divide(m,a)",
        ),
        SOURCE.replace("walk(xs,b,out+[x])", "walk(xs,b,out)"),
    ] {
        let program = Prelude::standard()
            .unwrap()
            .compile_cps_program_at(src.clone().into(), None)
            .unwrap();
        let mut report = Report::default();
        let bytes = execute::<false>(&program.0, 64, &mut report, None).unwrap();
        assert_eq!(report.reduced, 1, "{src}");
        assert_eq!(program.observe(64).unwrap().0, bytes);
        for depth in 1..=8 {
            let fast = program.run(depth);
            let standard = program.observe(depth).map(|x| x.0);
            assert_eq!(
                format!("{fast:?}"),
                format!("{standard:?}"),
                "depth={depth}"
            );
        }
    }
}

#[test]
fn split_lengths_and_unfinished_buffers_are_not_exposed() {
    inspect(SOURCE, |p, id| {
        let mut cache = Cache::default();
        let values = (0..17).rev().collect::<Vec<i64>>();
        let xs = V::packed(Base::Int, values.clone(), None);
        for n in [16, 18] {
            assert!(cache.divide(p, id, true, &xs, n, 64).is_none());
        }
        assert!(cache.divide(p, id, true, &xs, 17, 4).is_none());
        let result = cache.divide(p, id, true, &xs, 17, 5).unwrap();
        let Some((Source::Words(actual), 17)) = Source::from(&result) else {
            panic!()
        };
        assert!(actual.iter().copied().eq(0..17));
        let Some((Source::Words(input), 17)) = Source::from(&xs) else {
            panic!()
        };
        assert_eq!(input, values);
    });
}
