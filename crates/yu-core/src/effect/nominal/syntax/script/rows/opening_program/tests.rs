use super::*;
use std::cell::Cell;

#[derive(Clone, Copy)]
pub(super) enum Mode {
    Normal,
    Compile,
    Recursive,
}

thread_local! {
    pub(super) static MODE: Cell<Mode> = const { Cell::new(Mode::Normal) };
    pub(super) static RUNS: Cell<usize> = const { Cell::new(0) };
}

fn arrow(dom: Ty, cod: Ty) -> Ty {
    Ty::Arrow(
        Arc::new(dom),
        Arc::new(ArrowRows::pure_application()),
        Arc::new(cod),
    )
}

#[test]
fn one_plan_is_shared_but_ports_and_effect_rows_are_fresh() {
    let key = usize::MAX - 90;
    let s = Scheme::scalar_function(
        arrow(Ty::Input(key, None), Ty::Output(vec![key], Bound::NEVER)),
        None,
        Box::default(),
    );
    let before = format!("{s:?}");
    let mut g = Graph::default();
    for i in 0..8 {
        let direct = i % 2 == 0;
        let base = g.port() + 1;
        let row = g.row() + 1;
        let result = s.open_target(&mut g, false, None, direct);
        assert_eq!(result.value(), (!direct).then_some(base + 2));
        let a = result.arrow(&g).unwrap();
        assert_eq!((a.input, a.output, a.latent), (base, base + 1, row));
        assert_eq!(s.program.ready.get().is_some(), i != 0);
    }
    assert_eq!(before, format!("{s:?}"));
    assert!(matches!(
        s.program.ready.get().unwrap().sources.as_slice(),
        [Read::Use(0)]
    ));
}

#[test]
fn same_actual_and_hole_bindings_do_not_reorder_new_names() {
    let row = ArrowRows::pure_application();
    let a = Arc::new(Ty::Input(91, None));
    let b = Arc::new(arrow(
        Ty::Union(vec![Ty::Output(vec![3], Bound::NEVER)]),
        Ty::Output(vec![91, 3, 10, 3, 10], Bound::NEVER),
    ));
    let mut plan = Builder::default();
    plan.stage(&a, &row, &b, true);
    let run = |compiled| {
        let mut g = Graph::default();
        let mut instance = Instance::default();
        let actual = g.port();
        instance.values.insert(10, actual);
        instance.values.insert(91, actual);
        let result = if compiled {
            plan.program.execute(&mut g, &mut instance, &row, true)
        } else {
            let stage = instance.open_stage(&mut g, &a, &row, &b, true);
            g.direct_stage(stage)
        };
        let outer = result.arrow(&g).unwrap();
        let inner = g.callable(outer.output);
        let mut variables = instance
            .values
            .iter()
            .map(|(&k, &v)| (k, v))
            .collect::<Vec<_>>();
        variables.sort_unstable();
        (
            outer.input,
            outer.output,
            outer.latent,
            inner.input,
            inner.output,
            inner.latent,
            variables,
            g.opening_trace(),
            g.port(),
            g.row(),
        )
    };
    assert_eq!(run(false), run(true));
}

#[test]
fn retained_sequence_preserves_original_arity_for_every_result() {
    let requests = [Requirement {
        carrier: 501,
        inputs: vec![3, 42],
        operands: None,
        sites: Vec::new(),
        op: Arithmetic::Add,
        lower: Bound::NEVER,
        structures: Vec::new(),
        output: None,
    }];
    let mut builder = Builder::default();
    builder.filter.arithmetic = &requests;
    let ty = Ty::Output(vec![3, 42, 501], Bound::NEVER);
    const WIDTH: usize = 512;
    for _ in 0..WIDTH {
        builder.scalar(&ty);
    }
    assert!(
        builder
            .program
            .code
            .iter()
            .all(|op| matches!(op, Step::Output {arity: 3, range, ..} if range.len() == 1))
    );
    assert!(matches!(builder.program.sources[0], Read::Bind(501)));
    assert!(
        builder.program.sources[1..]
            .iter()
            .all(|r| matches!(r, Read::Use(0)))
    );
}

#[test]
fn compiled_and_recursive_signatures_preserve_reports() {
    let lib = Prelude::standard().unwrap();
    let cases = [
        ("our f x = (x,x+1,x+2)\nour h y = f (y+1)\nsay (h 2)", true),
        ("our f g x = g (g x)\nour h x = x+1\nsay (f h 2)", true),
        ("our id x = x\nour f x = (id x,id 3)\nsay (f true)", true),
        ("our f x = [x,x]\nour h x = (f x,f 3)\nsay (h 2)", true),
        ("our f x = {say x; x}\nour h y = f y\nsay (h 1)", true),
        ("our f x = x+1\nour g x = f (f x)\nsay (g \"bad\")", false),
        ("our f x = x+1\nour g x = f x\nsay (g true)", false),
    ];
    for (src, ok) in cases {
        let check = |mode| {
            MODE.set(mode);
            RUNS.take();
            let r = lib.check_at(src.into(), None, true);
            MODE.set(Mode::Normal);
            (r.is_ok(), format!("{r:?}"), RUNS.take())
        };
        let (old, report, cold) = check(Mode::Recursive);
        let (new, replay, hot) = check(Mode::Compile);
        assert_eq!(cold, 0);
        assert!(hot > 0, "{src} {replay}");
        assert_eq!(old, ok, "{src} {report}");
        assert_eq!(new, old);
        assert_eq!(report, replay, "{src}");
    }
}

#[test]
fn repeated_list_centers_and_product_fields_keep_their_allocation_order() {
    let b = Bound::scalar(Base::Int);
    let list = || {
        Ty::List(
            57,
            Box::new(Ty::Output(vec![], b)),
            Some(b),
            ListHead::Known(Container::List, ItemOrigin::Construction),
        )
    };
    let pair = Ty::Product(
        [
            (Field::Index(0), Ty::Input(57, None)),
            (Field::Index(1), Ty::Output(vec![57], Bound::NEVER)),
            (Field::Index(2), Ty::Top),
        ]
        .into(),
        Box::new(Layout {
            reads: None,
            id: 0,
            enum_parameters: None,
            optional: Default::default(),
            auto: false,
            sources: Vec::new(),
            retain_field_view: false,
            input: false,
            declaration: None,
            spread: None,
            open: false,
        }),
    );
    let mut row = ArrowRows::pure_application();
    row.named_input = true;
    let dom = Arc::new(arrow(list(), list()));
    let cod = Arc::new(pair);
    let mut builder = Builder::default();
    builder.stage(&dom, &row, &cod, true);
    assert!(
        !builder
            .program
            .code
            .iter()
            .any(|x| matches!(x, Step::Hole(..)))
    );
    for prebound in [false, true] {
        let run = |compiled| {
            let mut instance = Instance::default();
            let mut g = Graph::default();
            if prebound {
                instance.lists.insert(57, g.port());
            }
            let outer = if compiled {
                builder
                    .program
                    .execute(&mut g, &mut instance, &row, true)
                    .arrow(&g)
                    .unwrap()
            } else {
                instance.open_stage(&mut g, &dom, &row, &cod, true)
            };
            let center = *instance.lists.get(&57).unwrap();
            let scalar = *instance.values.get(&57).unwrap();
            let fields = [0, 1, 2].map(|i| g.products[&outer.output][&Field::Index(i)]);
            assert_ne!(center, scalar);
            assert_eq!(fields[0], scalar);
            (
                outer.input,
                outer.output,
                outer.latent,
                center,
                fields,
                g.opening_trace(),
                g.port(),
                g.row(),
            )
        };
        assert_eq!(run(false), run(true));
    }
}
