use super::*;

#[test]
fn declarations_are_checked_without_an_invocation() {
    let lib = Prelude::standard().unwrap();
    check("our f x = {my bad y = 1 + true; x}", &[("f", "'a -> 'a")]);
    let err = lib
        .compile_script("our f x = {my bad (y:int):int = 1 + true; x}".into())
        .err()
        .unwrap();
    assert_eq!(err.cause, Cause::InconsistentTypes);
    check(
        "act ask:
    our get: () -> int
our f x = {my g y = ask::get(); x}
our h x = {my g y = ask::get(); g x}",
        &[("f", "'a -> 'a"), ("h", "any -> [ask] int")],
    );
}

#[test]
fn local_schemes_reconnect_captures_in_either_order() {
    for defs in [
        "my g y = (x,y); my t b = g b",
        "my t b = g b; my g y = (x,y)",
    ] {
        let source = format!("our f x = {{{defs}; (t true, t 1)}}\nf 9");
        check(&source, &[("f", "'a -> (('a, bool), ('a, int))")]);
        assert_eq!(
            compile(&source).run(&mut Vec::new(), 128).unwrap(),
            ["((9, true), (9, 1))"]
        );
    }
    check(
        "our f x = {my id x = x; (id x, id true)}",
        &[("f", "'a -> ('a, bool)")],
    );
}

#[test]
fn local_readers_keep_the_captured_sequence_and_share_its_element() {
    let source = r#"our both (xs:list 'a) = {my at i=xs[i]; (at 0,at 1)}
our reader (xs:array str) = {my at i=xs[i]; at}
our nested (xs:list (list _)) = {my at i j=xs[i][j]; at 0 1}
our local x = {my xs=[x]; my at i=xs[i]; at 0}
(both [1,2], both [true,false], reader ["a","b"] 1)
(nested [[1,2],[3,4]], local true)"#;
    check(
        source,
        &[
            ("both", "list 'a -> ('a, 'a)"),
            ("reader", "array str -> int -> str"),
            ("nested", "list (list 'a) -> 'a"),
            ("local", "'a -> 'a"),
        ],
    );
    assert_eq!(
        compile(source).run(&mut Vec::new(), 128).unwrap(),
        [r#"((1, 2), (true, false), "b")"#, "(2, true)"]
    );
}

#[test]
fn capturing_a_projected_structure_keeps_its_owner_before_indexing() {
    let src = "struct H {n:list int}
struct M {h:H}
our f (m:M) =
    my h=m.h
    my g()=h.n[0]
    g()
f (M {h:H {n:[7]}})";
    check(src, &[("f", "M -> int")]);
    assert_eq!(compile(src).run(&mut Vec::new(), 64).unwrap(), ["7"]);
    let unused = src.replace("g()\nf ", "7\nf ").replace("n[0]", "n[false]");
    let error = Prelude::standard()
        .unwrap()
        .compile_script(unused.into())
        .err()
        .unwrap();
    assert_eq!(error.cause, Cause::InconsistentTypes);
}

#[test]
fn a_checked_result_keeps_its_nominal_head_while_the_method_receiver_is_open() {
    let src = r#"struct Matrix {rows:int} with:
    our m.view = m
my check(m:Matrix) =
    if m.rows < 1: builtin::abort "empty"
    m
our count data =
    my m = check data.view
    my pick () = m.rows
    pick()
count (Matrix {rows:7})"#;
    assert_eq!(compile(src).run(&mut Vec::new(), 64).unwrap(), ["7"]);
    let nested = src.replace(
        "my pick () = m.rows",
        "my pick () = {my read () = m.rows; read()}",
    );
    assert_eq!(compile(&nested).run(&mut Vec::new(), 64).unwrap(), ["7"]);
    let invalid = src.replace("pick () = m.rows", "pick () = if m.rows: 1 else: 0");
    let err = Prelude::standard()
        .unwrap()
        .compile_script(invalid.into())
        .err()
        .unwrap();
    assert_eq!(err.cause, Cause::InconsistentTypes);
}

#[test]
fn lifted_paths_to_declared_structures_keep_their_container_and_tuple_width() {
    let lib = Prelude::standard().unwrap();
    for (annotation, value, path, rendered) in [
        ("list H", "[v]", "[0]", "list (H)"),
        ("(H,int)", "(v,2)", ".0", "(H, int)"),
        (
            "list {x:H,y:int}",
            "[{x:v,y:2}]",
            "[0].x",
            "list {x: H, y: int}",
        ),
        (
            "array {x:list (int,H)}",
            "[{x:[(2,v)],}]",
            "[0].x[0].1",
            "array {x: list (int, H)}",
        ),
        (
            "{slot:H,extra?:int}",
            "{slot:v,}",
            ".slot",
            "{extra?: int, slot: H}",
        ),
    ] {
        let src = format!(
            "struct H {{n:list int}}
struct Other {{n:list int}}
type outer={{h:{annotation}}}
pub f(m:outer)=
    my h=m.h
    my g()=h{path}.n[0]
    my k()=g()
    k()
my v=H {{n:[7],}}
f {{h:{value},}}"
        );
        let expected = format!("{{h: {rendered}}} -> int");
        check(&src, &[("f", &expected)]);
        assert_eq!(compile(&src).run(&mut Vec::new(), 128).unwrap(), ["7"]);
        let wrong = src.replace("v=H ", "v=Other ");
        assert!(lib.compile_script(wrong.into()).is_err(), "{src}");
        let unused = src
            .replace(".n[0]", ".n[false]")
            .replace("    k()\n", "    7\n");
        let issue = lib.compile_script(unused.into()).err().expect(&src);
        assert_eq!(issue.cause, Cause::InconsistentTypes, "{src}");
    }
}

#[test]
fn lifted_nominal_paths_leave_sibling_fields_available() {
    let src = r#"struct G {v:int}
my measure(g:G,d:array float)={graph:g,degree:d,mass:1.0}
pub best(r:float,g:G)=
    my a=measure g [1.0,2.0]
    my gain i j w=w/a.mass-r*(a.degree[i]/a.mass)*(a.degree[j]/a.mass)
    gain 0 1 7.0
best 2.0 (G {v:8})"#;
    check(src, &[("best", "float -> G -> float")]);
    assert_eq!(compile(src).run(&mut Vec::new(), 128).unwrap(), ["3.0"]);
}

#[test]
fn lifted_sibling_fields_keep_their_presence_and_element_constraints() {
    let src = r#"struct G {v:int}
type container={inner:{g:G,mass:int,deg:list int,opt?:int}}
pub f(s:container)=
    my a=s.inner
    my get()=case a: {opt:x} -> x, _ -> a.mass
    my g()=(a.g.v,get(),a.deg[0])
    g()
my v=G {v:7,}
f {inner:{g:v,mass:9,deg:[4]},}
f {inner:{g:v,mass:19,deg:[14],opt:5},}"#;
    check(
        src,
        &[(
            "f",
            "{inner: {deg: list int, g: G, mass: int, opt?: int}} -> (int, int, int)",
        )],
    );
    assert_eq!(
        compile(src).run(&mut Vec::new(), 128).unwrap(),
        ["(7, 9, 4)", "(7, 5, 14)"]
    );
    let lib = Prelude::standard().unwrap();
    for invalid in ["a.opt", "a.absent", "a.deg[false]"] {
        let wrong = src.replace("a.deg[0]", invalid);
        let issue = lib.compile_script(wrong.into()).err().expect(invalid);
        assert_eq!(issue.cause, Cause::InconsistentTypes);
    }
}

#[test]
fn lifted_field_slots_reconnect_to_each_enclosing_instantiation() {
    let src = r#"struct H 'a {n:list 'a}
struct M 'a {h:H 'a}
my id x=x
our read (m:M 'a) =
    my h=id m.h
    my g i=h.n[i]
    g
(read (M {h:H {n:[7]}}) 0, read (M {h:H {n:[true]}}) 0)"#;
    for source in [src.to_owned(), src.replace("g i=", r"g=\i -> ")] {
        check(&source, &[("read", "M 'a -> int -> 'a")]);
        assert_eq!(
            compile(&source).run(&mut Vec::new(), 64).unwrap(),
            ["(7, true)"]
        );
    }
}

#[test]
fn a_local_fold_step_can_index_its_captured_lists_before_any_call() {
    check(
        "pub shifted (x:list float) (v:list float) (step:float) =
    my plus acc i = acc + [x[i]+step*v[i]]
    (0..<builtin::length x).fold [] plus",
        &[("shifted", "list float -> list float -> float -> list float")],
    );
}

#[test]
fn a_comparison_in_a_local_function_sees_the_captured_domain() {
    check(
        r#"our limit (x:str) = {my above y = x < y; above}
our under (xs:list float) = {my below n = n < xs[0]; below}
our from_value () = {my x=1; my above y = x < y; above}"#,
        &[
            ("limit", "str -> str -> bool"),
            ("under", "list float -> float -> bool"),
            ("from_value", "() -> float -> bool"),
        ],
    );
}

#[test]
fn captured_inputs_still_check_indices_elements_and_comparison_operands() {
    let prelude = Prelude::standard().unwrap();
    for source in [
        "our bad (xs:list int) = {my at i=xs[i]; at false}",
        "our bad (xs:list int) = {my at i=xs[i]; if at 0: 2 else: 3}",
        "our bad (s:str) = {my less x = s < x; less 42}",
    ] {
        let err = prelude.compile_script(source.into()).err().unwrap();
        assert_eq!(err.cause, Cause::InconsistentTypes, "{source}");
    }
}

#[test]
fn mutual_recursion_and_escaping_functions_retain_their_environment() {
    let source = "our f x = {my g n = if n == 0: x else: h (n-1); my h n = if n == 0: x else: g (n-1); h 1000}
f 8";
    check(source, &[("f", "'a -> 'a")]);
    let image = compile(source);
    assert_eq!(
        image.control_words(),
        compile(&source.replace("1000", "2")).control_words()
    );
    assert_eq!(image.run(&mut Vec::new(), 2048).unwrap(), ["8"]);
    let escape = "our f x = {my loop n = if n == 0: x else: loop (n - 1); loop}
my k = f 5
k 42";
    assert_eq!(compile(escape).run(&mut Vec::new(), 128).unwrap(), ["5"]);
}

#[test]
fn a_captured_callback_keeps_its_row_and_a_weak_alias_stays_shared() {
    check(
        "our outer f = {my k b = if b: f 1 else: f 3; k true}",
        &[("outer", "(int -> ['e] 'a) -> ['e] 'a")],
    );
    let weak =
        "our f x = {my id x = x; my p = id id; my dup y = p y; if dup true: dup 4 + 1 else: 0}";
    assert_eq!(
        Prelude::standard()
            .unwrap()
            .compile_script(weak.into())
            .err()
            .unwrap()
            .cause,
        Cause::InconsistentTypes
    );
}

#[test]
fn a_nested_shallow_handler_projects_its_residual_row() {
    check(
        "act amount:
    our coin: () -> int
our total_amount(action: [amount] _) =
    my loop(n, action: [amount] _) = catch action:
        amount::coin(), k -> loop(n, k n)
        v -> v
    [loop(1, action), loop(2, action)]",
        &[("total_amount", "'a [amount, 'r] -> ['r] array 'a")],
    );
}

const ASK: &str = "act ask:
    our get: () -> int
";

#[test]
fn a_captured_computation_stays_deferred_and_retains_its_grant() {
    let ignored = format!("{ASK}our f (x:[ask] _) = {{my g y = x; 0}}\nf (ask::get())");
    check(&ignored, &[("f", "any ['r[ask]] -> int")]);
    assert_eq!(compile(&ignored).run(&mut Vec::new(), 32).unwrap(), ["0"]);
    for body in ["my g y = x; my h y = g y; h ()", r"my g = \y -> x; g ()"] {
        let source = format!("{ASK}our f (x:[ask] _) = {{{body}}}");
        check(&source, &[("f", "'a ['r[ask]] -> ['r] 'a")]);
    }
    let caught = format!(
        "{ASK}our f (x:[ask] _) =
    my g y = catch x: ask::get(), k -> 10
    g ()
f (ask::get())"
    );
    check(&caught, &[("f", "'a [ask, 'r] -> ['r] ('a | int)")]);
    assert_eq!(compile(&caught).run(&mut Vec::new(), 32).unwrap(), ["10"]);
    let escaped = format!(
        "{ASK}our f (x:[ask] _) = {{my g y = x; g}}
my k = f (ask::get())
catch k (): ask::get(), j -> j 7"
    );
    check(&escaped, &[("f", "'a ['r[ask]] -> any -> ['r] 'a")]);
    assert_eq!(compile(&escaped).run(&mut Vec::new(), 32).unwrap(), ["7"]);
}

#[test]
fn local_handler_arms_use_lexical_values_across_reinstallation() {
    let source = format!(
        "{ASK}our f x =
    my get y = x
    my h (a:[ask] _) = catch a: ask::get(), k -> h (k (get ()))
    h (ask::get() + ask::get())
f 10"
    );
    check(&source, &[("f", "int -> int")]);
    assert_eq!(compile(&source).run(&mut Vec::new(), 32).unwrap(), ["20"]);
}

#[test]
fn a_recursive_edge_can_pass_through_a_lexical_definition() {
    let source = "our f (n:int) = {my g (x:int) = if x == 0: 1 else: f (x-1); g n}\nf 5";
    check(source, &[("f", "int -> int")]);
    assert_eq!(compile(source).run(&mut Vec::new(), 128).unwrap(), ["1"]);
    let invalid = source.replace("g n}", "g true}");
    assert!(
        Prelude::standard()
            .unwrap()
            .compile_script(invalid.into())
            .is_err()
    );
}

#[test]
fn a_captured_callback_keeps_its_latent_grant() {
    use yu_core::effect::infer::Row;
    for binding in ["my g x = ", r"my g = \x -> "] {
        let source = format!(
            "{ASK}our get () = ask::get()
our exposed (f: _ -> [ask] _) =
    {binding}catch f x: ask::get(), k -> 10
    g ()
our hidden f =
    {binding}catch f x: ask::get(), k -> 10
    g ()"
        );
        let image = compile(&source);
        let schemes = image.schemes();
        let mut both = schemes[0]
            .1
            .activate(&[], &[Row::new()])
            .unwrap()
            .steps
            .remove(0);
        let mut protected = both.iter().next().unwrap().clone();
        protected.weight = vec![1, -1];
        both.insert(protected.clone());
        let residual = |i: usize| {
            schemes[i]
                .1
                .activate(std::slice::from_ref(&both), &[Row::new()])
                .unwrap()
                .steps
        };
        assert_eq!(residual(1), [Row::from([protected])]);
        assert_eq!(residual(2), [both]);
    }
}
