//! A case arm has one guard, even with alternatives and resumption.
use super::*;

#[test]
fn route_by_static_parser_patterns() {
    examples(&["playground/string-match"]);
}

#[test]
fn delimited_fields_keep_overlaps_and_the_first_complete_suffix() {
    check(
        r#"use std::text::parse::*
my pair s = case s:
    ~"{left = ..}|{right = ..}" -> (left, right)
    _ -> ("no", "match")
say (pair "東京|猫|次", pair "|末尾", pair "a|", pair "x")
say: case "baaa": rule { head = .. "aa" } -> head, _ -> "bad"
say: case "e\u{301}": rule { left = .. "\u{301}" } -> "bad", _ -> "cluster"
say: case "a\r\n": rule { left = .. "\n" } -> "bad", _ -> "crlf""#,
        "((東京, 猫|次), (, 末尾), (a, ), (no, match))\nba\ncluster\ncrlf\n",
    );
}

#[test]
fn a_closed_parser_returned_as_a_value_can_use_the_strict_call() {
    let report = check(
        r#"use std::text::parse::*
my parse s = case s: ~"GET :key" -> key, _ -> "?"
my pass f = f
my callback = pass parse
say: callback "GET 東京"
say: callback "POST items""#,
        "東京\n?\n",
    );
    assert!(report.strict_calls > 0);
}

#[test]
fn captured_text_crosses_the_inline_boundary_without_changing_value() {
    check(
        r#"use std::text::parse::*
my parse s = case s:
    ~":key={tail = ..}" if key == "東京" or key == "resource" or key == "resource2" ->
        (key, tail)
    _ -> ("?", "?")
my (short, empty) = parse "東京="
my (eight, number) = parse "resource=00000042"
my (long, large) = parse "resource2=123456789012345678901234567890"
say (short, empty == "", short + empty)
say (eight < long, long > eight, number.to_int == just 42)
say (large.to_int == just 123456789012345678901234567890)
say [parse "東京=日本", parse "東京=日本語"]
say: case "resource=é": ~":k={v = ..}" -> v, _ -> "bad""#,
        "(東京, true, 東京)\n(true, true, true)\ntrue\n[(東京, 日本), (東京, 日本語)]\né\n",
    );
}

#[test]
fn closed_negative_intervals_and_annotations() {
    check(
        r##"say: case -3: -8..-3 -> 1, _ -> 0
say: case 41: n: float -> n, _ -> 0.0
say: case 2: 1 | 2 as x -> x+40, _ -> 0"##,
        "1\n41.0\n42\n",
    );
}

#[test]
fn parallel_bindings_can_be_reversed() {
    check(
        r##"say: case ("cat", "dog", 2): (x, y, 1) | (y, x, 2) -> (x,y), _ -> ("","")
say: case (1, 2): (x, _) | (_, x) if {say x; x==2} -> x, _ -> 0"##,
        "(dog, cat)\n1\n0\n",
    );
}

#[test]
fn a_type_annotation_converts_just_one_binding() {
    check(
        r##"my ((x:float) as raw) = 3
say (x,raw)
our twice((n as saved):int) = n+saved
say: twice 21"##,
        "(3.0, 3)\n42\n",
    );
}

#[test]
fn a_forward_name_and_its_alias_share_a_value() {
    check(
        r##"my get() = alias
my early = get()
my value as alias = 7
say: (early, value, alias)"##,
        "(7, 7, 7)\n",
    );
}

#[test]
fn a_renamed_default_can_be_used_by_the_next_field() {
    check(
        r##"my {x:a=4, y=a+2} = {}
say (a,y)"##,
        "(4, 6)\n",
    );
}

#[test]
fn each_list_choice_has_the_same_fields() {
    check(
        r##"say: case [9]: [] -> 0, ([x] as full) | ([x,..] as full) -> x+full[0]"##,
        "18\n",
    );
}

#[test]
fn nested_list_rests_bound_reads_writes_and_folds_at_both_ends() {
    check(
        r#"my middle xs = case xs:
    [_, ..inside, _] -> inside
    _ -> []
my init xs = case xs:
    [..rest, _] -> rest
    [] -> []
my xs = [0,1,2,3,4,5,6]
my ys = init (middle (middle xs))
my $zs = ys
&zs[1] = 42
say: (xs, ys, $zs, ys + [7], [1] + ys)
say: (init [1], middle [1,2], middle [4])
my large = middle (init [..(0..1002)])
say: (builtin::length large, large[0], large[999], large.fold 0 (\a b -> a+b))
my packed = (0..1002).map (\i -> i * 2)
say: (middle (init packed)).fold 0 (\a b -> a+b)"#,
        "([0, 1, 2, 3, 4, 5, 6], [2, 3], [2, 42], [2, 3, 7], [1, 2, 3])\n([], [], [])\n(1000, 1, 1000, 500500)\n1001000\n",
    );
}

#[test]
fn a_discarded_recursive_element_does_not_hold_every_previous_rest() {
    // A view retaining the hidden array at each step would leave a
    // deep chain to destroy even though the result has just one item.
    let src = r#"enum tree = leaf int | branch (list tree)
my seed: list tree = [tree::leaf 1]
my step (acc: list tree) (i: int): list tree = case [tree::leaf i, tree::branch acc]:
    [..init, _] -> init
    [] -> acc
my xs = (0..<10000).fold seed step
say: builtin::length xs"#;
    let p = Prelude::standard()
        .unwrap()
        .compile_cps_program_at(src.into(), None)
        .unwrap();
    assert_eq!(p.run(64).unwrap(), b"1\n");
}

#[test]
fn a_hidden_last_element_is_out_of_bounds() {
    let src = "say: case [1,2,3,4]: [_,..xs,_] -> xs[2], _ -> 0";
    let p = Prelude::standard()
        .unwrap()
        .compile_cps_program_at(src.into(), None)
        .unwrap();
    assert_eq!(
        p.run(32),
        Err(RuntimeError::Abort(
            "index 2 out of bounds for length 2".into()
        ))
    );
}

#[test]
fn projected_constructor_payloads_and_list_tails_keep_their_comparisons() {
    check(
        r#"my xs = ["","1","2"].map: \s -> s.to_int
case xs:
    [nil,just n,..tail] -> say: (n == 1,tail.eq [just 2])
    _ -> say false
my inspect xs = case xs:
    [] -> 0
    [nil,..] -> 1
    [just [],..] -> 2
    [just [x,..rest],..] -> if rest == [2]: x else: -1
say: (inspect [],inspect [nil],inspect [just []],inspect [just [7,2]])
case [just true, nil]:
    [(just first) as original,..,nil] -> say: (first, original == just true)
    _ -> say 0"#,
        "(true, true)\n(0, 1, 2, 7)\n(true, true)\n",
    );
}

#[test]
fn a_committed_prefix_is_followed_by_one_whole_input_check() {
    check(
        r##"use std::text::parse::*
say: case "ab": rule {"a" | "ab"} -> 1, _ -> 0
my same s = case s:
    ~"GET :key" | ~"POST :key" as all -> (key,all)
    _ -> ("","")
say: same "POST color""##,
        "0\n(color, POST color)\n",
    );
}

#[test]
fn optional_record_columns_only_evaluate_the_selected_default() {
    check(
        r#"my xs:list {x?:int}=[{x:3,},{},{x:7,}]
my get i = case xs[i]: {x={say i;9}} -> x
say (get 0,get 1,get 2)
say: xs.map: \r -> r"#,
        "1\n(3, 9, 7)\n[{x: 3}, {}, {x: 7}]\n",
    );
}

#[test]
fn projected_records_print_only_present_fields_in_name_order() {
    check(
        r#"my xs:list {n:int,x?:str,y?:bool}=[{n:1,y:false},{n:2,x:"hi"},{n:3,}]
say (xs[0],xs[1],xs[2])
say xs"#,
        "({n: 1, y: false}, {n: 2, x: \"hi\"}, {n: 3})\n\
         [{n: 1, y: false}, {n: 2, x: \"hi\"}, {n: 3}]\n",
    );
}

#[test]
fn resumed_projected_list_guard_keeps_the_first_successful_projection() {
    let report = check(
        r#"act pick:
    our get: () -> int
my both(a:[pick] _) = catch a:
    pick::get(), k -> (k 1) + (k 2)
    v -> v
say: both:
    case ([1,2],7):
        (([x,..] | [..,x]),n) if x == pick::get() -> n+x
        _ -> 10"#,
        "18\n",
    );
    assert_eq!((report.captures, report.resumes), (1, 2));
}

#[test]
fn resumed_guards_see_the_selected_bindings() {
    let a = check(
        r#"act pick:
    our get: () -> int
my both(action: [pick] _) = catch action:
    pick::get(), k -> k 0 + k 2
    v -> v
say: both:
    case (1, 2):
        (x,_) | (_,x) if x == pick::get() -> x
        _ -> 10"#,
        "20\n",
    );
    let b = check(
        r#"act pick:
    our get: () -> bool
my both(a:[pick] _) = catch a:
    pick::get(), k -> (k true) + (k false)
    v -> v
say: both:
    case "go home":
        ~"go :key" if pick::get() -> key
        _ -> "!""#,
        "home!\n",
    );
    for t in [a, b] {
        assert_eq!((t.captures, t.resumes), (1, 2))
    }
}

#[test]
fn missing_parents_precede_defaults_and_resume_each_payload_once() {
    check(
        r##"act q:
    our take: {child?: {x?: int}} -> int
act ask:
    our get: () -> int
my pick r = catch q::take r:
    q::take {child:{x=ask::get()}}, k -> x
    q::take _, k -> 31
say: catch (pick {}): ask::get(), k -> 0
say: catch (pick {child:{},}): ask::get(), k -> k 2 + k 4"##,
        "31\n6\n",
    );
}

#[test]
fn missing_nested_field_forwards_the_original_request() {
    check(
        r##"act q:
    our take: {child?: {x?:int}} -> int
my pick r = catch q::take r:
    q::take {child:{x}}, k -> k x
say: catch (pick {child:{},}):
    q::take _, k -> k 31
say: catch (pick {child:{x:3,},}):
    q::take _, k -> k 31"##,
        "31\n3\n",
    );
}

#[test]
fn a_private_with_slot_is_visible_to_the_closure_only() {
    check(
        r##"my f x = add x with:
    my x = 7
    pub add y = x + y
say: (f 10,f 2)"##,
        "(17, 9)\n",
    );
}

#[test]
fn schedule_the_scope_before_the_entire_expression() {
    check(
        r##"my f x = c * x with:
    our c = base * 2
    my base = 3
say: f 2"##,
        "12\n",
    );
}

#[test]
fn an_expression_annotation_applies_to_the_result_of_a_resume() {
    check(
        r##"act ask:
    our get: () -> int
my read () = (ask::get() as float)
say: catch read(): ask::get(), k -> k 8"##,
        "8.0\n",
    );
}

#[test]
fn tuple_continuations_receive_native_and_user_results_in_order() {
    let t = check(
        r#"my unpack s =
    my (found,a,b) = builtin::str_partition s ","
    my (valid,n) = builtin::str_decimal a
    (found,valid,n,b)
my (f,t,x,y) = unpack "42,猫"
say (f,t,x,y)
say (unpack "+")"#,
        "(true, true, 42, 猫)\n(false, false, 0, )\n",
    );
    assert_eq!(t.tuple_windows, 5);
    check(
        r#"my test x =
    my p = (x, x+1)
    my (a,b) = p
    my ((c,d), e) = (p, (a,b))
    (p, c+d, e)
say: test 9"#,
        "((9, 10), 19, (9, 10))\n",
    );
    check(
        r#"my f (x,y) = (y,x)
my (a,b) = f (10,3)
say ((a,b),f (a,b))"#,
        "((3, 10), (10, 3))\n",
    );
}

#[test]
fn tuple_continuations_keep_protections_and_use_each_resumed_window() {
    let t = check(
        r#"my pair f = (f,f)
my (l,r) = pair (\x -> x+1)
say (l 1, r 2)"#,
        "(2, 3)\n",
    );
    assert_eq!(t.tuple_windows, 0);
    let t = check(
        r#"act flip:
    our next: () -> bool
my pair x = if flip::next(): (x,x+1) else: (x+2,x+4)
my total x =
    my (a,b) = pair x
    a+b
say: catch total 1:
    flip::next(), k -> k true + k false"#,
        "11\n",
    );
    assert_eq!(t.resumes, 2);
    assert_eq!(t.tuple_windows, 2);
}

#[test]
fn a_private_result_can_skip_only_definitely_rejected_tags() {
    let t = check(
        r#"my make x = just(x+1)
my run x = case make x:
    nil -> 0
    just y -> y*2
say: run 2"#,
        "6\n",
    );
    assert_eq!(t.tag_windows, 1);
    let t = check(
        r#"my wrap x = just x
say: case wrap 4:
    just n if {say n; n>4} -> n
    just a -> a+10
    nil -> 0"#,
        "4\n14\n",
    );
    assert_eq!(t.tag_windows, 0);
    let t = check(
        r#"my wrap x = just x
my answer n =
    my a = wrap n
    my b = case a:
        just x -> x+1
        nil -> 0
    (a,b)
say: answer 7"#,
        "(just 7, 8)\n",
    );
    assert_eq!(t.tag_windows, 0);
    check(
        r#"my make x = if x == 0: nil else: just x
say: case make 0:
    just y -> y
    nil -> 11"#,
        "11\n",
    );
}

#[test]
fn a_resumed_arm_reads_the_same_tag_payload_twice() {
    let t = check(
        r#"act coin:
    our flip: () -> bool
my make n = just n
my run n = case make n:
    nil -> 0
    just y -> if coin::flip(): y else: y+1
say: catch run 4: coin::flip(), k -> k true + k false"#,
        "9\n",
    );
    assert_eq!((t.tag_windows, t.resumes), (1, 2));
}

#[test]
fn reusing_an_operand_preserves_its_current_scope_and_callee() {
    check(
        r##"my using f x = f x
my twice n = using add n with:
    my k = n
    pub add x = k+x
my plus x = x+1
say: using twice 3
say: using plus 3
say: using twice 11"##,
        "6\n4\n22\n",
    );
}

#[test]
fn structural_symbol_payload_projects_unit_with_either_spelling() {
    check(
        r#"my f x = case x:
    :ready item -> item
say (f (:ready),f (:ready ()))
say: case (:ready): :ready () -> 7"#,
        "((), ())\n7\n",
    );
}

const TAGGED_ASK: &str = r"pub act ask:
    our get: () -> int
my inside (a:[ask] _) = catch a: ask::get(), k -> k 1
my outside (a:[ask] _) = catch a: ask::get(), k -> k 42
my emit () = ask::get()";

#[test]
fn tagged_permissions_belong_to_the_received_parameter_and_selected_branch() {
    for (program, expected) in [
        (
            r"my granted (x: :f (() -> [ask] int)) = case x: :f f -> inside (f())
my hidden (x: :f (() -> int)) = case x: :f f -> inside (f())
my wrapper data = granted data
my v = :f emit
say: outside (granted v)
say: outside (hidden v)
say: outside (wrapper v)
say: outside (granted v)",
            "1\n42\n42\n1\n",
        ),
        (
            r"my app(x: :outer (:f (() -> [ask] int) | :g (() -> int))) = case x: :outer v -> (case v: :f f -> inside (f()), :g f -> inside (f()))
say: outside (app (:outer (:f emit)))
say: outside (app (:outer (:g emit)))",
            "1\n42\n",
        ),
        (
            r"my test (x: :f (() -> [ask] int)) (y: :f (() -> int)) = (case x: :f f -> inside (f())) + (case y: :f g -> inside (g()))
my a = test (:f emit)
say: outside (a (:f emit))",
            "43\n",
        ),
        (
            r"pub first (xs: list (:f (() -> [ask] int))) = case xs[0]: :f f -> inside (f())
pub mapped (xs: list (:f (() -> [ask] int))) = xs.map (\t -> case t: :f f -> inside (f()))
say: outside (first [:f emit])
say: outside (mapped [:f emit])
say: outside (outside (mapped [:f emit, :f emit]))
say: outside (mapped [])",
            "1\n[42]\n[42, 42]\n[]\n",
        ),
    ] {
        check(&format!("{TAGGED_ASK}\n{program}"), expected);
    }
}

#[test]
fn tagged_permissions_follow_the_field_path_through_a_product() {
    for (body, expected) in [
        (
            r"pub check(r: {a: :f (() -> [ask] int), b: :f (() -> int)}) =
    (case r.a: :f f -> inside (f())) + (case r.b: :f f -> inside (f()))
say: outside (check {b: :f emit, a: :f emit})",
            "43\n",
        ),
        (
            r"my check(x: (:f (() -> [ask] int), :f (() -> int))) =
    (case x.0: :f f -> inside (f())) + (case x.1: :f f -> inside (f()))
say: outside (check (:f emit, :f emit))",
            "43\n",
        ),
        (
            r"pub check(r: :outer {t: :f (() -> [ask] int)}) = case r:
    :outer rr -> (case rr.t: :f f -> inside (f()))
say: outside (check (:outer {t: :f emit,}))",
            "1\n",
        ),
        (
            r"pub check(x:{t?: :f (() -> [ask] int)}) = case x:
    {t:p} -> (case p: :f f -> inside (f()))
    _ -> 3
say: outside (check {})
say: outside (check {t: :f emit,})",
            "3\n1\n",
        ),
    ] {
        check(&format!("{TAGGED_ASK}\n{body}"), expected);
    }
}

#[test]
fn tagged_record_aliases_preserve_the_numeric_payload_view() {
    check(
        r"type number = float
type state = {tag: :ready | :some number}
type packet = {payload: state}
pub read(x:packet) = case x.payload.tag: :ready -> 0.0, :some v -> v
say: read {payload: {tag: :some 7,},}
say: read {payload: {tag: :ready,},}",
        "7.0\n0.0\n",
    );
}

#[test]
fn tagged_fields_preserve_presence_and_convert_only_the_selected_tag() {
    check(
        r"pub read(r:{state?: :{a, b int}}) = case r:
    {state:v} -> (case v: :a -> 0, :b n -> n)
    _ -> 3
my pick b = if b: ({state: :b 4,}) else: ({})
say: read (pick true)
say: read (pick false)",
        "4\n3\n",
    );
    check(
        r"pub f(x:{s: :a float | :b}) = case x.s: :a n -> n, :b -> 0.0
my choose b = if b: ({s: :a 7,}) else: ({s: :b,})
say: f (choose true)
say: f (choose false)",
        "7.0\n0.0\n",
    );
    check(
        r"pub read(x:{k?: {s: :a int}}) = case x:
    {k: ks} -> (case ks.s: :a n -> n)
    _ -> -1
say: read {}
say: read {k: {s: :a 2,},}",
        "-1\n2\n",
    );
}

#[test]
fn tagged_domains_convert_only_the_selected_payload() {
    check(
        r"pub numeric(x: :a float | :b int) = case x: :a n -> say n, :b n -> say n
numeric (:a 3)
numeric (:b 3)
pub apply(x: :f (int -> float)) = case x: :f f -> f 3
say: apply (:f (\n -> n))
my v: :f (int -> float) = :f (\n -> n)
say: case v: :f f -> f 12",
        "3.0\n3\n3.0\n12.0\n",
    );
}

#[test]
fn tagged_sequence_elements_keep_numeric_and_callback_domains() {
    for head in ["list", "std::data::list::list", "array"] {
        let body = r"pub floatval(xs:list (:a float)) = xs.map (\v -> case v: :a n -> n)
say: floatval [:a 3]
pub test (xs: list (:f (() -> [ask] int))) = case xs[0]: :f f -> inside (f())
say: outside (test [:f emit, :f emit])";
        check(
            &format!(
                "{TAGGED_ASK}\n{}",
                body.replace("list (", &format!("{head} ("))
            ),
            "[3.0]\n1\n",
        );
    }
}

#[test]
fn grouped_tag_arms_bind_the_same_payload() {
    check(
        "say: case (:some 7): ((:some x)) -> x, _ -> 0\nsay: case (:ready): (:other) if {say 99; true} -> 0, (:ready x) if {say x; false} -> 1, ((:ready ())) -> 42",
        "7\n()\n42\n",
    );
}

#[test]
fn sole_rest_parameter_binds_the_entire_list() {
    check(
        include_str!("../fixtures/rest-list-parameter.yu"),
        "[]\n[1, 2]\n[3, 4]\n19\n7\n17\n42\n",
    );
}

#[test]
fn ignored_rest_parameter_still_rejects_a_scalar_before_cps_lowering() {
    use yu_core::effect::nominal::syntax::script::cps::Error;
    let lib = Prelude::standard().unwrap();
    let src = "our f ([.._]) = 1\nsay: f 8";
    assert!(matches!(
        lib.compile_cps_program_at(src.into(), None),
        Err(Error::Script(_))
    ));
}

#[test]
fn nested_rest_binding_preserves_the_projected_list() {
    check(
        include_str!("../fixtures/nested-list-bindings.yu"),
        "([], 1)\n([2, 3], 4)\n([5, 6], 7)\n17\n42\n19\n([8, 9], [8, 9])\n",
    );
}

#[test]
fn record_binding_after_an_escape_agrees_on_every_dispatch() {
    check(
        include_str!("../fixtures/record-binding-escape.yu"),
        "3\n7\n13\n17\n19\n23\n29\n(31, 37)\n(31, 37)\n",
    );
}

#[test]
fn destructured_reference_does_not_exist_after_an_escape_on_cps() {
    check(
        include_str!("../fixtures/reference-binding-escape.yu"),
        "3\n7\n13\n17\n19\n(29, 29)\n31\n47\n",
    );
}

#[test]
fn typed_tuple_case_uses_the_original_subject_and_the_annotated_binder() {
    check(
        include_str!("../fixtures/typed-tuple-case.yu"),
        "41\n1\n41.0\n42\n(41.0, (41, true))\n41\n",
    );
}

#[test]
fn typed_record_case_keeps_its_original_fields_for_aliases_and_guards() {
    check(
        include_str!("../fixtures/typed-record-case.yu"),
        "41.0\n1\n41.0\n42\n(41.0, 41, true)\n41\n",
    );
}

#[test]
fn tagged_tuple_checks_its_fields_before_the_guard() {
    check(
        include_str!("../fixtures/tagged-tuple-case.yu"),
        "true\n0\ntrue\n0\nfalse\n1\n((42, true), (0, false), (1, true))\n",
    );
    check("say: case (:pt (1,2)): ((:pt (a,b))) -> a+b", "3\n");
    check(
        "my inc n=n+1\nsay: case (:pt (inc,9)): :pt (g,x) -> g x\nsay: {my $cell=9; case (:pt (&cell,4)): :pt (r,x) -> r.get()+x}",
        "10\n13\n",
    );
}

#[test]
fn tagged_tuple_dormant_type_error_precedes_cps_lowering() {
    use yu_core::effect::nominal::syntax::{Cause, script::cps::Error};
    let library = Prelude::standard().unwrap();
    let source =
        "our p()=case (:pt (1,true)): :pt (a,b) -> b, :pt (x,y) -> {my wrong:int=true;y}\nsay p()";
    let Err(Error::Script(issue)) = library.compile_cps_program_at(source.into(), None) else {
        panic!("expected a source type error in the dormant arm");
    };
    assert_eq!(issue.cause, Cause::InconsistentTypes);
}

#[test]
fn directly_nested_tag_cases_keep_their_leaf_on_both_machines() {
    check(
        include_str!("../fixtures/nested-tag-case.yu"),
        "31\n11\n31\n(1, 2)\n7\n()\n8\n41\n42\n7\n7\n[3, 4]\n5\n()\n9\n",
    );
    use yu_core::effect::nominal::syntax::{Cause, script::cps::Error};
    let prelude = Prelude::standard().unwrap();
    let src = "our f(b:bool)=case (:outer (:inner b)): :outer (:inner true) -> 1\nsay: f true";
    let Err(Error::Script(issue)) = prelude.compile_cps_program_at(src.into(), None) else {
        panic!("expected uncovered Boolean payload");
    };
    assert_eq!(issue.cause, Cause::NonExhaustiveCase);
}

#[test]
fn tagged_scalar_patterns_share_the_checked_payload() {
    check(
        include_str!("../fixtures/tagged-scalar-case.yu"),
        "31\n11\n31\nfalse\n(1, 2)\n0\n8\n(42, 8)\n(7, 8)\n8\n",
    );
    check(
        "our p(b:bool)=case (:flag b): :flag true -> 1, :flag false -> 2\nsay: (p true,p false)",
        "(1, 2)\n",
    );
    check(
        "our p()=case (:entry 1):\n    :entry a -> a\n    :entry b ->\n        my ignored = (case 'go 0: _ -> 0)\n        say 99\n        b\nsay p()",
        "1\n",
    );
}

#[test]
fn malformed_tagged_scalar_arms_fail_before_cps_lowering() {
    use yu_core::effect::nominal::syntax::{Cause, script::cps::Error};
    let library = Prelude::standard().unwrap();
    for (source, cause) in [
        (
            "our p()=case (:entry 1): :entry a->a, _ -> {my wrong:int=true;wrong}\nsay p()",
            Cause::InconsistentTypes,
        ),
        (
            "our p()=case (:entry 1):\n    :entry a -> a\n    :entry b ->\n        my ignored = (case 'go 0: _ -> 0)\n        my wrong:int=true\n        b\nsay p()",
            Cause::InconsistentTypes,
        ),
        (
            "our p(b:bool)=case (:flag b): :flag true -> 1, :flag false if true -> 2\nsay p false",
            Cause::NonExhaustiveCase,
        ),
    ] {
        let Err(Error::Script(issue)) = library.compile_cps_program_at(source.into(), None) else {
            panic!("expected a source diagnostic: {source}");
        };
        assert_eq!(issue.cause, cause);
    }
}

#[test]
fn annotated_tuple_paths_keep_original_input_and_check_dormant_arms() {
    check(
        include_str!("../fixtures/annotated-tuple-paths.yu"),
        "(41.0, true, 2, ((41, true), 2))\n41\n41.0\n(41, true)\n41\n(41.0, true)\n",
    );
    use yu_core::effect::nominal::syntax::{Cause, script::cps::Error};
    let library = Prelude::standard().unwrap();
    let source =
        "say: case (:pt (1,true)): :pt ((n:float),b) -> n, :pt (a,b) -> {my wrong:int=true;wrong}";
    let Err(Error::Script(issue)) = library.compile_cps_program_at(source.into(), None) else {
        panic!("expected the type error in the dormant annotated case");
    };
    assert_eq!(issue.cause, Cause::InconsistentTypes);
}

#[test]
fn local_tuple_arms_keep_the_inputs_across_misses_and_repeated_guards() {
    let r = check(
        r#"act pick:
    our get: () -> int
my both(a:[pick] _) = catch a:
    pick::get(), k -> (k 1) + (k 2)
    v -> v
my choose xs n = case (xs, n):
    ([], _) -> 0
    ([x, ..], a) if x == pick::get() -> a+x
    ([y, ..], b) -> b*y
say: both: choose [1,2] 7"#,
        "15\n",
    );
    assert_eq!((r.captures, r.resumes), (1, 2));
}

#[test]
fn tuple_patterns_can_repeat_locals_and_fall_back_to_the_entire_value() {
    check(
        r#"my first xs = case (xs, xs):
    ([], _) -> []
    (_, []) -> []
    ([x, ..rest], [y, ..]) -> rest + [x+y]
my fallback a b = case (a, b):
    (0, _) -> (b,a)
    both -> both
my echo x =
    say x
    x
my ordered a b = case (echo a, echo b):
    (x, y) -> y-x
say: first [3,4,5]
say: first []
say: fallback 1 2
say: fallback 0 7
say: ordered 4 9"#,
        "[4, 5, 6]\n[]\n(1, 2)\n(7, 0)\n4\n9\n5\n",
    );
}

#[test]
fn list_lengths_distinguish_empty_exact_spread_and_failed_head_tests() {
    check(
        r#"my shape xs = case xs:
    [] -> 0
    [a] -> a
    [0, ..rest] -> builtin::length rest
    [a, ..middle, b] -> a + b + builtin::length middle
say: shape []
say: shape [6]
say: shape [0,2,3,4]
say: shape [3,2,1,6]
my rev xs ys = case xs:
    [] -> ys
    [x, ..rest] -> rev rest ([x] + ys)
say: rev [2,4,6,8] []
my code a b = case (a,b):
    ([], _) -> 2
    (_, []) -> 3
    ([x,..xs],[y,..ys]) -> x + y + builtin::length xs + builtin::length ys
say: code [7,8] [1,2,3]
say: code [2,3] []
say: code [] [2]"#,
        "0\n6\n3\n11\n[8, 6, 4, 2]\n11\n3\n2\n",
    );
}

#[test]
fn a_failed_resumed_list_guard_retains_the_original_suffix() {
    let r = check(
        r#"act branch:
    our choose: () -> bool
my both(x:[branch] _) = catch x:
    branch::choose(), k -> k true + k false
    v -> v
my pick xs = case xs:
    [] -> []
    [h, ..t] if branch::choose() -> t + [h+1]
    [h, ..t] -> [h] + t
say: both: pick [5,6,7]
say: both: pick [9]"#,
        "[6, 7, 6, 5, 6, 7]\n[10, 9]\n",
    );
    assert_eq!((r.captures, r.resumes), (2, 4));
}

#[test]
fn grouped_sole_rest_binders_have_the_same_cps_binding_path() {
    check(
        include_str!("../fixtures/grouped-rest-list-parameter.yu"),
        "[]\n[1, 2]\n[3, 4]\n19\n7\n17\n[5, 6]\n([8, 9], 42)\n",
    );
}
