//! §4 and §6. Resolution belongs to an occurrence. Argument order
//! and method effects are still part of execution.
use super::*;

#[test]
fn the_tour_and_declaration_examples_execute_from_their_sources() {
    examples(&[
        "01_struct_with",
        "11_attached_impl",
        "12_cast",
        "playground/data-methods",
        "playground/tour",
    ]);
}

#[test]
fn fields_can_be_named_like_standard_output_methods() {
    check(
        r#"my x={show:7, say:8}
say: x.show
say: x.say"#,
        "7\n8\n",
    );
}

#[test]
fn a_companion_precedes_a_shared_output_method() {
    check(
        r#"struct p {a:int} with:
    our s.say = s.a+1
say: p {a:3} .say"#,
        "4\n",
    );
}

#[test]
fn select_the_body_by_receiver_at_each_site() {
    check(
        r#"struct x {a:int} with:
    our p.f = p.a+1
struct y {a:int} with:
    our p.f = p.a-1
my a = x {a:10}
my b = y {a:10}
say: (a.f,b.f)"#,
        "(11, 9)\n",
    );
}

#[test]
fn a_suspended_method_keeps_its_receiver() {
    check(
        r#"act ask:
    our get: () -> int
struct one {a:int} with:
    our p.take = p.a + ask::get()
my p=one {a:2}
say: catch p.take:
    ask::get(), k -> k 4 + k 5"#,
        "13\n",
    );
}

#[test]
fn discarding_a_wider_field_still_evaluates_it() {
    check(
        r#"struct p {a:int}
my b = p {a:1, other: {say 99; 3}}
say: b.a"#,
        "99\n1\n",
    );
}

#[test]
fn use_the_solved_destination_of_an_implicit_conversion() {
    check(
        r#"struct id {raw:int}
cast(x: int): id = id {raw:x}
my f (a:id) = a.raw
say: f 9"#,
        "9\n",
    );
}

// The machine keeps one conversion of the whole value per site. It may
// decline any other combination, but must never compute another result.
#[test]
fn component_conversions_agree_with_the_script_unless_declined() {
    let lib = Prelude::standard().unwrap();
    for (body, expected) in [
        ("my f(b:bool):int = if b: u else: u\nsay: f true", "7\n"),
        ("my q:(int,str) = (u,\"a\")\nsay: q.0", "7\n"),
        ("my f(p:(int,str)) = p.0\nsay: f (u,\"a\")", "7\n"),
        ("my q:{x:int} = {x:u, y:1}\nsay: q.x", "7\n"),
        ("my c:opt int = opt::just u\nsay: c", "just 7\n"),
        (
            "my h(f:int->int) = f 3\nmy g(n:int) = id {raw:n}\nsay: h g",
            "3\n",
        ),
        (
            "struct p {a:int, b:int}\nmy c = p {a:u, b:2}\nsay: c.a",
            "7\n",
        ),
        (
            "my f b = if b: (1,\"a\") else: 1\nsay: (f true, f false)",
            "((1, a), 1)\n",
        ),
        (
            "my f b = if b: u else: 1\nmy g b =\n    my x:int = f b\n    x\nsay: (g true, g false)",
            "(7, 1)\n",
        ),
        (
            "my f b = if b: u else: 1\nmy use_int(n:int) = n + 1\nsay: (use_int (f true), use_int (f false))",
            "(8, 2)\n",
        ),
        (
            "my f b = opt::just (if b: u else: 1)\nmy x:opt int = f true\nmy y:opt int = f false\nsay: (x, y)",
            "(just 7, just 1)\n",
        ),
        (
            "struct vec {x:int} with:\n    our a.plus(n:int) = a.x + n\nmy v = vec {x:100}\nsay: (v.plus u, v.plus 1)",
            "(107, 101)\n",
        ),
        ("say: (2.add u, 7.eq u, 1.add 2)", "(9, true, 3)\n"),
        (
            "my f b = if b: u else: 1\nsay: ((f true).add 2, (f false).add 2, (f true).eq 7)",
            "(9, 3, true)\n",
        ),
        (
            "role Size 'a:\n    our a.size: int\nimpl Size int:\n    our a.size = a * 10\nmy f b = if b: u else: 1\nsay: ((f true).size, (f false).size)",
            "(70, 10)\n",
        ),
    ] {
        let src =
            format!("struct id {{raw:int}}\ncast(x:id): int = x.raw\nmy u = id {{raw:7}}\n{body}");
        let mut bytes = Vec::new();
        lib.compile_script(src.clone().into())
            .unwrap_or_else(|e| panic!("{src}: {e:?}"))
            .run_with_host(&mut bytes, 65536, Host::Preview)
            .unwrap();
        assert_eq!(bytes, expected.as_bytes(), "{src}");
        if let Ok(p) = lib.compile_cps_program_at(src.clone().into(), None) {
            assert_eq!(p.run(65536).unwrap(), bytes, "{src}");
        }
    }
}

#[test]
fn covariant_fixed_product_choices_agree_with_the_script() {
    let source = include_str!("../fixtures/fixed-product-join.yu");
    let (definitions, result) = source.trim_end().rsplit_once('\n').unwrap();
    let source = format!("{definitions}\nsay: {result}");
    check(
        &source,
        "3\n0\n4\n0\n((1,), (1, 2), (1, 2), (1,), (1,), (1, 2), (3,), (0, 1), (4,), (-1, 0), (1,), (1, 2))\n",
    );
    let lib = Prelude::standard().unwrap();
    let bad = "our f b=if b: (1,) else:(1,2)\nour g b={my x:(int,int)=f b;2}\nsay 3";
    let Err(yu_core::effect::nominal::syntax::script::cps::Error::Script(issue)) =
        lib.compile_cps_program_at(bad.into(), None)
    else {
        panic!("dormant consumer must be rejected before translation");
    };
    assert!(matches!(
        issue.cause,
        yu_core::effect::nominal::syntax::Cause::Arity
            | yu_core::effect::nominal::syntax::Cause::InconsistentTypes
    ));
}

#[test]
fn numeric_union_projection_is_checked_before_cps_translation() {
    use yu_core::effect::nominal::syntax::{Cause, script::cps::Error};
    let lib = Prelude::standard().unwrap();
    for source in [
        include_str!("../fixtures/missing-joined-position.yu"),
        "our g b=(if b: (1,) else: (1,2)).1\nsay 3",
    ] {
        let Err(Error::Script(issue)) = lib.compile_cps_program_at(source.into(), None) else {
            panic!("expected a written numeric projection error: {source}");
        };
        assert_eq!(issue.cause, Cause::InconsistentTypes);
        assert_eq!(&source[issue.range], ".1");
    }
}

#[test]
fn closure_list_choice_preserves_branch_effects() {
    check(
        include_str!("../fixtures/closure-list-choice.yu"),
        "41\n0\n",
    );
}

#[test]
fn one_function_accepts_converted_and_unconverted_arguments() {
    check(
        "struct id {raw:int}
cast(x:id): int = x.raw
my use_int(n:int) = n+1
my ap x = use_int x
say: ap 1
say: ap (id {raw:7})",
        "2\n8\n",
    );
}

#[test]
fn aliases_select_the_argument_representation() {
    check(
        r#"type t = float
type point = t
my f (x:point) = x
say: f 3"#,
        "3.0\n",
    );
}

#[test]
fn a_keyed_projection_evaluates_both_keys() {
    check(
        r#"role Pick 'container 'key:
    type value
    our container.pick: 'key -> value

struct pair 'left 'right { left: 'left, right: 'right } with:
    impl Pick int:
        type value = 'left
        our p.pick _ = p.left
    impl Pick bool:
        type value = 'right
        our p.pick _ = p.right
my p = pair { left: 10, right: false }
say: (p.pick ({say 1; 0}), p.pick ({say 2; true}))"#,
        "1\n2\n(10, false)\n",
    );
}

#[test]
fn method_values_preserve_partial_application() {
    check(
        r#"struct p {x:int} with:
    our a.plus n = a.x+n
my k = p {x:2} .plus
say: k 3"#,
        "5\n",
    );
}

#[test]
fn tuple_constructors_preserve_positional_fields() {
    check(
        r#"struct pair(int,str)
my p=pair(3,"four")
say p.0
say p.1"#,
        "3\nfour\n",
    );
}

#[test]
fn multiple_columns_are_distinct_from_one_tuple_argument() {
    check(
        r#"enum packet:
    pair int int
say: case packet::pair 3 4:
    packet::pair(x,y) -> x+y
say: packet::pair 1 2
say: ok (1,2)"#,
        "7\npair 1 2\nok (1, 2)\n",
    );
}

#[test]
fn nested_constructors_observe_only_exposed_spaces() {
    check(
        r#"say: just (just 3)
say: just (ok (just 3))"#,
        "just(just 3)\njust ok(just 3)\n",
    );
}

#[test]
fn only_the_selected_participating_fields_are_compared() {
    check(
        r#"struct point { x:int, y:int } derives Eq
say: point {x:1, y:2} == point {x:1, y:3}"#,
        "false\n",
    );
}

#[test]
fn structural_debug_keeps_the_declaration_order() {
    check(
        r#"struct point { z: str, a: int } derives Debug
my p = point { a: 2, z: "hi" }
say p.debug
say: just p
say: (just 1).debug"#,
        "point { z: \"hi\", a: 2 }\njust(point { z: \"hi\", a: 2 })\nopt::just 1\n",
    );
}

#[test]
fn debug_can_delegate_to_another_constructor() {
    check(
        r#"struct box { value:opt int, ignored:int } derives Debug via value
my wrap b = box {value:(if b: opt::just 7 else: opt::nil),ignored:0}
say: ok (wrap true)
say: ok (wrap false)"#,
        "ok(just 7)\nok nil\n",
    );
}

#[test]
fn the_debug_of_a_mixed_value_follows_the_arm_that_ran() {
    check(
        r#"struct dot { x: int } derives Debug
my pick n = if n == 0: dot {x:3} elsif n == 1: opt::just 1 elsif n == 2: "s" else: 4
say: (pick 0).debug
say: (pick 1).debug
say: (pick 2).debug
say: (pick 3).debug"#,
        "dot { x: 3 }\nopt::just 1\n\"s\"\n4\n",
    );
}

#[test]
fn structural_views_project_and_convert_at_the_same_boundary() {
    check(
        r##"my f (x:{u:int,y:float})=x
say: f {x:true,y:2,u:4}"##,
        "{u: 4, y: 2.0}\n",
    );
}

#[test]
fn the_active_constructor_selects_the_converted_column() {
    check(
        r##"my f (x:result float rat) = x
say: (f (ok 1), f (err 2))
enum box 'a = single 'a | empty
my pick (x:box float)=x
say: pick (box::single 2)"##,
        "(ok 1.0, err 2/1)\nsingle 2.0\n",
    );
}

#[test]
fn a_direct_struct_variable_uses_its_declaration_slot() {
    check(
        r##"struct xy 'a {x:'a}
my f (x:xy float) = x.x
say: f (xy {x:1})"##,
        "1.0\n",
    );
}

#[test]
fn scalar_cells_keep_the_representation_of_the_selected_location() {
    check(
        r##"my $x:float=1
say $x
&x=2
say $x
my $q:rat=1
&q=2
say $q"##,
        "1.0\n2.0\n2/1\n",
    );
}

#[test]
fn nested_list_patterns_bind_the_selected_rows_after_writes() {
    check(
        r#"my $p:list {y:list {n:any,w:int},x:int}=[{y:[{n:1,w:5}],x:7}]
my read p = case p: [{y:[{n,w}],x}] -> say (n,w+x), _ -> say "miss"
for i in 0..<3: &p[0].y[0].n=($p[0].y[0].n,i)
read $p
&p[0].y=[]
read $p
&p[0].y=[{n:true,w:8}]
read $p"#,
        "((((1, 0), 1), 2), 12)\nmiss\n(true, 15)\n",
    );
}

#[test]
fn nested_index_writes_read_before_rhs_and_keep_live_siblings() {
    check(
        r#"my $p = {v:[{x:3,y:4},{x:5,y:6}],n:1,}
my old = $p
my &q = &p
&q.v[{say "i"; 0}].x += {say "rhs"; &p.v[0].y=8; &p.n=5; 2}
say old.v[0].x
say $p.v[0].x
say $p.v[0].y
say $p.n"#,
        "i\nrhs\n3\n5\n8\n5\n",
    );
    check(
        r#"my $p = {v:[[1,2],[3,4]],n:1,}
my $i = 0
&p.v[{say "i"; $i}][{say "j"; &i=1; $i}] += {say "rhs"; &p.v=[[8,9],[3]]; 2}
say $p.v"#,
        "i\nj\nrhs\n[[8, 4], [3]]\n",
    );
    check(
        r#"my $p = {v:[{x:[{t:3,u:4},{t:5,u:6}],y:3}],n:1,}
my put &r = &r.v[0].x[1].t+=3
put &p
say $p.v[0].x[1].t"#,
        "8\n",
    );
}

#[test]
fn nested_index_writes_keep_selected_and_custom_references() {
    check(
        r#"my $p = {v:[[1,2],[3,4]],n:1,}
my $q = {v:[[1],[2,3]],n:2,}
my &t = if $p.n==1: &p else: &q
&t.v[0][1]+=5
say $p.v
say $q.v"#,
        "[[1, 7], [3, 4]]\n[[1], [2, 3]]\n",
    );
    check(
        r#"my $p = {v:[[1,2],[3,4]],n:1,}
my &r = ref {run: \f -> {&p=f $p; &p=f $p}}
&r.v[{say "i"; 0}][{say "j"; 1}]={say "rhs"; 8}
say $p.v"#,
        "i\nj\nrhs\n[[1, 8], [3, 4]]\n",
    );
    check(
        r#"my $p=[{s:"abcd",x:3}]
&p[0].s[1..<3]+="X"
say $p[0].s"#,
        "abcXd\n",
    );
}

#[test]
fn nested_dynamic_columns_keep_independent_layouts_during_writes() {
    check(
        r#"my $p:list {x:list (any,int),y:list {n:any,w:int},z:any}=[{x:[(2,3)],y:[{n:1,w:5}],z:"abc"}]
my old = $p
for i in 0..<3:
    &p[0].x[0]=(($p[0].x[0].0,i),4)
    &p[0].y[0].n=[$p[0].y[0].n,i]
    &p[0].z=($p[0].z,i)
say old[0]
say $p[0]"#,
        "{x: [(2, 3)], y: [{n: 1, w: 5}], z: \"abc\"}\n{x: [((((2, 0), 1), 2), 4)], y: [{n: [[[1, 0], 1], 2], w: 5}], z: (((\"abc\", 0), 1), 2)}\n",
    );
    check(
        r#"my $p:list {v:list {n:any,x:int}}=[{v:[{n:7,x:1}],}]
my put &r x = &r[0].v=x
put &p []
say $p[0].v
put &p [{n:(1,true),x:8}]
case $p[0].v: [{n,x},..tail] -> say (n,x,tail), _ -> say "miss""#,
        "[]\n((1, true), 8, [])\n",
    );
}

#[test]
fn nested_index_writes_preserve_dynamic_layouts_and_snapshots() {
    check(
        r#"my $p:{v:list (list any),n:int}={v:[[7,8]],n:1,}
my old = $p
for i in 0..<3: &p.v[0][0]=($p.v[0][0],i)
say old.v
say $p.v"#,
        "[[7, 8]]\n[[(((7, 0), 1), 2), 8]]\n",
    );
    check(
        r#"my $p:{v:list {x:any,y:int},n:int}={v:[{x:7,y:1}],n:1,}
my save = $p
for i in 0..<3: &p.v[0].x=($p.v[0].x,i)
&p.v[0].y += 2
say save.v[0]
say $p.v[0]
case $p.v: [{x,y}] -> say y, _ -> say 0"#,
        "{x: 7, y: 1}\n{x: (((7, 0), 1), 2), y: 3}\n3\n",
    );
}

#[test]
fn indexed_field_compounds_read_once_and_patch_the_live_record() {
    check(
        r#"my $p = {a:{v:[3,4],},n:1,}
my old = $p
my &r = &p
&r.a.v[{say "index"; 0}] += {say "rhs"; &p.n=7; &p.a.v=[8,9]; 2}
say old.a.v
say $p.a.v
say $p.n"#,
        "index\nrhs\n[3, 4]\n[5, 9]\n7\n",
    );
    check(
        r#"my $p={v:[3,4],n:1,}
my $q={v:[5,6],n:7,}
my &r=if $p.n==1: &q else: &p
&r.v[1]+=10
say $p.v
say $q.v"#,
        "[3, 4]\n[5, 16]\n",
    );
    check(
        r#"my $p = {s:"abcde",n:1,}
&p.s[1..<3]+={&p.n=7; "xy"}
say $p.s
say $p.n"#,
        "abcxyde\n7\n",
    );
}

#[test]
fn indexed_fields_preserve_dynamic_rows_and_declared_owners() {
    check(
        r#"my $p:{v:list (any,int),n:int}={v:[(7,1)],n:1,}
my save = $p
my &alias = &p
for i in 0..<3: &alias.v[0]=(($p.v[0].0,i),$p.v[0].1+1)
say save.v
say $p.v
case $p.v: [(a,b)] -> say: b+1, _ -> say 0"#,
        "[(7, 1)]\n[((((7, 0), 1), 2), 4)]\n5\n",
    );
    check(
        r#"struct bag {v:list int,n:int}
my $p=bag {v:[1,2],n:1}
&p.v[0] += 4
say $p.v"#,
        "[5, 2]\n",
    );
}

#[test]
fn indexed_field_callbacks_capture_the_key_and_rhs_once() {
    check(
        r#"my $p:{v:list int,n:int}={v:[3,4],n:1,}
my &r=ref {run: \f -> {&p=f $p; &p=f $p}}
&r.v[{say "key"; 1}]={say "rhs"; 9}
say $p.v"#,
        "key\nrhs\n[3, 9]\n",
    );
}

#[test]
fn field_writes_keep_the_other_updates_made_by_the_rhs() {
    check(
        r##"type reading = {x:float,y:int}
my $p:{a:reading}={a:{x:1,y:0},}
my &alias = &p
my before = $p
&alias.a.x={say "once"; &p.a.y=5; 2}
say: (before.a.x, before.a.y, $p.a.x, $p.a.y)"##,
        "once\n(1.0, 0, 2.0, 5)\n",
    );
}

#[test]
fn shared_numeric_demand_converts_only_operands() {
    check(
        r##"our mixed x y = (x+y, x+1, y+1, x, y)
say: mixed 1 2.0
say: mixed (1/2) 3
say: mixed 4 5"##,
        "(3.0, 2.0, 3.0, 1, 2.0)\n(7/2, 3/2, 4/1, 1/2, 3)\n(9, 5, 6, 4, 5)\n",
    );
}

#[test]
fn numeric_demands_follow_argument_positions_through_partial_patterns() {
    check(
        r#"our mixed x (a,b) y = (x+y,x+1,y+1,x,y,a,b)
my partial = mixed 1 (3,4)
say: partial 2.0
say: partial 2
say: mixed (1/2) (3,4) 3"#,
        "(3.0, 2.0, 3.0, 1, 2.0, 3, 4)\n(3, 2, 3, 1, 2, 3, 4)\n(7/2, 3/2, 4/1, 1/2, 3, 3, 4)\n",
    );
    check(
        r#"my mix (a,b) (c,d) x y=(x+y, x+1, y+1, x, y)
say: mix (0,1) (2,3) 1 2.0"#,
        "(3.0, 2.0, 3.0, 1, 2.0)\n",
    );
}

#[test]
fn a_later_stage_reads_the_dictionary_of_the_called_function() {
    check(
        r#"my ratio x (a,b) y=x/y
my divide x = (ratio x (1,2) 0,x/3.0,x)
say: divide 3"#,
        "(inf, 1.0, 3)\n",
    );
}

#[test]
fn representation_precedes_a_callee_division() {
    check(
        r##"my ratio x y=x/y
my divide x = (ratio x 0,x/3.0,x)
say: divide 3"##,
        "(inf, 1.0, 3)\n",
    );
}

#[test]
fn unary_method_and_indirect_site_share_the_same_demand() {
    check(
        r##"my inc x=x+1
my relay x=inc x
my mixed x y=(inc y,relay x,x.add 1,x+1.0,x)
say: mixed 3 4
say: inc 5"##,
        "(5, 4.0, 4.0, 4.0, 3)\n6\n",
    );
}

#[test]
fn shared_numeric_floors_survive_delayed_recursive_operands() {
    check(
        r#"our f n i =
    if i < 1: (n/0,n/2.0,n) else: f n (i-1)
say: f (3/2) 2
say: f 1 1"#,
        "(inf, 0.75, 3/2)\n(inf, 0.5, 1)\n",
    );
}

#[test]
fn mutual_recursion_keeps_the_minimum_even_with_two_pending_operands() {
    check(
        r#"our f n =
    my g i = if i < 1: n+n else: h (i-1)
    my h i = if i < 1: n+n else: g (i-1)
    (g 1,g 2,n+(1/2),n)
say: f 1
say: f (3/2)
say: f 2.0"#,
        "(2/1, 2/1, 3/2, 1)\n(3/1, 3/1, 2/1, 3/2)\n(4.0, 4.0, 2.5, 2.0)\n",
    );
}

#[test]
fn a_lexical_division_selects_its_width_before_evaluating_the_operator() {
    check(
        r#"our divide n =
    my g x (y,z)=(n/0,x,y,z,n)
    (g 3 (4,5),n/2.0)
say: divide 1"#,
        "((inf, 3, 4, 5, 1), 0.5)\n",
    );
}

#[test]
fn each_read_of_a_lexical_alias_has_its_own_widths_after_the_captures() {
    check(
        r#"our f n m =
    my g x y = (x+1,y+1,n)
    my h = g
    (h m n,h m 1,n+1.0,m+(1/2),n,m)
say: f 1 2
say: f (1/2) 2"#,
        "((3/1, 2.0, 1), (3/1, 2, 1), 2.0, 5/2, 1, 2)\n\
         ((3/1, 1.5, 1/2), (3/1, 2, 1/2), 1.5, 5/2, 1/2, 2)\n",
    );
}

#[test]
fn a_local_lambda_joins_written_arguments_and_captured_numeric_values() {
    check(
        r#"our f n m =
    my g = \x -> (n+x,n+1,x+1,n,x)
    g m
say: f 1 2.0
say: f (1/2) 1
say: f 1 2"#,
        "(3.0, 2.0, 3.0, 1, 2.0)\n(3/2, 3/2, 2/1, 1/2, 1)\n(3, 2, 3, 1, 2)\n",
    );
}

#[test]
fn a_width_slot_is_local_to_the_application() {
    check(
        r##"my inc x=x+1
my f x y=(inc x,x+y,inc y)
say: f 1 2.0
say: f (1/2) 2
say: f 3 4
say: inc 2"##,
        "(2.0, 3.0, 3.0)\n(3/2, 5/2, 3/1)\n(4, 7, 5)\n3\n",
    );
}

#[test]
fn each_resume_restores_its_width_evidence() {
    check(
        r##"act ask:
    our pick: () -> int
my mixed x y = (x+y, x+ask::pick(), y)
say: catch mixed 1 2.5:
    ask::pick(), k -> {say (k 3); k 4}"##,
        "(3.5, 4.0, 2.5)\n(3.5, 5.0, 2.5)\n",
    );
}

#[test]
fn a_partial_method_keeps_the_callback_contract() {
    check(
        r##"role Map 'a:
    our a.eval: (int -> float) -> float
impl int: Map:
    our n.eval f = f n + f (n+1)
our eval n = n.eval
my inc n = n + 1
say: (eval 3 inc, eval 4 (\x -> x * 2))"##,
        "(9.0, 18.0)\n",
    );
}

#[test]
fn method_callbacks_use_the_declared_grant() {
    check(
        r##"act ask:
    our get: () -> int
role Visit 'a:
    our a.visit: (() -> [ask] int) -> int
struct box {v:int}
impl box: Visit:
    our b.visit f = catch f(): ask::get(), k -> b.v
our later b = b.visit
our probe b (f: () -> [ask] int) = b.visit f
my b = box {v:5}
my get () = ask::get()
say: (later b get, probe b get, b.visit (\_ -> 3))"##,
        "(5, 5, 3)\n",
    );
}

#[test]
fn the_method_argument_is_converted() {
    check(
        r##"role To 'a:
    our a.f: float -> float
impl int: To:
    our n.f x = x+1
say: (2.f 4, 3.f 2.5)"##,
        "(5.0, 3.5)\n",
    );
}

#[test]
fn the_callback_result_is_converted_before_its_next_use() {
    check(
        r##"role To 'a:
    our a.f: (int -> float) -> float
impl int: To:
    our n.f g = g n / g 0
say: 2.f (\x -> x)"##,
        "inf\n",
    );
}

#[test]
fn derived_equality_calls_the_member_of_its_field() {
    check(
        r##"struct note {v:int}
struct box {n:note} derives Eq
impl Eq note:
    our x.eq y = x.v == y.v
say: box {n:note {v:3}} == box {n:note {v:3}}"##,
        "true\n",
    );
}

#[test]
fn explicit_element_equality_also_applies_inside_a_derived_body() {
    // §6.2 now supplies Eq (list str). Make the nested instance
    // distinguishable from both structural and first-element equality.
    check(
        r##"struct item {key:str, other:int}
struct point {value:list item} derives Eq
impl Eq item:
    our x.eq y = x.key == y.key
my a = item {key:"a",other:1}
my b = item {key:"b",other:2}
my c = item {key:"a",other:3}
say: point {value:[a]} == point {value:[b]}
say: point {value:[a]} == point {value:[c]}
say: ([a]+[b]) == ([c]+[b])
say: [a,b] == [c,c]
say: [a] == [c,b]
say: just a == just c
say: [just a,nil] == [just c,nil]
say: [just a,nil] == [nil,just c]
say: [1]==[2]"##,
        "false\ntrue\ntrue\nfalse\nfalse\ntrue\ntrue\nfalse\nfalse\n",
    );
}

#[test]
fn a_nested_dictionary_survives_an_open_member_and_multiple_instantiations() {
    check(
        r#"struct leaf {key:int, other:int}
impl Eq leaf:
    our x.eq y = x.key == y.key
struct cell 'a {v:list (opt 'a)} derives Eq
our same(x:cell 'a,y:cell 'a)=x == y
my a = leaf {key:1,other:2}
my b = leaf {key:1,other:3}
my c = leaf {key:2,other:3}
my x = cell {v:[just a, nil]}
my y = cell {v:[just b, nil]}
my z = cell {v:[just c, nil]}
say: same x y
say: same x z
say: same (cell {v:[just 1]}) (cell {v:[nil]})
say: [[a,b]] == [[c,b]]
say: [just [a,b],nil] == [just [b,a],nil]"#,
        "true\nfalse\nfalse\nfalse\ntrue\n",
    );
}

#[test]
fn a_collection_uses_one_numeric_width_per_call_and_preserves_exact_integers() {
    check(
        r#"our same x y = x == y
say: same [9007199254740993] [9007199254740992]
say: same [9007199254740993,1.0] [9007199254740992,1.0]
say: same [just 9007199254740993] [just 9007199254740992]
say: same [just 9007199254740993,just 1.0] [just 9007199254740992,just 1.0]
say: same [true] [false]
my f = [9007199254740993, 1.0].eq
say: f [9007199254740992, 1.0]
say: just [9007199254740993,1.0] == just [9007199254740992,1.0]
say: [9007199254740993,1/3].eq [9007199254740992,1/3]
my a = [nil,just 9007199254740993,just 1.0]
my b = [nil,just 9007199254740992,just 1.0]
say: (a == b, a[1] == b[1])"#,
        "false\ntrue\nfalse\ntrue\nfalse\ntrue\ntrue\nfalse\n(true, true)\n",
    );
}

#[test]
fn a_shared_list_cannot_skip_a_non_reflexive_comparison() {
    check(
        r#"struct note {v:int}
impl Eq note:
    our x.eq y = false
my a = note {v:3}
my xs = [a,a]
say: xs == xs
say: [just a,nil].eq [just a,nil]
say: just a == just a
say: [] == xs"#,
        "false\nfalse\nfalse\nfalse\n",
    );
}

#[test]
fn an_eq_receiver_and_its_argument_use_the_same_dictionary() {
    check(
        r##"struct point 'a {value:'a}
impl Eq (point 't) where 't: Eq:
    our x.eq y = x.value == y.value
our same(x:point 'a,y:point 'a) = x.eq y
say: same (point {value:1}) (point {value:2})
say: same (point {value:true}) (point {value:true})"##,
        "false\ntrue\n",
    );
}

#[test]
fn two_equalities_on_the_same_chain_can_call_different_members() {
    check(
        r##"struct note {v:int}
impl Eq note:
    our x.eq y = true
my x=note {v:0}
my y=note {v:2}
say: x == y and 1 == 2
say: x.eq y"##,
        "false\ntrue\n",
    );
}

#[test]
fn derived_positional_projections_keep_their_declaration_order() {
    check(
        r##"struct point(int,int) derives Eq
say: point(1,2) == point(1,2)
say: point(1,2) == point(1,3)"##,
        "true\nfalse\n",
    );
}

#[test]
fn a_group_of_projections_evaluates_the_receiver_once() {
    check(
        r##"struct point {x:int,y:int} with:
    our p.add n = {say "method"; p.y+n}
my take() = {say "receiver"; point {x:2,y:3}}
say: take().(x, add({say "argument";4}))
say: take().{first:x, first:add({say "argument";4})}
say: take().()
say: take().{}"##,
        "receiver\nargument\nmethod\n(2, 7)\nreceiver\nargument\nmethod\n{first: 2}\nreceiver\n()\nreceiver\n{}\n",
    );
}

#[test]
fn the_previous_projection_survives_each_argument_resumption() {
    check(
        r##"act ask:
    our get: () -> int
struct point {x:int,y:int} with:
    our p.add n = {say "method"; p.y+n}
my take() = {say "receiver"; point {x:2,y:3}}
my collect (x:[ask] _) = catch x:
    ask::get(), k -> {say: k 1; k 4}
    v -> v
say: collect: take().(x,add(ask::get()),y)"##,
        "receiver\nmethod\n(2, 4, 3)\nmethod\n(2, 7, 3)\n",
    );
}

#[test]
fn fields_follow_the_selected_order_and_labels() {
    check(
        r##"my record = {one:2, two:3}
say: record.(two,one)
say: record.{x:one,y:two}"##,
        "(3, 2)\n{x: 2, y: 3}\n",
    );
}

#[test]
fn two_environments_serve_all_direct_calls_of_one_body() {
    let t = check(
        r#"role Measure 'a:
    our a.score: int
    our a.active: bool
impl int: Measure:
    our x.score = x + 2
    our x.active = x == 2
impl Measure bool:
    our x.score = if x: 4 else: 5
    our x.active = x
our measure x = (x.score, x.active)
say: (measure 2, measure false, measure 2, measure true, measure 1)"#,
        "((4, true), (5, false), (4, true), (4, true), (3, false))\n",
    );
    assert_eq!(t.closures, 2);
}

#[test]
fn each_resume_keeps_the_original_second_method() {
    let t = check(
        r#"act ask:
    our get: () -> int
role Read 'a:
    type effects
    our a.read: [effects] int
    our a.score: int
impl int: Read:
    type effects = [ask]
    our x.read = ask::get()
    our x.score = x+5
impl Read bool:
    type effects = []
    our x.read = if x: 3 else: 4
    our x.score = if x: 2 else: 1
our read x = x.read+x.score
our once () = read 1
say: catch once(): ask::get(), k -> read true + k 2 + k 1"#,
        "20\n",
    );
    assert_eq!((t.requests, t.resumes), (1, 2));
}

#[test]
fn empty_lists_select_methods_by_checked_element_type() {
    check(
        r##"role Read 'a:
    our a.read: int
impl Read (list int):
    our ns.read = 1
impl Read (list str):
    our ws.read = 2
our read x = x.read
our n(x:list int)=read x
our w(x:list str)=read x
say: (n [],w [], n [1],w ["a"])"##,
        "(1, 2, 1, 2)\n",
    );
}

#[test]
fn the_second_argument_can_select_the_result_type() {
    check(
        r##"struct backend {label:str}
struct command 'key { format:'key, value:str }
role Render 'backend 'key:
    type repr
    our backend.render: command 'key -> repr
impl backend: Render int:
    type repr = str
    our b.render req = b.label + req.value
impl Render backend bool:
    type repr = bool
    our b.render req = req.format
our run b req = b.render req
my b = backend {label:"Hi "}
say: (run b (command {format:true, value:"ok"}), run b (command {format:1, value:"there"}))"##,
        "(true, Hi there)\n",
    );
}

#[test]
fn pass_evidence_through_a_polymorphic_wrapper() {
    check(
        r##"role Measure 'a:
    our a.score: int
    our a.active: bool
impl int: Measure:
    our x.score = x + 2
    our x.active = x == 2
impl Measure bool:
    our x.score = if x: 4 else: 5
    our x.active = x
our measure x = (x.score, x.active)
our via x = measure x
say: (via 1,via false)"##,
        "((3, false), (5, false))\n",
    );
}

#[test]
fn descending_prerequisites_reuse_one_method_body() {
    check(
        r##"role Read 'c:
    type value
    our c.read: value
struct wrapper 'a {x:'a} with:
    impl Read where 'a: Read(value='b):
        type value='b
        our p.read=p.x.read
impl Read int:
    type value=int
    our n.read=n+1
our probe ()=(wrapper {x:wrapper {x:4}}).read
say: probe()"##,
        "5\n",
    );
}

#[test]
fn the_selected_premise_can_request_an_effect() {
    check(
        r##"act ask:
    our get: () -> int
role Pick 'c 'k:
    type value
    type effects
    our c.pick: 'k -> [effects] value
struct leaf {v:int} with:
    impl Pick int:
        type value=int
        type effects=[ask]
        our x.pick k=x.v + ask::get()
struct pair 'a {one:'a,two:'a}
impl Pick (pair 'a) int where 'a: Pick(int,value=int,effects='e):
    type value=int
    type effects='e
    our x.pick k=x.two.pick k
our read n=(pair {one:leaf {v:0},two:leaf {v:n}}).pick 1
say: catch read 7: ask::get(), k -> k 9"##,
        "16\n",
    );
}

#[test]
fn a_bare_empty_named_structure_is_a_value() {
    check(
        r#"struct marker {} derives Debug
say marker.debug
say: (marker {}).debug
say: ({my x = marker; x.debug})"#,
        "marker { }\nmarker { }\nmarker { }\n",
    );
}

#[test]
fn immediate_float_words_preserve_special_values_and_rounding() {
    check(
        r#"say (1.0/0.0, 0.0/0.0, 1.0/(0.0/(-1.0)))
say (0.0/0.0 == 0.0/0.0)
say ((1/3) + 0.25, 1.0/2, 5-2.0)"#,
        concat!(
            "(inf, NaN, -inf)\nfalse\n",
            "(0.5833333333333332593184650249895639717578887939453125, 0.5, 3.0)\n"
        ),
    );
    check(
        r#"my f (x:float) = x
say (f 9007199254740992, f 9007199254740993, f 9007199254740995)
say (9007199254740993 + 0.0, 0.0 - 9007199254740995)
say: (9223372036854775807 + 0.0, (0-9223372036854775808)+0.0)"#,
        concat!(
            "(9007199254740992.0, 9007199254740992.0, 9007199254740996.0)\n",
            "(9007199254740992.0, -9007199254740996.0)\n",
            "(9223372036854775808.0, -9223372036854775808.0)\n"
        ),
    );
    check(
        r#"my $x:float = 1.0
&x = 2
say $x
&x = 1/2
say ($x, 1.0/$x)"#,
        "2.0\n(0.5, 2.0)\n",
    );
    let t = check(
        r#"act pick:
    our n: () -> int
my both (x: [pick] _) = catch x:
    pick::n(), k -> (k 1, k 2)
    v -> (v,v)
say: both (1.0 / pick::n())"#,
        "(1.0, 0.5)\n",
    );
    assert_eq!(t.resumes, 2);
}

#[test]
fn a_width_environment_keeps_its_entry_through_argument_evaluation() {
    let t = check(
        r#"my turn c s x y = (c*x+s*y, c*y-s*x)
my rotate a b x y =
    my (s,t) = turn a b x y
    (s,t,a*1.0)
say: rotate 0.5 2.0 1.0 2.0"#,
        "(4.5, -1.0, 0.5)\n",
    );
    assert_eq!(t.numeric_calls, 1);
    check(
        r#"my ratio x y=x/y
my divide x =
    my g = ratio x
    (g 2,x/3.0,x)
say: divide 3"#,
        "(3/2, 1.0, 3)\n",
    );
    let t = check(
        r#"act coin:
    our toss: () -> bool
my ratio x y = x/y
my divide x = (ratio x (if coin::toss(): 0 else: 2),x/3.0,x)
say: catch divide 3: coin::toss(), k -> {say (k true); k false}"#,
        "(inf, 1.0, 3)\n(1.5, 1.0, 3)\n",
    );
    assert_eq!((t.resumes, t.numeric_calls), (2, 2));
}

#[test]
fn a_local_callback_captures_the_callers_dictionary() {
    check(
        r#"role Measure 'a:
    our a.score: int
impl int: Measure:
    our x.score = x + 2
impl Measure bool:
    our x.score = if x: 4 else: 5
our scores x =
    my offset = 10
    my add y = offset + y + x.score
    [1,2].map add
say (scores 1,scores false,scores true)"#,
        "([14, 15], [16, 17], [15, 16])\n",
    );
}

#[test]
fn a_companion_supplies_the_dictionary_of_its_callee() {
    check(
        r#"role Measure 'a:
    our a.score: int
impl int: Measure:
    our x.score = x + 2
impl Measure bool:
    our x.score = if x: 4 else: 5
our sum x n = n + x.score
struct sample 'a {x:'a} with:
    our self.add_score n = sum self.x n
say ((sample {x:1}).add_score 10,(sample {x:false}).add_score 20)"#,
        "(13, 25)\n",
    );
}

#[test]
fn a_method_argument_uses_the_dictionary_where_it_was_selected() {
    check(
        r#"role Measure 'a:
    our a.score: int -> int
impl int: Measure:
    our x.score n = x + n
impl Measure bool:
    our x.score n = if x: 4*n else: 5*n
our apply f = f 2
our via x = apply x.score
say (via 1,via false)"#,
        "(3, 10)\n",
    );
}

#[test]
fn a_resumed_local_closure_uses_the_outer_invocations_method() {
    let t = check(
        r#"act ask:
    our get: () -> int
role Read 'a:
    type effects
    our a.read: [effects] int
    our a.score: int
impl int: Read:
    type effects = [ask]
    our x.read = ask::get()
    our x.score = x+5
impl Read bool:
    type effects = []
    our x.read = if x: 3 else: 4
    our x.score = if x: 2 else: 1
our read x =
    my helper () = x.read+x.score
    helper()
our once () = read 1
say: catch once(): ask::get(), k -> read true + k 2 + k 1"#,
        "20\n",
    );
    assert_eq!((t.requests, t.resumes), (1, 2));
}

#[test]
fn a_partial_application_carries_its_dictionary_to_a_different_caller() {
    check(
        r#"role Measure 'a:
    our a.score: int
impl int: Measure:
    our x.score = x + 2
impl Measure bool:
    our x.score = if x: 4 else: 5
our offset x n = x.score + n
our pass f = f 10
our via x = pass (offset x)
say (via 1,via false)"#,
        "(13, 15)\n",
    );
}

#[test]
fn applying_after_the_creator_returns_recovers_each_captured_method() {
    check(
        r#"role Measure 'a:
    our a.score: int
impl int: Measure:
    our x.score = x + 2
impl Measure bool:
    our x.score = if x: 4 else: 5
our offset x n = x.score+n
our via x = offset x
my first = via 1
my second = via true
say (second 10,first 10,second 20)"#,
        "(14, 13, 24)\n",
    );
}

#[test]
fn a_callback_passed_before_its_first_argument_gets_the_callers_dictionary() {
    check(
        r#"role Measure 'a:
    our a.score: int
impl Measure int:
    our x.score = x + 2
impl Measure bool:
    our x.score = if x: 4 else: 5
our offset x n = x.score+n
our through h x = h x
our make x = through offset x
my a = make 1
my b = make false
say (b 10,a 10,b 20)"#,
        "(15, 13, 25)\n",
    );
}

#[test]
fn forwarding_an_unapplied_callback_twice_keeps_its_original_dictionary() {
    check(
        r#"role Measure 'a:
    our a.score: int
impl Measure int:
    our x.score = x + 2
impl Measure bool:
    our x.score = if x: 4 else: 5
our pick x = x.score
our invoke h v = h v
our send h v = invoke h v
our score x = send (pick) x
say (score true,score 7,score false)"#,
        "(4, 9, 5)\n",
    );
}

#[test]
fn piping_a_callback_supplies_evidence_at_the_left_operand() {
    check(
        r#"role Observe 'a:
    our a.value: int
impl Observe int:
    our x.value = x+1
impl Observe bool:
    our x.value = if x: 7 else: 8
our pick x = x.value
our send v h = h v
our score v = (pick) | send v
say (score true,score 3)"#,
        "(7, 4)\n",
    );
}

#[test]
fn the_receiver_parameter_carries_the_numeric_width_and_the_method_row() {
    check(
        "role Forward 't:
    our t.forward: 't -> [out] 't
impl Forward float:
    our x.forward y =
        say x
        y
my later = (1.0).forward
say 0
say: later 2",
        "0\n1.0\n2.0\n",
    );
}

#[test]
fn a_default_and_the_method_it_calls_use_one_dictionary_at_invocation() {
    check(
        r#"role Equal 't:
    type effects
    our t.equal: 't -> [effects] bool
    our t.different b = not (t.equal b)
impl Equal int:
    type effects = [out]
    our x.equal y =
        say "checking"
        x == y
impl Equal str:
    type effects = []
    our s.equal t = s == t
my later = (1).different
say 0
say: later 2
say: "ok".different "ok""#,
        "0\nchecking\ntrue\nfalse\n",
    );
}

#[test]
fn scalar_keyed_members_are_captured_before_the_key_and_its_effects() {
    check(
        r#"role Index 'c 'k:
    type value
    our c.index: 'k -> value
impl Index str int:
    type value = char
    our s.index i = std::text::str::index_raw s i
my get = "が👩‍🚀".index
say: (get 0).to_string
say: ("が👩‍🚀"[1]).to_string
say: ("が👩‍🚀".index 0).to_string"#,
        "が\n👩‍🚀\nが\n",
    );
    check(
        r#"use std::list::*
impl Index str int:
    type value = char
    our s.index i = std::text::str::index_raw s i

my get = "abc".index
say: (get 0).to_string
say: [4,5].index 0
say [4,5][1]"#,
        "a\n4\n5\n",
    );
    check(
        r#"role Pick 'c 'k:
    type answer
    our c.pick: 'k -> [out] answer
impl Pick int int:
    type answer = int
    our s.pick i =
        say 0
        i + s
my get = (1).pick
say 9
say: get 2"#,
        "9\n0\n3\n",
    );
}

#[test]
fn every_cast_step_runs_after_its_input_and_on_the_correct_side_of_the_call() {
    check(
        r#"struct box 'a {value:'a}
cast(x: box 'a): 'a = x.value
my make v =
    say v
    box {value:box {value:v}}
my take (n:int) = n + 1
my f (): int = make 4
say: take (make 6)
say: f ()
say: f()
say: (f ()) + 1"#,
        "6\n7\n4\n4\n4\n4\n4\n5\n",
    );
    check(
        r#"struct user_id {raw:int}
cast(x:user_id): int = x.raw
my f (): int = user_id {raw:8}
my k = f ()
say k"#,
        "8\n",
    );
}

#[test]
fn casts_chosen_by_later_uses_execute_in_the_list_elements() {
    check(
        r#"struct user_id {raw:int}
cast(x:int): user_id = user_id {raw:x}
cast(x:user_id): int = x.raw
my make (n:int) =
    say n
    n
my xs = [make 1,make 2]
my alias = xs
say "between"
my ys:list user_id = alias
my zs:list int = [ys[1],ys[0]]
say xs[0].raw
say zs"#,
        "1\n2\nbetween\n1\n[2, 1]\n",
    );
}

#[test]
fn direct_record_constructors_preserve_evaluation_order_and_numeric_views() {
    check(
        r#"struct row {left:int, right:float}
struct tree {a:row,b:row}
my t = tree {a:row {left:{say 1; 4},right:{say 2; 5}},b:row {left:{say 3; 6},right:{say 4; 7}}}
say (t.a.left,t.b.right)
my other = row {right:{say 5; 11},left:{say 6; 7}}
my rest = {right:13,}
my last_row = row {left:9,..rest}
say (other.left,other.right,last_row.right)"#,
        "1\n2\n3\n4\n(4, 7.0)\n5\n6\n(7, 11.0, 13.0)\n",
    );
}

#[test]
fn direct_record_constructors_keep_callback_grants_and_conversions() {
    check(
        r#"act ask:
    our get: () -> int
struct task {key:int, job: () -> [ask] float}
my job () = ask::get()
my f (t:task) = catch t.job():
    ask::get(), k -> {say(k t.key); k (t.key+1)}
say: catch f (task {key:7,job:job}):
    ask::get(), k -> k 3"#,
        "7.0\n8.0\n",
    );
}

#[test]
fn direct_record_constructors_respect_the_function_arity_limit() {
    for n in [1, 64, 65] {
        let fields = (0..n)
            .map(|i| format!("x{i}:int"))
            .collect::<Vec<_>>()
            .join(",");
        let values = (0..n)
            .map(|i| format!("x{i}:base+{i}"))
            .collect::<Vec<_>>()
            .join(",");
        let last = n - 1;
        let src = format!(
            "struct slots {{{fields}}}\nmy make base = slots {{{values}}}\nmy data = make 5\nsay (data.x0,data.x{last})"
        );
        check(&src, &format!("(5, {})\n", 5 + last));
        let reversed = values.split(',').rev().collect::<Vec<_>>().join(",");
        check(
            &src.replace(&values, &reversed),
            &format!("(5, {})\n", 5 + last),
        );
    }
}
