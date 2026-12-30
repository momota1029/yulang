//! §4.4. A child may refer to its parent's parameters in any order
//! while retaining the bounds on its other arguments.
use super::*;

fn output(source: &str, want: &str) {
    let (script, program) = Prelude::standard()
        .unwrap()
        .compile_cps_at(source.into(), None)
        .unwrap_or_else(|e| panic!("{source}\n{e:?}"));
    let mut bytes = Vec::new();
    script.run(&mut bytes, 512).unwrap();
    assert_eq!(bytes, want.as_bytes(), "{source}");
    assert_eq!(program.run(512).unwrap(), bytes, "{source}");
    assert_eq!(program.observe(512).unwrap().0, bytes, "{source}");
}

const CHILD: &str = "struct Child 'a 'b {x:'a,y:'b}";

#[test]
fn a_fixed_column_and_a_parent_parameter_survive_projection() {
    for child in ["Child 'a int", "((Child 'a int))", "Item 'a", "(Item 'a)"] {
        let src = format!(
            "{CHILD}
type Item 't = Child 't int
struct State 'a {{child:{child}, value:'a}}
our wrap v = State {{child:Child {{x:v,y:10}},value:v}}
our pick(s:State 'a) = (s.child.x,s.child.y,s.value)
our fixed(s:State 'a) = s.child.y"
        );
        check(
            &src,
            &[
                ("wrap", "'a -> State 'a"),
                ("pick", "State 'a -> ('a, int, 'a)"),
                ("fixed", "State any -> int"),
            ],
        );
        output(
            &format!("{src}\nsay: pick (wrap 5)\nsay: pick (wrap \"s\")"),
            "(5, 10, 5)\n(s, 10, s)\n",
        );
    }
}

#[test]
fn repeated_and_permuted_slots_share_their_own_parent_variable() {
    let src = "struct Child 'a 'b 'c 'd {x:'a,y:'b,z:'c,w:'d}
struct State 'a 'b {child:Child 'b int 'a 'b, value:'a}
our wrap v w = State {child:Child {x:w,y:10,z:v,w:w},value:v}
our pick(s:State 'a 'b) = (s.child.x,s.child.y,s.child.z,s.child.w,s.value)
say: pick (wrap 5 \"abc\")";
    check(
        src,
        &[
            ("wrap", "'a -> 'b -> State('a, 'b)"),
            ("pick", "State('a, 'b) -> ('b, int, 'a, 'b, 'a)"),
        ],
    );
    output(src, "(abc, 10, 5, abc, 5)\n");
}

#[test]
fn fixed_numeric_targets_survive_alias_expansion_and_repeated_calls() {
    let source = "struct Child 'a 'b 'c {x:'a,y:'b,z:'c}
type Item 't = Child float 't float
struct State 'a {child:Item 'a,value:'a}
our wrap v = State {child:Child {x:7,y:v,z:12},value:v}
my q = wrap 4
my r = wrap \"r\"
say: (q.child.x,q.child.y,q.child.z)
say: (r.child.x,r.child.y,r.child.z)";
    check(source, &[("wrap", "'a -> State 'a")]);
    output(source, "(7.0, 4, 12.0)\n(7.0, r, 12.0)\n");
}

#[test]
fn signature_inputs_results_and_local_holes_have_distinct_scopes() {
    for ty in ["Child 't float", "Item 't"] {
        let src = format!(
            "{CHILD}
type Item 'x = Child 'x float
our get(p:{ty}) = (p.x,p.y)
our make(x:'t):{ty} = Child {{x:x,y:1}}
my local:Child _ float = Child {{x:3,y:10}}
say: get (Child {{x:\"s\",y:1}})
say: (make 2).y
say: (local.x,local.y)"
        );
        check(
            &src,
            &[
                ("get", "Child('a, float) -> ('a, float)"),
                ("make", "'a -> Child('a, float)"),
            ],
        );
        output(&src, "(s, 1.0)\n1.0\n(3, 10.0)\n");
    }
}

#[test]
fn dormant_functions_check_nominal_identity_fixed_bounds_and_rigid_parameters() {
    let lib = Prelude::standard().unwrap();
    for body in [
        "our wrap v = State {child:Child {x:v,y:\"wrong\"},value:v}",
        "our wrap v = State {child:Twin {x:v,y:10},value:v}",
        "our make(x:'t):Child 't int = Child {x:x,y:false}",
        "our make(x:'t): [] Child 't int = Child {x:x,y:false}",
        "struct Group 'a {p:((Child 'a int))}\nour bad v = Group {p:Child {x:v,y:false}}",
        "struct Group 'a {p:(Item 'a)}\nour bad v = Group {p:Child {x:v,y:false}}",
        "our get(p:Child 't int): 't = p.y",
        "our get(p:Item 't) = p.x\nmy bad() = get (Child {x:4,y:false})",
        "struct Box 't {child:Child 't (list int)}\nour wrap v = Box {child:Child {x:v,y:[\"x\"]}}",
    ] {
        let src = format!(
            "{CHILD}
type Item 't = Child 't int
struct Twin 'a 'b {{x:'a,y:'b}}
struct State 'a {{child:Child 'a int, value:'a}}
{body}
say 1"
        );
        let issue = lib.compile_script(src.clone().into()).err().expect(&src);
        assert_eq!(issue.cause, Cause::InconsistentTypes, "{src}");
        assert_eq!(
            lib.inspect_script(src.clone().into()).err().expect(&src),
            issue,
            "{src}"
        );
    }
}

#[test]
fn a_result_row_checks_effects_separately_from_the_fixed_value_slot() {
    for ty in ["Child 'a float", "Item 'a", "(Item 'a)"] {
        let src = format!(
            "act ask:
    our get: () -> int
{CHILD}
type Item 't = Child 't float
our make(v:'a): [ask] {ty} = Child {{x:v,y:ask::get()}}
say: catch (make 1).y:
    ask::get(), k -> k 7"
        );
        check(&src, &[("make", "'a -> [ask] Child('a, float)")]);
        output(&src, "7.0\n");
        let forbidden = src.replace("[ask]", "[]");
        let issue = Prelude::standard()
            .unwrap()
            .compile_script(forbidden.clone().into())
            .err()
            .expect(&forbidden);
        assert_eq!(issue.cause, Cause::InconsistentTypes, "{forbidden}");
        assert_eq!(&forbidden[issue.range], "[]");
    }
}

#[test]
fn map_stores_nested_owners_for_later_projections_and_folds() {
    let declarations = "struct Child 'a 'b {x:'a,y:'b}
type Item 't = Child 't float
struct State 'a {child:Item 'a,value:'a}
our wrap v = State {child:Child {x:v,y:10},value:v}";
    let src = format!(
        r#"{declarations}
my xs = ["aa","bb"].map wrap
say: xs.map (\s -> s.child.x)
say: xs.fold 0.0 (\total s -> total+s.child.y)"#
    );
    check(&src, &[("wrap", "'a -> State 'a")]);
    output(&src, "[aa, bb]\n20.0\n");
    let wrapped = format!(
        r#"{declarations}
my options = ["aa","bb"].map (\s -> just (wrap s))
say: case options[1]:
    just s -> s.child.x
    nil -> "missing""#
    );
    output(&wrapped, "bb\n");
}

#[test]
fn stored_children_follow_declaration_order_and_keep_old_array_snapshots() {
    let src = r#"struct Point {u:int,v:int}
struct Outer 't {label:'t,p:Point}
my points = [1,2,3].map: \k -> Outer {p:Point {v:k+4,u:k},label:k+8}
say: points.map (\q -> (q.label,q.p.u,q.p.v))"#;
    output(src, "[(9, 1, 5), (10, 2, 6), (11, 3, 7)]\n");

    let src = r#"struct Child 'a 'b {x:'a,y:'b}
struct State 'a {child:Child 'a int,value:'a}
my wrap v = State {child:Child {x:v,y:10},value:v}
my $xs = [1,2,3].map wrap
my start = $xs
&xs[1] = wrap 17
say: (start[1].child.x,($xs)[1].child.x,($xs)[0].child.y)"#;
    output(src, "(2, 17, 10)\n");
}
