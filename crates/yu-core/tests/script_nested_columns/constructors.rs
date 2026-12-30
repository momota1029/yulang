//! Nominal tests in the list matrix share the length guard, argument
//! layout and the scope of the selected alternative with ordinary arms.
use super::*;
use yu_core::effect::nominal::syntax::Cause;

fn output(source: &str) -> String {
    let mut out = Vec::new();
    compile(source).run(&mut out, 100).unwrap();
    String::from_utf8(out).unwrap()
}

#[test]
fn list_elements_are_matched_as_constructors_at_run_time() {
    let source = r#"my values = ["","1","2"].map: \s -> s.to_int
case values:
    [nil,just a,just b] -> say: (a,b)
    _ -> say 0
case [just 4,just 3,nil]:
    [opt::just a,..middle,opt::nil] -> say: (a,middle)
    _ -> say 1
case [just (just "abc"),just nil,nil]:
    [just (just x),just nil,nil] -> say x
    _ -> say 2"#;
    assert_eq!(output(source), "(1, 2)\n(4, [just 3])\nabc\n");
}

#[test]
fn aliases_bind_the_selected_constructor_as_well_as_its_argument() {
    let source = r#"case [nil,just 7]:
    [nil as x,(just n) as item] -> say: (x,n,item)
    _ -> say 0
case [just 4]:
    [just n as x] -> say: (n,x)
    _ -> say 0"#;
    assert_eq!(output(source), "(nil, 7, just 7)\n(4, just 4)\n");
}

#[test]
fn constructor_partitions_cover_the_same_positions_only() {
    let source = r#"my head xs = case xs:
    [] -> -1
    [nil,..] -> 0
    [just n,..] -> n
my tail xs = case xs:
    [] -> 1
    [..,nil] -> 2
    [..,just true] -> 3
    [..,just false] -> 4
say: (head [],head [nil],head [just 2,nil])
say: (tail [],tail [just true,nil],tail [nil,just false],tail [just true])"#;
    assert_eq!(output(source), "(-1, 0, 2)\n(1, 2, 4, 3)\n");
}

#[test]
fn short_circuiting_guards_do_not_force_missed_payloads_or_retry_a_choice() {
    let source = r#"case [nil,nil]:
    [just x,..] if {say 9; true} -> say x
    _ -> say 0
case [just (1,2)]:
    [just (x,_)] | [just (_,x)] if {say x; x == 2} -> say 9
    _ -> say 0
case [nil,just 7]:
    [just x,nil] | [nil,just x] -> say x
    _ -> say 9"#;
    assert_eq!(output(source), "0\n1\n0\n7\n");
}

#[test]
fn optional_list_patterns_distinguish_empty_present_and_missing() {
    let source = r#"my value xs = case xs:
    [] -> 0
    [nil,..] -> 1
    [just [],..] -> 2
    [just [x,..],..] -> x
say: (value [],value [nil],value [just []],value [just [17]])
say: (value ([] + []),value ([nil] + [nil]))
case [just [1,2],just [],nil]:
    [just [n,..tail],just [],nil] -> say: (n,tail)
    _ -> say 0"#;
    assert_eq!(output(source), "(0, 1, 2, 17)\n(0, 1)\n(1, [2])\n");
}

#[test]
fn no_witness_is_taken_from_a_guard_another_width_or_a_different_position() {
    let lib = Prelude::standard().unwrap();
    for arms in [
        "[] -> 0, [nil,..] -> 1",
        "[] -> 0, [nil,..] -> 1, [just 1,..] -> 2",
        "[] -> 0, [nil,..] -> 1, [just x,..] if true -> x",
        "[] -> 0, [nil,..] -> 1, [..,just x] -> x",
        "[] -> 0, [nil,..] -> 1, [just x,_,..] -> x",
        "[] -> 0, [nil,..] -> 1, [just [],..] -> 2",
    ] {
        let src = format!("our f xs = case xs: {arms}");
        for issue in [
            lib.inspect_script(src.as_str().into()).err(),
            lib.compile_script(src.as_str().into()).err(),
        ] {
            assert_eq!(
                issue.unwrap_or_else(|| panic!("{src}")).cause,
                Cause::NonExhaustiveCase,
                "{src}"
            );
        }
    }
}

#[test]
fn projected_pattern_errors_precede_optimization_of_an_empty_input() {
    let lib = Prelude::standard().unwrap();
    for (pattern, cause) in [
        ("[just x] | [nil]", Cause::AlternativeBindings),
        ("[just x,just x]", Cause::Duplicate("x".into())),
        ("[opt::nil x]", Cause::Arity),
    ] {
        let src = format!("case []: {pattern} -> 1, _ -> 0");
        assert_eq!(
            lib.compile_script(src.as_str().into())
                .err()
                .unwrap_or_else(|| panic!("{src}"))
                .cause,
            cause,
            "{src}"
        );
    }
}

#[test]
fn computed_empty_views_share_one_element_type_after_aliasing() {
    let src = "struct B{x:int}
my f x=[]
my v=f 0
my first:list B=v
my again:list B=v+[B {x:7}]
(first,again)";
    assert_eq!(run(src), ["([], [B { x: 7 }])"]);
    let src = "my f x=[]
my w=f 0
my v=w
my a:list (opt (int,int))=v+[just (7,9)]
my b:list (opt (int,int))=[just (8,10)]+w
my c:list (opt (int,int))=[..v,just (1,2)]
(a,b,c)";
    assert_eq!(
        run(src),
        ["([opt::just (7, 9)], [opt::just (8, 10)], [opt::just (1, 2)])"]
    );
    let lib = Prelude::standard().unwrap();
    for bad in [
        "my f x=[]
my v=f 0
my a:list (opt (int,int))=v+[just (7,9)]
my b:list (opt (int,bool))=[just (8,true)]+v
(a,b)",
        "my f x=[]
my v=f 0
my a:list int=v
my b:list (opt int)=[just 7]+v
(a,b)",
        "struct B{x:int}
struct C{x:int}
my f x=[]
my v=f 0
my first:list B=v
my again:list C=v+[C {x:7}]
(first,again)",
    ] {
        let error = lib.compile_script(bad.into()).err().expect(bad);
        assert!(
            matches!(
                error.cause,
                Cause::InconsistentTypes
                    | Cause::Branch(yu_core::recursive::branch::Error::Inconsistent)
            ),
            "{bad}: {error:?}"
        );
    }
}

#[test]
fn an_empty_branch_preserves_the_constructor_owner_of_the_join() {
    let src = "enum B=red int | blue
my f x=[]
my v=f 0
my a:list B=if true: v else: [B::red 7]
my b:list B=if false: v else: [B::red 7]
(a,b)";
    assert_eq!(run(src), ["([], [B::red 7])"]);
    let bad = "enum B=red int | blue
enum C=red int | blue
my f x=[]
my v=f 0
my a:list B=if true: v else: [B::red 7]
my b:list C=if false: v else: [C::red 7]
(a,b)";
    let error = Prelude::standard()
        .unwrap()
        .compile_script(bad.into())
        .err()
        .expect(bad);
    assert!(
        matches!(
            error.cause,
            Cause::InconsistentTypes
                | Cause::Branch(yu_core::recursive::branch::Error::Inconsistent)
        ),
        "{bad}: {error:?}"
    );
}

#[test]
fn applied_struct_items_keep_their_constructor_and_payload_in_lists() {
    let types = "struct R 'a {n:'a}\nstruct S 'a {n:'a}\nenum A 'a = yes 'a | no";
    for (body, want) in [
        ("my f(xs:list (R int))=xs[0].n\nf [R {n:7}]", "7"),
        (
            "my f():list (R (int,int))=[R {n:(7,1)}]\ncase f(): [r] -> r.n.0, _ -> 0",
            "7",
        ),
        (
            "my xs:list (A (R int))=[A::yes (R {n:7})]\ncase xs[0]: A::yes p -> p.n, _ -> 0",
            "7",
        ),
        (
            "my xs:list (opt (R (list int)))=[just (R {n:[7]})]\ncase xs[0]: just p -> p.n[0], _ -> 0",
            "7",
        ),
    ] {
        assert_eq!(run(&format!("{types}\n{body}")), [want], "{body}");
    }
}

#[test]
fn stored_payload_demands_reach_writes_and_unused_functions() {
    let types = "struct R 'a {n:'a}\nstruct S 'a {n:'a}\nenum A 'a = yes 'a | no";
    let prelude = Prelude::standard().unwrap();
    for body in [
        "my f(xs:list (R int))=7\nmy bad()=f [R {n:true}]\n3",
        "my f():list (opt (R (int,int)))=[just (R {n:(true,2)})]\n3",
        "my $xs:list (R (list int))=[]\n&xs = $xs + [R {n:[true]}]",
        "my $xs:list (A (R int))=[A::yes (R {n:2})]\n&xs[0] = A::yes (S {n:2})",
        "my $xs:array (A (R int))=[A::yes (R {n:2})]\n&xs[0] = A::yes (R {n:true})",
    ] {
        let source = format!("{types}\n{body}\n");
        let err = prelude
            .compile_script(source.into())
            .err()
            .unwrap_or_else(|| panic!("{body}"));
        assert!(
            matches!(err.cause, Cause::InconsistentTypes),
            "{body}: {err:?}"
        );
    }
}

#[test]
fn stored_struct_fields_survive_changes_of_list_representation() {
    let types = "struct R 'a {n:'a}";
    for (body, want) in [
        (
            r"my xs:list (list (R int))=[1,7].map (\i -> [R {n:i}])
xs[1][0].n",
            &["7"][..],
        ),
        (
            r"my xs:list (R (list int))=[1,7].fold []: \a i -> a+[R {n:[i]}]
xs[1].n[0]",
            &["7"],
        ),
        (
            "type row = {x:R int,y:int}
my $w:list row=[]
&w = $w+[{x:R {n:7},y:3}]
$w[0].x.n+$w[0].y",
            &["()", "10"],
        ),
        (
            "my $w=[[R {n:1}]]
for i in 0..<1: &w=$w+[[R {n:i+7}]]
case $w: [_,row] -> row[0].n, _ -> 0",
            &["()", "7"],
        ),
    ] {
        assert_eq!(run(&format!("{types}\n{body}")), want, "{body}");
    }
}

#[test]
fn an_empty_struct_cell_reads_the_current_version_on_each_iteration() {
    let src = "struct R 'a {n:'a}
my $w:list (R int)=[]
for i in 0..<3:
    &w = [.. $w, R {n:i+7}]
my old = $w
&w[0]=R {n:11}
(old[0].n,$w[0].n)";
    assert_eq!(run(src), ["()", "()", "(7, 11)"]);

    let src = "struct R 'a {n:'a}
my $w:list (R int)=[]
for i in 0..<3:
    my n=case $w: [x,..] -> x.n, [] -> 0
    &w = [R {n:n+i+1}]
$w[0].n";
    assert_eq!(run(src), ["()", "6"]);
}

#[test]
fn a_mutual_sequence_result_reopens_the_supplied_element_and_its_extension() {
    let append = r#"struct Q {n:int}
my p i v=q i v
my q i v=if i==0: v else: p (i-1) (v+[Q {n:i}])
p 2 [Q {n:7}]
(p 2 [Q {n:7}])[1].n
(p 2 [])[1].n"#;
    assert_eq!(
        run(append),
        ["[Q { n: 7 }, Q { n: 2 }, Q { n: 1 }]", "2", "1"]
    );
    let replace = r#"my q i v=if i==0: v else: p (i-1) [(i,i+7)]
my p i v=q i v
p 0 [(7,8)]
p 2 [(7,8)]
p 2 []"#;
    assert_eq!(run(replace), ["[(7, 8)]", "[(1, 8)]", "[(1, 8)]"]);
}

#[test]
fn a_mutual_sequence_result_still_respects_the_declared_center() {
    let lib = Prelude::standard().unwrap();
    for body in [
        "my xs:list P=[P {n:7}]\np 2 xs",
        "my xs:list any=[Q {n:7}]\n(p 2 xs)[0].n",
    ] {
        let src = format!(
            "struct Q {{n:int}}\nstruct P {{n:int}}\nmy p i v=q i v\n\
             my q i v=if i==0: v else: p (i-1) (v+[Q {{n:i}}])\n{body}"
        );
        let Err(err) = lib.compile_script(src.clone().into()) else {
            panic!("{src}");
        };
        assert!(
            matches!(
                err.cause,
                Cause::InconsistentTypes
                    | Cause::Branch(yu_core::recursive::branch::Error::Inconsistent)
            ),
            "{src}: {err:?}"
        );
    }
}
