#![cfg(feature = "syntax")]
//! §4b. Check the public types and the VM through the same standard entry.
use yu_core::effect::nominal::syntax::{
    Prelude,
    script::{RunError, Script},
};

fn compile(source: &str) -> Script {
    Prelude::standard()
        .unwrap()
        .compile_script(source.into())
        .unwrap_or_else(|e| panic!("{source}\n{e:?}"))
}

fn roots(source: &str) -> Vec<String> {
    compile(source)
        .run(&mut Vec::new(), 32)
        .unwrap_or_else(|e| panic!("{source}\n{e:?}"))
}

fn rejects(sources: &[&str]) {
    let lib = Prelude::standard().unwrap();
    for &source in sources {
        assert!(lib.compile_script(source.into()).is_err(), "{source}");
    }
}

fn types(source: &str, want: &[(&str, &str)]) {
    let (script, types) = Prelude::standard()
        .unwrap()
        .inspect_script(source.into())
        .unwrap_or_else(|e| panic!("{source}\n{e:?}"));
    let expected: Vec<_> = want
        .iter()
        .map(|(k, v)| (k.to_string(), Some(v.to_string())))
        .collect();
    assert_eq!(types, expected, "{source}");
    let schemes: Vec<_> = script
        .schemes()
        .iter()
        .map(|(n, s)| (n.to_string(), Some(s.to_string())))
        .collect();
    assert_eq!(schemes, expected, "{source}");
}

#[test]
fn writing_an_array_does_not_require_an_array_from_the_caller() {
    for item in ["any", "int"] {
        for kind in ["list", "array"] {
            let setup = format!("my $p:{{v:{kind} {item},n:int}}={{v:[7],n:1,}}");
            for body in [
                "&r.v=[]".to_string(),
                format!("{{my a:array {item}=[]; &r.v=a}}"),
            ] {
                let src = format!("{setup}\nmy clear &r = {body}\nclear &p\n$p");
                assert_eq!(roots(&src), ["()", "{n: 1, v: []}"]);
            }
        }
        let src = format!(
            "my $p:{{v:list {item},n:int}}={{v:[7],n:1,}}
my f &r = {{my a:array {item} = $r.v; &r.v=[]}}
f &p"
        );
        rejects(&[&src]);
    }
}

#[test]
fn an_updater_cannot_store_a_list_view_in_an_array_field() {
    for item in ["int", "any"] {
        for items in ["[]", "[1]"] {
            let src = format!(
                "my $p:{{v:array {item},n:int}}={{v:[7],n:1,}}
my f &r = {{my a:list {item}={items}; &r.v=a}}
f &p
$p"
            );
            rejects(&[&src]);
        }
    }
}

#[test]
fn two_open_positions_and_a_generalized_empty_element() {
    types(
        "our xs=[1,2,3]\nour empty=[]",
        &[("xs", "(array | '_a)(int | '_b)"), ("empty", "array 'a")],
    );
    assert_eq!(
        roots("my xs=[]\nmy a:array int=xs\nmy b:list bool=xs\n(a,b)"),
        ["([], [])"]
    );
    types(
        "our xs=[1,2]\nour v:list float=xs\nour w:array float=xs",
        &[
            ("xs", "array float"),
            ("v", "list float"),
            ("w", "array float"),
        ],
    );
}

#[test]
fn array_fields_keep_their_type_in_value_annotations() {
    let source = r#"type item = int
type bundle = {data:(array (item))}
pub read(p:bundle):bundle=p
my xs:array int=[41,42]
read({data:xs,}).data[1]"#;
    assert_eq!(roots(source), ["42"]);
    types(
        source,
        &[("read", "{data: array int} -> {data: array int}")],
    );

    assert_eq!(
        roots("pub read(p:(array int,int))=(p.0[1],p.1)\nread(([41,42],5))"),
        ["(42, 5)"]
    );
    let optional = r#"pub pass(p:{data?:array int}):{data?:array int}=p
pub pick(p:{data?:array int}) =
    case p:
        {data} -> data[0]
        _ -> 0
(pick(pass({})),pick(pass({data:[41,42],})))"#;
    assert_eq!(roots(optional), ["(0, 41)"]);

    let scoped = r#"type item=bool
mod child:
    type item=int
    type bundle={data:array item}
    pub read(p:bundle)=p.data[1]
my xs:array int=[41,42]
child::read({data:xs,})"#;
    assert_eq!(roots(scoped), ["42"]);
}

#[test]
fn array_fields_use_the_existing_one_way_sequence_conversion() {
    let source = r#"pub list_item(p:{data:list int})=p.data[1]
pub array_item(p:{data:array int})=p.data[1]
my xs:array int=[41,42]
(list_item({data:xs,}),array_item({data:xs,}))"#;
    assert_eq!(roots(source), ["(42, 42)"]);
    rejects(&[
        &source.replace("my xs:array int", "my xs:list int"),
        &source.replace("p:{data:array int}", "p:{data:array float}"),
        &source.replace("p:{data:list int}", "p:{data:list float}"),
        "pub array_item(p:{data:array int})=p.data[1]
array_item({data:[41]+[42],})",
        "act sink:
    our put: {data:array int} -> int
0",
    ]);
}

#[test]
fn concrete_nominal_sequence_arguments_preserve_container_and_element() {
    for (alias, annotation, required_array) in [
        ("", "box (list int)", false),
        ("", "box (array int)", true),
        ("type items=list int\n", "box items", false),
        ("type items=array int\n", "box items", true),
    ] {
        for (kind, value, supplied_array, scalar_matches) in [
            ("list int", "[7]", false, true),
            ("array int", "[7]", true, true),
            ("list float", "[7.0]", false, false),
            ("array float", "[7.0]", true, false),
        ] {
            let prefix = format!("struct box 'a {{v:'a}}\n{alias}my a:{kind}={value}\n");
            for body in [
                format!("our f(x:{annotation})=x.v\nf(box {{v:a}})"),
                format!("my b:{annotation}=box {{v:a}}\nb.v"),
                format!("my b=box {{v:a}} as {annotation}\nb.v"),
                format!("our f():{annotation}=box {{v:a}}\nf().v"),
            ] {
                let source = format!("{prefix}{body}");
                if scalar_matches && (!required_array || supplied_array) {
                    assert_eq!(roots(&source), ["[7]"], "{source}");
                } else {
                    rejects(&[&source]);
                }
            }
        }
    }
    let prefix = r#"struct box 'a {v:'a}
our hide(x:box (array int)):box (list int)=x
our demand(x:array int)=x[0]
my a:array int=[7]
my b=hide(box {v:a})
"#;
    assert_eq!(roots(&format!("{prefix}(b.v,demand(a))")), ["([7], 7)"]);
    rejects(&[
        &format!("{prefix}demand(b.v)"),
        "struct box 'a {v:'a}\nstruct other 'a {v:'a}\nour f(x:box (list int))=x.v\nf(other {v:[7]})",
        "struct box 'a {v:'a}\nour f(x:box (list int))=x.v\nf(box {v:7})",
        "struct box 'a {v:'a}\nour f(x:box (list int))=x.v\nf(box {v:[\"bad\"]})",
    ]);
    assert_eq!(
        roots("struct box 'a {v:'a}\nour f(x:box (list int))=x.v\nf(box {v:[]})"),
        ["[]"]
    );
}

#[test]
fn nested_nominal_sequence_arguments_preserve_each_element_type() {
    for outer in ["list", "array"] {
        for inner in ["list", "array"] {
            for supplied_outer in ["list", "array"] {
                for supplied_inner in ["list", "array"] {
                    let annotation = format!("box ({outer} ({inner} int))");
                    let prefix = format!(
                        "struct box 'a {{v:'a}}\nmy a:{supplied_outer} ({supplied_inner} int)=[[7]]\n"
                    );
                    let accepts =
                        (outer == "list" || supplied_outer == "array") && inner == supplied_inner;
                    for body in [
                        format!("our f(x:{annotation})=x.v\nf(box {{v:a}})"),
                        format!("my b:{annotation}=box {{v:a}}\nb.v"),
                        format!("my b=box {{v:a}} as {annotation}\nb.v"),
                        format!("our f():{annotation}=box {{v:a}}\nf().v"),
                    ] {
                        let source = format!("{prefix}{body}");
                        if accepts {
                            assert_eq!(roots(&source), ["[[7]]"], "{source}");
                        } else {
                            rejects(&[&source]);
                        }
                    }
                }
            }
        }
    }
    let prefix = r#"struct box 'a {v:'a}
our hide(x:box (array (array int))):box (list (array int))=x
our demand(x:array int)=x[0]
our demand_outer(x:array (array int))=x[0][0]
my a:array (array int)=[[7]]
my b=hide(box {v:a})
"#;
    assert_eq!(
        roots(&format!("{prefix}(demand(b.v[0]),demand_outer(a))")),
        ["(7, 7)"]
    );
    rejects(&[
        &format!("{prefix}demand_outer(b.v)"),
        "struct box 'a {v:'a}\nour f(x:box (list (array int)))=x.v\nmy a:list (array float)=[[7.0]]\nf(box {v:a})",
    ]);
    assert_eq!(
        roots(
            "struct box 'a {v:'a}\ntype items=list (array int)\nour f(x:box items)=x.v\nmy a:array (array int)=[[7]]\nf(box {v:a})"
        ),
        ["[[7]]"]
    );
}

#[test]
fn a_returned_record_uses_the_declared_sequence_view() {
    let hide = r#"pub hide(p:{data:array int}):{data:list int}=p
pub demand(p:{data:array int})=p.data[1]
my xs:array int=[41,42]
"#;
    rejects(&[
        &format!("{hide}demand(hide({{data:xs,}}))"),
        "pub hide(p):{data:list int}=p
pub demand(a:array int)=a[1]
demand(hide({data:[41,42],}).data)",
        r#"pub hide(p:{data?:array int}):{data?:list int}=p
pub demand(a:array int)=a[1]
case hide({data:[41,42],}):
    {data} -> demand(data)
    _ -> 0"#,
    ]);
    let hide_open = "pub hide(p):{data:list int}=p";
    for (wrapper, arg) in [
        ("pub wrap(p)=hide(p)", "{data:[41,42],}"),
        (
            "pub wrap(b:bool,p,q)=if b: hide(p) else: hide(q)",
            "true,{data:[41,42],},{data:[5,6],}",
        ),
    ] {
        rejects(&[&format!(
            "{hide_open}\n{wrapper}\npub demand(a:array int)=a[1]\ndemand(wrap({arg}).data)"
        )]);
    }
    rejects(&[r#"pub hide(p):{child:{data:list int}}=p
pub wrap(p)=hide(p).child
pub demand(a:array int)=a[1]
demand(wrap({child:{data:[41,42],},}).data)"#]);
    assert_eq!(
        roots(&format!(
            "{hide}pub read(p:{{data:list int}})=p.data[1]\n(read(hide({{data:xs,}})),demand({{data:xs,}}))"
        )),
        ["(42, 42)"]
    );
}

#[test]
fn mixed_record_branches_preserve_a_checked_list_view() {
    let join = r#"pub hide(p):{data:(list int)}=p
pub wrap(b:bool,p,q)=if b: hide(p) else: q
pub array_item(a:array int)=a[1]
my xs:array int=[41,42]
my ys:array int=[5,6]
"#;
    rejects(&[&format!(
        "{join}array_item(wrap(true,{{data:xs,}},{{data:ys,}}).data)"
    )]);
    assert_eq!(
        roots(&format!(
            "{join}my left=wrap(true,{{data:xs,}},{{data:ys,}})\nmy right=wrap(false,{{data:xs,}},{{data:ys,}})\n(left.data[1],right.data[1],array_item(xs),array_item(ys))"
        )),
        ["(42, 6, 42, 6)"]
    );
    assert_eq!(
        roots(
            r#"pub hide(p):{data?:list int}=p
pub wrap(b:bool,p,q)=if b: hide(p) else: q
pub read(p)=case p:
    {data} -> data[0]
    _ -> 0
(read(wrap(true,{},{})),read(wrap(true,{data:[41,42],},{})))"#
        ),
        ["(0, 41)"]
    );
}

#[test]
fn a_forwarded_view_keeps_its_optional_sequence_field() {
    for head in ["list", "array"] {
        let source = format!(
            r#"pub pass(p:{{data?:{head} int}}):{{data?:{head} int}}=p
pub wrap(p:{{data?:{head} int}})=pass(p)
pub pick(p:{{data?:{head} int}}) =
    case p:
        {{data}} -> data[0]
        _ -> 0
(pick(wrap({{}})),pick(wrap({{data:[41,42],}})))"#
        );
        let record = format!("{{data?: {head} int}}");
        let wrapped = format!("{record} -> {record}");
        let picked = format!("{record} -> int");
        types(
            &source,
            &[("pass", &wrapped), ("wrap", &wrapped), ("pick", &picked)],
        );
        assert_eq!(roots(&source), ["(0, 41)"]);
    }
}

#[test]
fn append_forgets_the_array_interface_but_preserves_its_inputs() {
    types(
        "our f (xs:array int)=xs+[1]\nour h (xs:list int)=xs[0]",
        &[("f", "array int -> list int"), ("h", "list int -> int")],
    );
    assert_eq!(
        roots(
            "my xs=[1,2]\nmy ys:list int=xs\nmy zs:array int=[..(ys+[3]),4]\n(xs[0],zs[2],zs[3])"
        ),
        ["(1, 3, 4)"]
    );
    rejects(&[
        "our x:array int=[1]+[2]",
        "my x:list int=[1]\nmy y:array int=x\ny",
        "our f(x:array int)=x\nour g(x:list int)=f x",
        "our xs:array int=[1]\nour ys:list float=xs",
        "our a=if true: [1] else: [2]+[3]\nour b:array int=a",
    ]);
}

#[test]
fn numeric_operators_use_their_ordered_operands() {
    let src = "my x=vec [1,2,3]\nmy y=vec [4,5,6]\nmy a=mat [[1,2,3],[4,5,6]]\nmy b=mat [[1,2],[3,4],[5,6]]\nx+y\ny-x\ndot x y\na*b\na*x\na+a\na-a";
    assert_eq!(
        roots(src),
        [
            "vec [5, 7, 9]",
            "vec [3, 3, 3]",
            "32",
            "mat [[22, 28], [49, 64]]",
            "vec [14, 32]",
            "mat [[2, 4, 6], [8, 10, 12]]",
            "mat [[0, 0, 0], [0, 0, 0]]"
        ]
    );
    types(
        "our apply (a:mat int) (x:vec int)=a*x\nour x=vec [1]\nour y=dot x x",
        &[
            ("apply", "mat int -> vec int -> vec int"),
            ("x", "vec int"),
            ("y", "int"),
        ],
    );
    assert_eq!(
        roots("my f (x:list int)=vec x\nmy g=dot (f ([1]+[2]))\ng (vec [2,3])"),
        ["8"]
    );
}

#[test]
fn common_numeric_representation_is_selected_before_execution() {
    assert_eq!(
        roots("my v=vec [1,2]\nmy w=vec [1.0,2.0]\nv+w\nv\ndot v w"),
        ["vec [2.0, 4.0]", "vec [1.0, 2.0]", "5.0"]
    );
    assert_eq!(
        roots("vec [1,2.0]\ndot (vec [1/2,2/3]) (vec [1/3,1/2])"),
        ["vec [1.0, 2.0]", "1/2"]
    );
    rejects(&[
        "my a:vec int=vec [1]\nmy b:vec float=vec [1.0]\na+b",
        "our v:vec int=vec [1]\nour w=v+vec [1.0]",
        "vec [true]",
        "mat [[1, false]]",
        "mat [1,2]",
        "our f (x:vec bool)=x",
        "our f (x:list bool)=vec x",
    ]);
}

#[test]
fn empty_shapes_and_typed_zero() {
    assert_eq!(
        roots(
            "mat []\nmat [[],[]]\nvec []\ndot (vec []) (vec [])\n(mat [[],[]])*(vec [])\n(mat [[],[]])*(mat [])"
        ),
        [
            "mat []",
            "mat [[], []]",
            "vec []",
            "0",
            "vec [0, 0]",
            "mat [[], []]"
        ]
    );
    assert_eq!(
        roots("my a:vec float=vec []\nmy b:vec rat=vec []\ndot a a\ndot b b"),
        ["0.0", "0/1"]
    );
    types(
        "our z=dot (vec []) (vec [])\nour x=(mat [[],[]])*(vec [])",
        &[("z", "int"), ("x", "vec int")],
    );
}

#[test]
fn dimensions_abort_in_the_vm() {
    for (source, message) in [
        ("mat [[1],[2,3]]", "matrix rows have different lengths"),
        ("(vec [1])+(vec [1,2])", "incompatible dimensions"),
        ("(mat [[1,2]])-(mat [[1],[2]])", "incompatible dimensions"),
        ("dot (vec []) (vec [1])", "incompatible dimensions"),
        ("(mat [[1]])*(mat [[1],[2]])", "incompatible dimensions"),
        ("(mat [])*(vec [1])", "incompatible dimensions"),
        ("(mat [[],[]])+(mat [])", "incompatible dimensions"),
    ] {
        let result = compile(source).run(&mut Vec::new(), 32);
        assert!(
            matches!(&result,Err(RunError::Abort(s)) if s.as_ref()==message),
            "{source} {result:?}"
        );
    }
}

#[test]
fn constructors_can_be_shadowed_and_math_is_separate_from_sequences() {
    assert_eq!(
        roots("my vec x=x\nmy mat x=x\nmy dot x=x\ndot (vec (mat [1]))"),
        ["[1]"]
    );
    rejects(&[
        "our f (x:array int)=x\nf (vec [1])",
        "our f (x:vec int)=x\nf [1]",
        "our bad:list int=vec [1]",
        "our bad:vec int=[1]",
        "our f (x:vec int)=x*x",
        "(vec [1]) + [1]",
        "(mat [[1]]) + (vec [1])",
        "(vec [1]) * (mat [[1]])",
    ]);
}

#[test]
fn an_any_cell_keeps_its_declared_array_head_across_reads() {
    assert_eq!(
        roots(
            "our take (a:array any)=a[1]
our read (p:list any)=p[0]
my $xs:array any=[7,(8,9)]
(read $xs,take $xs)
&xs[1]=true
take $xs"
        ),
        ["(7, (8, 9))", "()", "true"]
    );
    assert_eq!(
        roots(
            "type bag = array any
our take (p:array any)=p[0]
my $xs:bag=[]
&xs=[(1,2),true]
take $xs"
        ),
        ["()", "(1, 2)"]
    );
    rejects(&[
        "our take (a:array any)=a[1]\nmy $xs:list any=[7,(8,9)]\ntake $xs",
        "our take (a:array int)=a[0]\nmy $xs:array any=[7,8]\ntake $xs",
        "our take (a:array any)=a[0]\nmy $xs:array int=[7,8]\ntake $xs",
        "our take (a:list any)=a[0]\nmy $xs:array int=[7,8]\ntake $xs",
    ]);
}

#[test]
fn copied_cells_keep_the_element_type_and_the_array_lower_bound() {
    for (item, values, replacement, expected) in [
        ("int", "[7,8]", "9", "9"),
        ("any", "[7,(8,9)]", "true", "true"),
        ("(any,int)", "[(7,8),(false,9)]", "((1,2),3)", "((1, 2), 3)"),
        ("(list any)", "[[7],[(8,9)]]", "[false]", "[false]"),
    ] {
        let setup = format!(
            "our take (q:array {item})=q[0]
my $a:array {item}={values}
my $xs = $a"
        );
        let store = format!(
            "{setup}
my v:list {item} = $xs
my put &p = &p[0]={replacement}
put &xs
my $ys = $xs
take $ys"
        );
        assert_eq!(roots(&store), ["()", expected]);
        let append = "&xs=$xs+$xs";
        assert_eq!(
            roots(&format!("{setup}\n{append}\nbuiltin::length $xs")),
            ["()", "4"]
        );
        rejects(&[
            &format!("{setup}\n{append}\ntake $xs"),
            &format!("{setup}\ntake $xs\n{append}"),
            &format!("{setup}\nmy $ys = $xs\n{append}\ntake $ys"),
            &format!("{setup}\nmy put &p = &p=$p+$p\nput &xs\ntake $xs"),
        ]);
    }
    rejects(&[
        "our take (a:list any)=a[0]\nmy a:list int=[7]\nmy $p=a\ntake $p",
        "our take (a:list int)=a[0]\nmy a:list any=[7]\nmy $p=a\ntake $p",
        "our take (a:array any)=a[0]\nmy a:list any=[7]\nmy $p=a\ntake $p",
    ]);
}

#[test]
fn spreading_a_packet_list_builds_a_fresh_array() {
    assert_eq!(
        roots(
            "our take (q:array any)=q[1]
my $a:list any=[7,(8,9)]
my $xs = [..($a)]
&a=$a+$a
take $xs
builtin::length $xs"
        ),
        ["()", "(8, 9)", "2"]
    );
}

#[test]
fn copying_optional_items_keeps_the_presence_flags_and_the_declared_width() {
    for kind in ["array", "list"] {
        let setup = format!(
            "my $a:{kind} {{x?:any}}=[{{x:7,}},{{}}]
my $xs = $a
my $ys = $xs"
        );
        for read in [r"$ys.map: \x -> x", r"$ys.fold []: \a x -> a+[x]"] {
            assert_eq!(roots(&format!("{setup}\n{read}")), ["[{x: 7}, {}]"]);
        }
        rejects(&[
            &format!("{setup}\nmy w:list {{x:any}} = $ys"),
            &format!("{setup}\nmy w:list {{x?:any,y?:int}} = $ys"),
            &format!("{setup}\nmy v = $ys\nmy w:list {{x?:any,y?:int}} = v"),
        ]);
    }
}

#[test]
fn demands_on_a_mutable_array_check_every_write() {
    assert_eq!(
        roots("my f(x:array int)=x\nmy $xs=[1,2]\n&xs[0]=3\nf $xs"),
        ["()", "[3, 2]"]
    );
    assert_eq!(roots("my $xs=[1,2]\n&xs=$xs+[3]\n$xs"), ["()", "[1, 2, 3]"]);
    rejects(&[
        "my $xs:array int=[1]\n&xs=[1]+[3]\n$xs",
        "my f(x:array int)=x\nmy $xs=[1,2]\n&xs=$xs+[3]\nf $xs",
        "my f(x:array int)=x\nmy a:list int=[1]\nmy $b=a\nf $b",
        "my f(x:vec int)=x\nmy $xs=[1]\nf $xs",
    ]);
}

#[test]
fn a_literal_in_one_arm_does_not_narrow_an_open_list_parameter() {
    let src = "our f x = if true: x else: [1]\nmy xs:list int=[2]\nf xs";
    types(src, &[("f", "list ('a | int) -> list ('a | int)")]);
    assert_eq!(roots(src), ["[2]"]);
}

#[test]
fn reopening_a_product_preserves_order_and_repeated_arguments() {
    assert_eq!(
        roots(
            "my reverse x a=a*x\nmy square a=a*a\nmy a=mat [[1,2],[3,4]]\nreverse (vec [1,2]) a\nsquare a"
        ),
        ["vec [5, 11]", "mat [[7, 10], [15, 22]]"]
    );
    rejects(&["my times a b=a*b\ntimes (vec [2]) (mat [[3]])"]);
}

#[test]
fn branch_and_reference_transfers_preserve_dense_shape_and_element_type() {
    assert_eq!(
        roots("my m=if true: mat [[1,2]] else: mat [[2],[3]]\nm*vec [1,2]"),
        ["vec [5]"]
    );
    assert_eq!(roots("my $v=vec [1]\nmy w=vec [1.0]\n$v+w"), ["vec [2.0]"]);
    assert_eq!(
        roots("my $v=vec [1,2]\n&v=$v + vec [2,3]\n$v"),
        ["()", "vec [3, 5]"]
    );
}

#[test]
fn nested_index_writes_retain_the_receivers_constructor_across_calls() {
    for kind in ["list", "array"] {
        let src = format!(
            "my $p:{{v:array ({kind} int),n:int}}={{v:[[1,2]],n:3,}}
my put &r x = &r.v[0][1]=x
my relay &r x = put &r x
relay &p 7
$p.v"
        );
        assert_eq!(roots(&src), ["()", "[[1, 7]]"]);
        rejects(&[&src.replace("&p 7", "&p false")]);
    }

    let src = "use std::list::*
my take(a:array int)=a
my put &r = {&r[0][0]=5; $r[0]}
my relay &r = put &r
my $p:list (array int)=[[1,2]]
take (relay &p)";
    assert_eq!(roots(src), ["[5, 2]"]);
    rejects(&[&src.replace("list (array int)", "list (list int)")]);
}

#[test]
fn a_read_only_list_view_does_not_constrain_the_original_row() {
    let src = "use std::list::*
my view(xs:list int)=xs
my row(xs:array int)=xs
my use_row &r = {&r[0][0]=3; view $r[0]}
my $p:list (array int)=[[1,2]]
use_row &p
row $p[0]";
    assert_eq!(roots(src), ["[3, 2]", "[3, 2]"]);
    rejects(&[&src.replace("use_row &p\nrow $p[0]", "row (use_row &p)")]);
}

#[test]
fn whole_rows_flow_only_from_array_to_list_after_indexing() {
    for (write, expected) in [
        ("&a[0][1]=1", "[[8, 2]]"),
        ("&b[0][1]=1", "[[8, 1]]"),
        ("&a[0][1]=1; &b[0][1]=1", "[[8, 1]]"),
    ] {
        let src = format!(
            "use std::list::*
my $p:list (list int)=[[1,2]]
my $q:list (array int)=[[8,2]]
my put &a &b = {{{write}; &a[0] = $b[0]}}
my relay &a &b = put &a &b
relay &p &q
$p"
        );
        assert_eq!(roots(&src), ["()", expected], "{src}");
        rejects(&[&src.replace("relay &p &q", "relay &q &p")]);
    }

    let src = "my xs:list int=[6,7]
my $p:{v:list (array int)}={v:[[1,2]],}
my put &r x = {&r.v[0][1]=3; &r.v[0]=x}
put &p xs";
    rejects(&[
        src,
        "my xs:list int=[1]\nmy $p:list (array int)=[[2]]\n&p[0]=xs",
    ]);
    assert_eq!(roots(&src.replace("xs:list", "xs:array")), ["()"]);
}

#[test]
fn matrix_reads_array_rows_without_a_nested_covariant_cast() {
    let src = "our f (xs:array (array int))=mat xs\nf [[1,2],[3,4]]";
    types(src, &[("f", "array (array int) -> mat int")]);
    assert_eq!(roots(src), ["mat [[1, 2], [3, 4]]"]);
    rejects(&["our a:array (array int)=[[1,2],[3,4]]\nour b:list (list int)=a"]);
}

#[test]
fn matrix_product_can_be_constrained_by_the_right_operand_or_result() {
    assert_eq!(roots("my f a=a*(vec [1,2])\nf (mat [[3,4]])"), ["vec [11]"]);
    types(
        "our f (a:mat int) x:vec int=a*x",
        &[("f", "mat int -> vec int -> vec int")],
    );
}

#[test]
fn orthogonal_regression_fits_the_planned_sixteen_rows_exactly() {
    let script = compile(include_str!(
        "../../../examples/14_orthogonal_regression.yu"
    ));
    let mut output = Vec::new();
    script.run(&mut output, 32).unwrap();
    assert_eq!(output, b"vec [2/1, 3/1, -1/1]\n1/1\n");
}

#[test]
fn grouped_moments_carry_the_same_state_across_row_boundaries() {
    let source = include_str!("../../../examples/15_grouped_moments.yu");
    let check = r#"
my (a, b) = add_rows (empty, empty) (first + second + third)
say (finish a)
say (finish b)
my (c, d) = add_rows (add_rows after_first []) (second + third)
say (finish c)
say (finish d)
"#;
    let mut output = Vec::new();
    compile(&format!("{source}{check}"))
        .run(&mut output, 32)
        .unwrap();
    let text = String::from_utf8(output).unwrap();
    let rows = text.lines().collect::<Vec<_>>();
    assert_eq!(rows.len(), 6);
    assert_eq!(rows[..2], rows[2..4]);
    assert_eq!(rows[..2], rows[4..]);
    assert_eq!(rows[0], "(8, -8.0, -1.0, 2.0)");
    let stats = rows[1]
        .strip_prefix("(8, 40.0, ")
        .unwrap()
        .strip_suffix(')')
        .unwrap();
    let (mean, variance) = stats.split_once(", ").unwrap();
    assert!((mean.parse::<f64>().unwrap() - 5.0).abs() <= 1e-15);
    assert!((variance.parse::<f64>().unwrap() - 2.0).abs() <= 1e-15);
}

#[test]
fn aliases_share_both_literal_names_but_separate_literals_do_not() {
    const OPEN: &str = "(array | '_a)(int | '_b)";
    types(
        "our a=[1]\nour b=a\nour pair=(a,b)",
        &[
            ("a", OPEN),
            ("b", OPEN),
            (
                "pair",
                "((array | '_a)(int | '_b), (array | '_a)(int | '_b))",
            ),
        ],
    );
    types(
        "our a=[1]\nour b=[1]\nour pair=(a,b)",
        &[
            ("a", OPEN),
            ("b", OPEN),
            (
                "pair",
                "((array | '_a)(int | '_b), (array | '_c)(int | '_d))",
            ),
        ],
    );
    types(
        "our a=[1]\nour pair=(a,a)\nour x:list float=a",
        &[
            ("a", "array float"),
            ("pair", "(array float, array float)"),
            ("x", "list float"),
        ],
    );
}

#[test]
fn a_stored_function_joins_heads_independently_of_use_order() {
    let lib = Prelude::standard().unwrap();
    for (x, y) in [("[1]", "([1]+[2])"), ("([1]+[2])", "[1]")] {
        let source = format!("my id x=x\nour p=id id\nour a ()=p {x}\nour b ()=p {y}");
        let (_, public) = lib.inspect_script(source.into()).unwrap();
        assert_eq!(
            public[0].1.as_deref(),
            Some("list ('_a | int) -> list ('_a | int)")
        );
    }
    rejects(&[
        "my id x=x\nour p=id id\nour a ()=p (vec [1])\nour b ()=p [2]",
        "my id x=x\nour p=id id\nour a ()=p [1]\nour b ()=p (vec [2])",
        "my id x=x\nour p=id id\nour a ()=p (vec [1])\nour b ()=p (mat [[2]])",
    ]);
}

#[test]
fn binary64_columns_keep_views_and_writes_separate() {
    assert_eq!(
        roots("my xs:array float=[1,2]\nmy $ys=xs\n&ys[1]=5.0\n(xs,$ys)"),
        ["()", "([1.0, 2.0], [1.0, 5.0])"]
    );
    let src = "my a:array float=[1,2,3]\nmy b:array float=[..a,4.0]\n(a[1],b[3],b)";
    assert_eq!(roots(src), ["(2.0, 4.0, [1.0, 2.0, 3.0, 4.0])"]);
    assert_eq!(
        roots("my xs:array float=[1.5,2.5]\nxs.map(\\x -> x+x)"),
        ["[3.0, 5.0]"]
    );
    let result = compile("my a:array float=[1,2]\na[3]").run(&mut Vec::new(), 32);
    assert!(
        matches!(result, Err(RunError::Abort(s)) if &*s == "index 3 out of bounds for length 2")
    );
}

#[test]
fn binary64_products_retain_shapes_and_left_to_right_sums() {
    let rows = "my xs=[1.0,2.0,3.0]\nmy ys=[4.0,5.0,6.0]\nmy rows=[xs,ys]\nrows[1]\nmat rows";
    assert_eq!(
        roots(rows),
        ["[4.0, 5.0, 6.0]", "mat [[1.0, 2.0, 3.0], [4.0, 5.0, 6.0]]"]
    );
    let arithmetic =
        "my a:mat float=mat [[1,2],[3,4]]\nmy b:vec float=vec [2,3]\na*b\ndot (a*b) b\na*a";
    assert_eq!(
        roots(arithmetic),
        ["vec [8.0, 18.0]", "70.0", "mat [[7.0, 10.0], [15.0, 22.0]]"]
    );
    assert_eq!(
        roots("my a:mat float=mat [[],[]]\nmy b:vec float=vec []\na*b\ndot b b"),
        ["vec [0.0, 0.0]", "0.0"]
    );
    assert_eq!(
        roots("dot (vec [1e20,-1e20,1.0]) (vec [1.0,1.0,1.0])"),
        ["1.0"]
    );
    assert_eq!(
        roots("vec [-0.0,0.5] - vec [0.0,1.0]"),
        ["vec [-0.0, -0.5]"]
    );
}

#[test]
fn wide_updates_preserve_the_old_column_and_both_sums() {
    let src = r#"my xs = [..(0..<33)]
my $ys = xs
&ys[16] = 9223372036854775808
my total (ns: list int) = ns.fold 0 (\s x -> s+x)
(xs[16], $ys[16], total xs, total $ys)
&ys[16] = -1
(xs[16], $ys[16], total $ys)"#;
    assert_eq!(
        roots(src),
        [
            "()",
            "(16, 9223372036854775808, 528, 9223372036854776320)",
            "()",
            "(16, -1, 511)"
        ]
    );
}

#[test]
fn packed_updates_check_negative_past_end_and_wide_indices() {
    for index in ["-1", "33", "9223372036854775808"] {
        let src = format!("my $xs=[..(0..<33)]\n&xs[{index}]=2");
        let result = compile(&src).run(&mut Vec::new(), 32);
        assert!(
            matches!(result, Err(RunError::Abort(msg)) if msg.as_ref() ==
            format!("index {index} out of bounds for length 33"))
        );
    }
}

#[test]
fn qr_update_accepts_only_nested_float_lists() {
    types(
        "our update = qr_update\nour add = qr_update [[3,6]]\nour r = add [[4,8]]",
        &[
            (
                "update",
                "list (list float) -> list (list float) -> list (list float)",
            ),
            ("add", "list (list float) -> list (list float)"),
            ("r", "list (list float)"),
        ],
    );
    rejects(&[
        "my r:list (list int)=[[1]]\nqr_update r []",
        "my r:list (list int)=[[1]]\nqr_update [] r",
        "my r:array (array float)=[[1.0]]\nqr_update r []",
        "qr_update (mat [[1.0]]) []",
        "qr_update [] [vec [1.0]]",
        "qr_update [[true]] []",
        "qr_update [[1.0]] [1.0]",
        "our r:array (list float)=qr_update [] []",
    ]);
}

#[test]
fn qr_update_preserves_the_state_and_all_response_columns() {
    assert_eq!(
        roots(
            r#"
my r = [[3,6,-3]]
my add = qr_update r
my rows = [[4,8,-4]]
add rows
add []
r
qr_update [] []
qr_update [[1,2],[9,4]] []
qr_update [[0]] [[-3],[4]]
"#
        ),
        [
            "[[5.0, 10.0, -5.0]]",
            "[[3.0, 6.0, -3.0]]",
            "[[3.0, 6.0, -3.0]]",
            "[]",
            "[[1.0, 2.0], [0.0, 4.0]]",
            "[[5.0]]",
        ]
    );
}

#[test]
fn qr_update_checks_both_shapes_even_with_no_extra_rows() {
    for source in [
        "qr_update [] [[]]",
        "qr_update [] [[1]]",
        "qr_update [[]] []",
        "qr_update [[1],[2]] []",
        "qr_update [[1,2],[3]] []",
        "qr_update [[1,2]] [[1]]",
        "qr_update [[1,2]] [[1,2],[3]]",
    ] {
        let result = compile(source).run(&mut Vec::new(), 32);
        assert!(
            matches!(&result,Err(RunError::Abort(s)) if s.as_ref()=="incompatible QR dimensions"),
            "{source} {result:?}"
        );
    }
}
