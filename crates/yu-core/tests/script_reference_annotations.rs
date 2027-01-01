#![cfg(feature = "syntax")]
//! §4.2, §4.6. A user-defined run must respect the declared callback type.
use yu_core::effect::nominal::syntax::{Cause, Prelude};

#[path = "script_reference_annotations/sequences.rs"]
mod sequences;

#[test]
fn an_any_location_keeps_reads_opaque_and_writes_independent_of_the_initial_shape() {
    let lib = Prelude::standard().unwrap();
    let run = |src: &str| {
        lib.compile_script(src.into())
            .unwrap_or_else(|e| panic!("{src}: {e:?}"))
            .run(&mut Vec::new(), 256)
            .unwrap()
    };

    let src = "type hidden=any
my $x:hidden=7
my old = $x
my $y = $x
my &alias = &x
&alias = (1,true)
&y = [7,8]
old
$x
$y
&x = false
$x";
    assert_eq!(
        run(src),
        ["()", "()", "7", "(1, true)", "[7, 8]", "()", "false"]
    );

    let src = "my $x:any=7
my old = $x
for i in 0..2: &x=[$x]
old
$x";
    assert_eq!(run(src), ["()", "7", "[[[7]]]"]);
    assert_eq!(
        run("my $x:any=7\nfor i in 0..2: &x=($x,i)\n$x"),
        ["()", "(((7, 0), 1), 2)"]
    );
    assert_eq!(run("type any=int\nmy $x:any=7\n&x=2\n$x+1"), ["()", "3"]);

    for src in [
        "my $x:any=7\n&x=3\n$x+1",
        "my $x:any=7\nmy $y = $x\n$y+1",
        "my $x:any=7\nmy $n:int=0\n&n = $x",
        "my $x:any=7\n&x += 1",
        "my $x:any=[1,2]\n&x[0]=7",
        "my $x:any=(1,2)\n$x.0",
    ] {
        assert_eq!(
            lib.compile_script(src.into()).err().expect(src).cause,
            Cause::InconsistentTypes,
            "{src}"
        );
    }
}

#[test]
fn mutable_products_preserve_dynamic_fields_through_copies_and_patterns() {
    let lib = Prelude::standard().unwrap();
    let run = |src: &str| {
        lib.compile_script(src.into())
            .unwrap_or_else(|e| panic!("{src}: {e:?}"))
            .run(&mut Vec::new(), 256)
            .unwrap()
    };

    let src = "my $p:(any,int)=(7,1)
my (old,n) = $p
my $q = $p
my &alias = &p
&alias=((1,true),2)
&q=([7,8],3)
old
n+1
$p
$q
case $p: (x,k) -> (x,k+1)";
    assert_eq!(
        run(src),
        [
            "()",
            "()",
            "7",
            "2",
            "((1, true), 2)",
            "([7, 8], 3)",
            "((1, true), 3)"
        ]
    );

    let src = "type row={v:any,n:int}
my $p:row={v:7,n:1,}
my saved = $p
for i in 0..2: {
    &p.v = ($p.v,i)
    &p.n += 1
}
saved
$p
case $p: {v,n} -> (v,n+1)";
    assert_eq!(
        run(src),
        [
            "()",
            "{n: 1, v: 7}",
            "{n: 4, v: (((7, 0), 1), 2)}",
            "((((7, 0), 1), 2), 5)"
        ]
    );

    let src = "our mk(x:any)=(x,1)
my $p=mk 7
for i in 0..1: &p=(($p.0,i),$p.1+1)
$p";
    assert_eq!(run(src), ["()", "(((7, 0), 1), 3)"]);

    let src = "my $p:((any,int),bool)=((7,1),true)
for i in 0..1: &p=((($p.0.0,i),$p.0.1+1),false)
$p";
    assert_eq!(run(src), ["()", "((((7, 0), 1), 3), false)"]);
}

#[test]
fn option_cells_allocate_the_declared_payload_before_the_first_just() {
    let lib = Prelude::standard().unwrap();
    let run = |src: &str| {
        lib.compile_script(src.into())
            .unwrap_or_else(|e| panic!("{src}: {e:?}"))
            .run(&mut Vec::new(), 256)
            .unwrap()
    };
    let src = "my set &p = &p = just {k:4,x:9}
my $x:opt {k?:int}=nil
my &alias = &x
set &alias
my old = $x
&x=just {}
my next = $x
&x=nil
(old,next,$x)";
    assert_eq!(
        run(src),
        [
            "()",
            "()",
            "()",
            "(opt::just {k: 4}, opt::just {}, opt::nil)"
        ]
    );

    let src = "my $r:(opt (list int),float)=(nil,5)
my old = $r
&r=(just [4,5],8)
(old,$r)";
    assert_eq!(
        run(src),
        ["()", "((opt::nil, 5.0), (opt::just [4, 5], 8.0))"]
    );

    let src = "my $r:opt {n:int}=nil
for i in 1..3:
    my prev = case $r: just v -> v.n, nil -> 0
    &r=just {n:prev+i,other:0}
$r";
    assert_eq!(run(src), ["()", "opt::just {n: 6}"]);

    let src = "my $x:opt (opt {k:int})=just nil
&x = just (just {k:4,x:8})
$x";
    assert_eq!(run(src), ["()", "opt::just(opt::just {k: 4})"]);

    let src = "my $r:{k:opt {x:int},n:float}={k:nil,n:7}
my old = $r
&r.k=just {x:4,y:8}
&r.n+=1
(old,$r)";
    assert_eq!(
        run(src),
        [
            "()",
            "()",
            "({k: opt::nil, n: 7.0}, {k: opt::just {x: 4}, n: 8.0})"
        ]
    );

    let src = "enum level = low | high
my $r:(opt (list int),level)=(just [7],level::low)
&r=(just [8],level::high)
$r";
    assert_eq!(run(src), ["()", "(opt::just [8], level::high)"]);
}

#[test]
fn option_cell_writes_check_the_constructor_and_declared_payload() {
    let lib = Prelude::standard().unwrap();
    for src in [
        "my $r:opt (int)=nil\n&r=just true",
        "my $r:opt int=nil\n&r=4",
        "my $x:opt {k:int}=nil\n&x=just {k:false,x:6}",
        "my $x:opt {k:int}=just {k:3,}\n&x=just {x:6,}",
    ] {
        let issue = lib.compile_script(src.into()).err().expect(src);
        assert_eq!(issue.cause, Cause::InconsistentTypes, "{src}: {issue:?}");
    }
}

#[test]
fn optional_fields_of_a_cell_keep_snapshots_and_fixed_components() {
    let lib = Prelude::standard().unwrap();
    let run = |src: &str| {
        lib.compile_script(src.into())
            .unwrap_or_else(|e| panic!("{src}: {e:?}"))
            .run(&mut Vec::new(), 256)
            .unwrap()
    };
    let src = "my $r:{x?:int}={}
my before = $r
&r={x:5,}
my mid = $r
&r={}
(before,mid,$r)";
    assert_eq!(run(src), ["()", "()", "({}, {x: 5}, {})"]);
    let src = r#"my $r:{k:int,x?:(any,int)}={k:1,}
my old = $r
&r={k:2,x:("abc",3)}
my save = $r
&r={k:3,}
&r={k:4,x:((2,4),7)}
(old,save,$r)
case $r: {k,x=(false,0)} -> k+x.1"#;
    assert_eq!(
        run(src),
        [
            "()",
            "()",
            "()",
            r#"({k: 1}, {k: 2, x: ("abc", 3)}, {k: 4, x: ((2, 4), 7)})"#,
            "11"
        ]
    );
    for src in [
        r#"my $r:{k:int,x?:(any,int)}={k:1,}
&r={k:2,x:("a",true)}"#,
        "my $r:{k:int,x?:(any,int)}={k:1,}
&r={k:2,x:(3,7)}
case $r: {x=(false,0)} -> x.0+1",
    ] {
        assert_eq!(
            lib.compile_script(src.into()).err().expect(src).cause,
            Cause::InconsistentTypes,
            "{src}"
        );
    }
}

#[test]
fn writes_use_the_declared_type_of_each_mutable_field() {
    let lib = Prelude::standard().unwrap();
    let run = |src: &str| {
        lib.compile_script(src.into())
            .unwrap_or_else(|e| panic!("{src}: {e:?}"))
            .run(&mut Vec::new(), 256)
            .unwrap()
    };

    let src = "my $p:{v:list any,n:int}={v:[7],n:1,}
my saved = $p
&p.v = [(1,true),false]
$p.v[0]
$p.n+1
saved.v[0]";
    assert_eq!(run(src), ["()", "(1, true)", "2", "7"]);

    let src = "my $p:{v:any,n:list int}={v:7,n:[1],}
&p.v = (1,true)
&p.n = [4,5]
$p
$p.n[1]+1";
    assert_eq!(run(src), ["()", "()", "{n: [4, 5], v: (1, true)}", "6"]);

    let src = "my $p:{v:any,n:float}={v:7,n:1,}
&p={v:true,n:2,}
$p";
    assert_eq!(run(src), ["()", "{n: 2.0, v: true}"]);
}

#[test]
fn mutable_products_keep_any_opaque_and_sibling_fields_constrained() {
    let lib = Prelude::standard().unwrap();
    for src in [
        "my $p:(any,int)=(7,1)\n$p.0+1",
        "my $p:(any,int)=(7,1)\nmy (x,n) = $p\nx+1",
        "my $p:(any,int)=(7,1)\ncase $p: (x,n) -> x+1",
        "my $p:(any,int)=(7,1)\n&p=(true,false)\n$p",
        "my $p:{v:any,n:int}={v:7,n:1,}\ncase $p: {v:x,n} -> x+1",
        "my $p:{v:any,n:int}={v:7,n:1,}\nmy pass x=x\n(pass $p).v+1",
        "my $p:{v:any,n:int} = {v:7,n:1,}\n&p.n = true\n$p",
        "my $p:{v:any,n:int} = {v:7,n:1,}\n&p.v += 1\n$p",
        "my $p:{v:any,n:list int}={v:7,n:[1],}\n&p.n = 2\n$p",
        "my $p:{v:any,n:list int}={v:7,n:[1],}\n&p = {v:true,n:2,}\n$p",
        "my $p:{v:list any,n:int}={v:[7],n:1,}\nmy a:list int=[2,3]\n&p.v=a",
        "my $p:{v:list any,n:int}={v:[7],n:1,}\n&p.v=[(2,3),true]\ncase $p: {v,n} -> v[0]+1",
        "my $p:(list any,int)=([7],1)\nmy a:list int=[2,3]\n&p=(a,2)",
    ] {
        assert_eq!(
            lib.compile_script(src.into()).err().expect(src).cause,
            Cause::InconsistentTypes,
            "{src}"
        );
    }
}

#[test]
fn custom_reference_annotations_constrain_all_callback_arguments() {
    let lib = Prelude::standard().unwrap();
    for source in [
        r#"{my r: ref 'e str = R; r.get()}"#,
        r#"pub r: ref 'e str = R
r.get()"#,
        r#"{my raw = R; my r: ref _ str = raw; r.get()}"#,
        r#"pub read () = {my r: ref 'e str = R; r.get()}
read()"#,
        r#"pub make (): ref _ str = R
make().get()"#,
        r#"pub read (r: ref 'e str) = r.get()
read (R)"#,
    ] {
        let good = source.replace('R', r#"ref {run: \f -> { f "hello"; () }}"#);
        let script = lib.compile_script(good.into()).unwrap();
        assert_eq!(script.run(&mut vec![], 100).unwrap(), [r#""hello""#]);
        for run in [r#"\f -> { f 42; () }"#, r#"\f -> { f "hello"; f 42; () }"#] {
            let bad = source.replace('R', &format!("ref {{run: {run}}}"));
            assert_eq!(
                lib.inspect_script(bad.clone().into())
                    .err()
                    .map(|e| e.cause),
                Some(Cause::InconsistentTypes),
                "{bad}"
            );
            assert_eq!(
                lib.compile_script(bad.clone().into())
                    .err()
                    .map(|e| e.cause),
                Some(Cause::InconsistentTypes),
                "{bad}"
            );
        }
    }
}

#[test]
fn checks_do_not_depend_on_reading_the_reference() {
    let lib = Prelude::standard().unwrap();
    for source in [
        r#"{my r: ref _ str = ref {run: \f -> {f 42; ()}}; 1}"#,
        r#"pub unused () = {my r: ref 'e str = ref {run: \f -> {f 42; ()}}; 1}
0"#,
        r#"{my $x = 42; my r: ref _ str = ref {run: \f -> &x = f $x}; 1}"#,
        r#"{my $x = 42; my r: ref _ str = &x; 1}"#,
    ] {
        assert_eq!(
            lib.compile_script(source.into()).err().map(|e| e.cause),
            Some(Cause::InconsistentTypes),
            "{source}"
        );
    }
}

#[test]
fn custom_callback_converts_on_both_crossings_and_keeps_the_escape() {
    let lib = Prelude::standard().unwrap();
    let src = r#"{my r: ref _ float = ref {run: \f -> {f 42; ()}}; r.get()}
{my $x = 0.0; my r: ref _ float = ref {run: \f -> &x = f 3}; r.update (\_ -> 8); $x}"#;
    let script = lib.compile_script(src.into()).unwrap();
    assert_eq!(script.run(&mut vec![], 100).unwrap(), ["42.0", "8.0"]);

    let ignored = lib
        .compile_script(r#"{my r: ref _ str = ref {run: \_ -> ()}; r.get()}"#.into())
        .unwrap();
    assert!(matches!(ignored.run(&mut vec![], 100),
        Err(yu_core::effect::nominal::syntax::script::RunError::Abort(m))
            if &*m == "ref.get: run returned without calling the callback"));
}

#[test]
fn row_holes_are_independent_and_declared_rows_keep_their_effects() {
    let src = r"pub act ask:
    pub get: () -> int
pub make (): ref _ int = ref {run: \f -> { f (ask::get()); () }}
pub read () = (make()).get()
pub fst (x: ref _ str) (y: ref _ int) = x.get()
pub linked (x: ref 'e str) (y: ref 'e int) = x.get()";
    let (_, types) = Prelude::standard()
        .unwrap()
        .inspect_script(src.into())
        .unwrap();
    assert_eq!(types[0].1.as_deref(), Some("() -> ref '[ask] int"));
    assert_eq!(types[1].1.as_deref(), Some("() -> [ask] int"));
    assert_eq!(
        types[2].1.as_deref(),
        Some("ref 'e str -> ref 'e1 int -> ['e] str")
    );
    assert_eq!(
        types[3].1.as_deref(),
        Some("ref 'e str -> ref 'e1 int -> ['e, 'e1] str")
    );
}

#[test]
fn qualified_reference_annotations_use_the_prelude_declaration() {
    let lib = Prelude::standard().unwrap();
    for path in ["std::prelude::ref", "std::control::var::ref"] {
        for shape in [
            r#"{my r: REF _ str = SOURCE; r.get()}"#,
            r#"pub r: REF _ str = SOURCE
r.get()"#,
            r#"{my raw = SOURCE; my r: REF _ str = raw; r.get()}"#,
            r#"pub read () = {my r: REF 'e str = SOURCE; r.get()}
read()"#,
            r#"pub make (): REF _ str = SOURCE
make().get()"#,
            r#"pub read (r: REF 'e str) = r.get()
read (SOURCE)"#,
        ] {
            let declaration = shape.replace("REF", path);
            let valid = declaration.replace("SOURCE", r#"ref {run: \f -> {f "hello"; ()}}"#);
            let (script, _) = lib
                .inspect_script(valid.clone().into())
                .unwrap_or_else(|e| panic!("{valid}: {e:?}"));
            assert_eq!(script.run(&mut vec![], 100).unwrap(), [r#""hello""#]);
            let invalid = declaration.replace("SOURCE", r#"ref {run: \f -> {f 42; ()}}"#);
            assert_eq!(
                lib.inspect_script(invalid.clone().into())
                    .err()
                    .map(|e| e.cause),
                Some(Cause::InconsistentTypes),
                "{invalid}"
            );
        }
    }
}

#[test]
fn result_rows_preserve_reference_identity_and_check_the_center() {
    let lib = Prelude::standard().unwrap();
    let caller = r#"pub keep(r: ref _ str): [out] REF = {say "seen"; r}
{my $b = "start"; keep(&b).get()}"#;
    for path in ["ref", "std::prelude::ref", "std::control::var::ref"] {
        for ty in [format!("{path} _ str"), format!("({path} _ str)")] {
            let source = caller.replace("REF", &ty);
            let (script, types) = lib.inspect_script(source.clone().into()).unwrap();
            assert_eq!(
                types,
                [("keep".into(), Some("ref 'e str -> [out] ref 'e str".into()))],
            );
            let mut out = Vec::new();
            assert_eq!(script.run(&mut out, 100).unwrap(), [r#""start""#]);
            assert_eq!(out, b"seen\n");
            assert!(lib.compile_script(source.into()).is_ok());
        }
    }

    let custom = r#"act ask:
    our get: () -> str
pub make(): [out] REF = {say "seen"; ref {run: \f -> {f (ask::get()); ()}}}
pub observe() = make().get()
catch observe(): ask::get(), k -> k "start""#;
    for ty in ["ref _ str", "(ref _ str)"] {
        let source = custom.replace("REF", ty);
        let (script, types) = lib.inspect_script(source.clone().into()).unwrap();
        assert_eq!(
            types,
            [
                ("make".into(), Some("() -> [out] ref '[ask] str".into())),
                ("observe".into(), Some("() -> [ask, out] str".into())),
            ],
        );
        let mut out = Vec::new();
        assert_eq!(script.run(&mut out, 100).unwrap(), [r#""start""#]);
        assert_eq!(out, b"seen\n");
        assert!(lib.compile_script(source.into()).is_ok());

        let wrong_row = caller.replace("REF", ty).replace("[out]", "[]");
        let wrong_center = caller
            .replace("REF", ty)
            .replace("r: ref _ str", "r: ref _ int")
            .replace(r#""start""#, "42");
        let wrong_run = custom.replace("REF", ty).replace("f (ask::get())", "f 42");
        for (source, rejected) in [
            (wrong_row, "[]"),
            (wrong_center, r#"{say "seen"; r}"#),
            (wrong_run, r#"{say "seen"; ref {run: \f -> {f 42; ()}}}"#),
        ] {
            let error = lib.inspect_script(source.clone().into()).err().unwrap();
            assert_eq!(error.cause, Cause::InconsistentTypes, "{source}");
            assert_eq!(source[error.range].trim(), rejected, "{source}");
        }
    }
    for ty in ["absent::ref _ str", "(absent::ref _ str)"] {
        let source = caller.replace("REF", ty);
        let error = lib.inspect_script(source.clone().into()).err().unwrap();
        assert_eq!(error.cause, Cause::Unknown("absent".into()));
        assert!(source[error.range].contains("absent::ref"));
    }
}

#[test]
fn reference_contents_use_the_same_scalar_aliases_and_groups_as_annotations() {
    let lib = Prelude::standard().unwrap();
    for path in ["ref", "std::prelude::ref", "std::control::var::ref"] {
        for center in ["str", "((str))", "label", "(label)"] {
            let src = format!(
                r#"type label = str
pub read (r: {path} 'e {center}) = r.get()
{{my $buffer = "start"; my r: {path} _ {center} = &buffer; read r}}"#
            );
            let (script, types) = lib.inspect_script(src.clone().into()).unwrap();
            assert_eq!(
                types,
                [("read".to_owned(), Some("ref 'e str -> ['e] str".to_owned()))],
                "{src}"
            );
            assert_eq!(script.run(&mut vec![], 100).unwrap(), [r#""start""#]);
            let bad = src.replace(r#""start""#, "7");
            assert_eq!(
                lib.compile_script(bad.into()).err().unwrap().cause,
                Cause::InconsistentTypes,
                "{src}"
            );
        }
    }
    for ty in [
        "absent::ref _ (label)",
        "std::text::str::ref _ (label)",
        "ref _ (label,)",
    ] {
        let source = format!(
            r#"type label = str
{{my $buffer = "start"; my r: {ty} = &buffer; r.get()}}"#
        );
        assert!(lib.compile_script(source.into()).is_err(), "{ty}");
    }
}

#[test]
fn qualified_reference_keeps_the_exported_contents_and_row() {
    let lib = Prelude::standard().unwrap();
    let source = r#"pub act ask:
    pub get: () -> int
pub make (): std::control::var::ref _ int = ref {run: \f -> {f (ask::get()); ()}}
pub read (r: std::prelude::ref 'e int) = r.get()
my handle (a:[ask] _) = catch a: ask::get(), k -> k 7
handle (read (make()))
"#;
    let (script, types) = lib.inspect_script(source.into()).unwrap();
    assert_eq!(types[0].1.as_deref(), Some("() -> ref '[ask] int"));
    assert_eq!(types[1].1.as_deref(), Some("ref 'e int -> ['e] int"));
    assert_eq!(script.run(&mut vec![], 100).unwrap(), ["7"]);
}

#[test]
fn qualified_reference_constructors_share_the_standard_type_and_run_field() {
    let lib = Prelude::standard().unwrap();
    let source = r#"pub act ask:
    pub get: () -> int
pub make (): ref _ int = REFERENCE {run: \f -> {f (ask::get()); ()}}
pub read (r: ref 'e int) = r.get()
my handle (a:[ask] _) = catch a: ask::get(), k -> k 7
handle (read (make()))
"#;
    for constructor in ["ref", "std::prelude::ref", "std::control::var::ref"] {
        let good = source.replace("REFERENCE", constructor);
        let (script, types) = lib.inspect_script(good.clone().into()).unwrap();
        assert_eq!(types[0].1.as_deref(), Some("() -> ref '[ask] int"));
        assert_eq!(types[1].1.as_deref(), Some("ref 'e int -> ['e] int"));
        assert_eq!(script.run(&mut vec![], 100).unwrap(), ["7"]);

        let bad = good.replace("f (ask::get())", "f \"wrong\"");
        let error = lib.inspect_script(bad.into()).err().unwrap();
        assert_eq!(
            error.cause,
            Cause::InconsistentTypes,
            "{constructor}: {error:?}"
        );
    }
    let grouped = r#"my r: ref _ int = REFERENCE({run: \f -> {f 7; ()}})
r.get()
"#;
    for constructor in ["ref", "std::prelude::ref", "std::control::var::ref"] {
        let good = grouped.replace("REFERENCE", constructor);
        assert_eq!(
            lib.compile_script(good.clone().into())
                .unwrap()
                .run(&mut vec![], 100)
                .unwrap(),
            ["7"]
        );
        let extra = good.replace("}})", "}}, 8)");
        let error = lib.compile_script(extra.into()).err().unwrap();
        assert_eq!(
            error.cause,
            Cause::Unsupported(yu_syntax::SyntaxKind::CallTail)
        );
    }
    let absent = source.replace("REFERENCE", "absent::ref");
    assert!(lib.inspect_script(absent.into()).is_err());
    let foreign = r#"mod external:
    pub struct ref { own: int }
my r = external::ref {own: 2}
r.own
"#;
    assert_eq!(
        lib.compile_script(foreign.into())
            .unwrap()
            .run(&mut vec![], 100)
            .unwrap(),
        ["2"]
    );
}

#[test]
fn only_the_resolved_standard_path_can_mean_a_builtin_reference() {
    let lib = Prelude::standard().unwrap();
    let module = r#"mod std:
    pub mod control:
        pub mod var:
            pub struct ref { own: int }
my local: std::control::var::ref = std::control::var::ref {own: 2}
local.own
"#;
    assert_eq!(
        lib.compile_script(module.into())
            .unwrap()
            .run(&mut vec![], 100)
            .unwrap(),
        ["2"]
    );
    let shadow = r#"mod std:
    pub mod control:
        pub mod var:
            pub struct ref 'e 'a { own: 'a }
my $s = "x"
my actual: std::control::var::ref _ str = &s
actual.get()
"#;
    assert!(lib.compile_script(shadow.into()).is_err());
    let unrelated = r#"mod foreign:
    pub struct ref 'e 'a { own: 'a }
my $s = "x"
my actual: foreign::ref _ str = &s
actual.get()
"#;
    assert!(lib.compile_script(unrelated.into()).is_err());
}

#[test]
fn bare_reference_annotations_respect_lexical_type_identity() {
    let lib = Prelude::standard().unwrap();
    for scope in [
        "struct ref 'e 'a { own: 'a }",
        "mod foreign:\n    pub struct ref 'e 'a { own: 'a }\nuse foreign::ref",
        "mod foreign:\n    pub struct ref 'e 'a { own: 'a }\nuse foreign::*",
        "mod foreign:\n    pub struct box 'e 'a { own: 'a }\nuse foreign::box as ref",
    ] {
        let good = format!("{scope}\nmy actual: ref int str = ref {{own: \"local\"}}\nactual.own");
        let (script, _) = lib.inspect_script(good.clone().into()).unwrap();
        assert_eq!(script.run(&mut vec![], 100).unwrap(), [r#""local""#]);
        for (head, import) in [
            ("std::prelude::ref", ""),
            ("std::control::var::ref", ""),
            ("rtype", "\nuse std::prelude::ref as rtype"),
        ] {
            let standard = format!(
                "{scope}{import}\n{{my $buffer = \"start\"; my r: {head} _ str = &buffer; r.get()}}"
            );
            let (script, _) = lib.inspect_script(standard.into()).unwrap();
            assert_eq!(script.run(&mut vec![], 100).unwrap(), [r#""start""#]);
        }
    }
    // Neither a value/effect nor an unimported sibling declares this type name.
    for scope in [
        "my ref = 1",
        "act ref:\n    our get: () -> int",
        "mod foreign:\n    pub struct ref 'e 'a { own: 'a }",
    ] {
        let standard =
            format!("{scope}\n{{my $s = \"x\"; my actual: ref _ str = &s; actual.get()}}");
        let (script, _) = lib.inspect_script(standard.into()).unwrap();
        assert_eq!(script.run(&mut vec![], 100).unwrap(), [r#""x""#]);
    }
    // A caller's name must not reinterpret a bundled library's annotation.
    let bundled = r#"struct ref 'e 'a { own: 'a }
my $doc = "one\ntwo"
my lines = std::text::str::line_view &doc
say ($doc)"#;
    let mut stdout = Vec::new();
    lib.compile_script(bundled.into())
        .unwrap()
        .run(&mut stdout, 100)
        .unwrap();
    assert_eq!(stdout, b"one\ntwo\n");
    for scope in [
        "struct ref 'e 'a { own: 'a }",
        "mod foreign:\n    pub struct ref 'e 'a { own: 'a }\nuse foreign::ref",
        "mod foreign:\n    pub struct ref 'e 'a { own: 'a }\nuse foreign::*",
        "mod foreign:\n    pub struct box 'e 'a { own: 'a }\nuse foreign::box as ref",
        "type ref = int",
        "enum ref 'e 'a = own 'a",
    ] {
        for result in ["actual.get()", "say 3"] {
            let bad = format!("{scope}\nmy $s = \"x\"\nmy actual: ref _ str = &s\n{result}");
            assert!(lib.inspect_script(bad.clone().into()).is_err(), "{bad}");
            assert!(lib.compile_script(bad.clone().into()).is_err(), "{bad}");
        }
    }
}

#[test]
fn a_local_type_with_the_prelude_path_does_not_gain_reference_methods() {
    let lib = Prelude::standard().unwrap();
    let source = r#"mod std:
    pub mod prelude:
        pub struct ref { run: (str -> str) -> () }
my local = std::prelude::ref {run: \f -> {f "local"; ()}}
my standard = ref {run: \f -> {f "standard"; ()}}
standard.get()
"#;
    assert_eq!(
        lib.compile_script(source.into())
            .unwrap()
            .run(&mut vec![], 100)
            .unwrap(),
        [r#""standard""#]
    );
    let fake = format!("{source}\nlocal.get()");
    let error = lib.inspect_script(fake.into()).err().unwrap();
    assert_eq!(error.cause, Cause::Unknown("get".into()));
}

#[test]
fn lookup_is_relative_to_the_module_defining_the_annotation() {
    let lib = Prelude::standard().unwrap();
    let source = r#"mod owner:
    pub read (r: std::control::var::ref _ str) = r.get()
mod client:
    mod std:
        pub mod control:
            pub mod var:
                pub struct ref { own: int }
    pub call r = owner::read r
client::call (ref {run: \f -> {f "defined here"; ()}})
"#;
    let (script, types) = lib.inspect_script(source.into()).unwrap();
    assert_eq!(
        types,
        ["owner::read", "client::call"]
            .map(|name| (name.into(), Some("ref 'e str -> ['e] str".into())))
    );
    assert_eq!(script.run(&mut vec![], 100).unwrap(), [r#""defined here""#]);
}

#[test]
fn unused_signature_cannot_hide_an_undefined_namespace() {
    let lib = Prelude::standard().unwrap();
    for (source, name, annotation) in [
        (
            "pub f (x: absent::ref _ str) = x",
            "absent",
            "absent::ref _ str",
        ),
        ("pub f (): absent::box int = 0", "absent", "absent::box int"),
        (
            "mod neighbor:\n    pub n = 1\npub f (x: missing::nest::ref _ str) = x",
            "missing",
            "missing::nest::ref _ str",
        ),
    ] {
        let check = lib.inspect_script(source.into()).err().unwrap();
        let run = lib.compile_script(source.into()).err().unwrap();
        assert_eq!(check.cause, Cause::Unknown(name.into()), "{source}");
        assert_eq!(&source[check.range.clone()], annotation);
        assert_eq!(check, run, "{source}");
    }

    let source = "pub f (x: std::prelude::ref _ str) = x";
    let (_, types) = lib.inspect_script(source.into()).unwrap();
    assert_eq!(types[0].1.as_deref(), Some("ref 'e str -> ref 'e str"));
}

#[test]
fn a_qualified_reference_name_in_a_real_module_keeps_its_owner() {
    let lib = Prelude::standard().unwrap();
    let src = "pub get (x: local::ref int) = x.value
mod local:
    pub struct ref 'a { value: 'a }
get (local::ref {value: 42})";
    assert_eq!(
        lib.compile_script(src.into())
            .unwrap()
            .run(&mut vec![], 100)
            .unwrap(),
        ["42"]
    );
}

#[test]
fn unused_signatures_check_namespaces_in_nested_types() {
    let lib = Prelude::standard().unwrap();
    for (source, annotation) in [
        ("pub f (x: (absent::ref _ str)) = x", "absent::ref _ str"),
        (
            "pub f (): list (absent::ref _ str) = []",
            "absent::ref _ str",
        ),
        (
            "pub f (x: (int, (absent::ref _ str))) = 0",
            "absent::ref _ str",
        ),
        // The arrow result node owns the space before its leading row.
        (
            "pub f (x: int -> [out] absent::ref _ str) = 0",
            " [out] absent::ref _ str",
        ),
    ] {
        let check = lib.inspect_script(source.into()).err().unwrap();
        let run = lib.compile_script(source.into()).err().unwrap();
        assert_eq!(check.cause, Cause::Unknown("absent".into()), "{source}");
        assert_eq!(&source[check.range.clone()], annotation, "{source}");
        assert_eq!(check, run, "{source}");
    }
}

#[test]
fn nested_signatures_keep_their_lexical_type_scope_and_rows() {
    let lib = Prelude::standard().unwrap();
    let source = r#"pub reference (x: (std::prelude::ref _ str)) = x
pub numbers (x: list (int)) = x
mod m:
    pub struct box 'a { value: 'a }
use m::box as alias
pub get (x: (alias int)) = x.value
act tick:
    pub next: () -> int
pub call (x: () -> [tick] int) = x()
get (alias {value:42})
"#;
    let (script, types) = lib.inspect_script(source.into()).unwrap();
    assert_eq!(
        types,
        [
            ("reference", "ref 'e str -> ref 'e str"),
            ("numbers", "list int -> list int"),
            ("get", "m::box int -> int"),
            ("call", "(() -> ['e[tick]] int) -> ['e] int"),
        ]
        .map(|(name, ty)| (name.into(), Some(ty.into())))
    );
    assert_eq!(script.run(&mut vec![], 100).unwrap(), ["42"]);
}

#[test]
fn compatibility_var_signatures_only_resolve_exported_names() {
    let lib = Prelude::standard().unwrap();
    for name in ["ghost", "ref_update", "update_effect"] {
        let source = format!("pub f (x: list (std::control::var::{name} _ str)) = x");
        let check = lib.inspect_script(source.clone().into()).err().unwrap();
        let run = lib.compile_script(source.clone().into()).err().unwrap();
        assert_eq!(check.cause, Cause::Unknown(name.into()));
        assert_eq!(source[check.range.clone()].trim_start_matches("::"), name);
        assert_eq!(check, run);
    }
    let source = "pub f (x: std::control::var::ref _ str) = x";
    let (_, types) = lib.inspect_script(source.into()).unwrap();
    assert_eq!(types[0].1.as_deref(), Some("ref 'e str -> ref 'e str"));
}

#[test]
fn complete_bundled_modules_reject_missing_type_annotation_members() {
    let lib = Prelude::standard().unwrap();
    for module in ["std::time", "std::text::bytes", "std::data::list"] {
        let source = format!("pub f (x: list ({module}::ghost)) = x");
        let checked = lib.inspect_script(source.clone().into()).err().unwrap();
        let compiled = lib.compile_script(source.clone().into()).err().unwrap();
        assert_eq!(checked.cause, Cause::Unknown("ghost".into()), "{source}");
        assert_eq!(checked, compiled);
        assert!(source[checked.range].contains("ghost"));
    }
    let valid = "pub f (x: std::time::instant) = x\npub g (x: std::text::bytes::bytes) = x\npub h (x: () -> [std::time::clock] int) = x()";
    let (_, types) = lib.inspect_script(valid.into()).unwrap();
    assert_eq!(
        types,
        [
            ("f", "std::time::instant -> std::time::instant"),
            ("g", "std::text::bytes::bytes -> std::text::bytes::bytes"),
            ("h", "(() -> ['e[std::time::clock]] int) -> ['e] int"),
        ]
        .map(|(name, ty)| (name.into(), Some(ty.into())))
    );
}

#[test]
fn public_values_are_not_types_in_qualified_annotations() {
    let lib = Prelude::standard().unwrap();
    let local = "mod Local:\n    pub g x = x\n    pub struct T { n:int }\nmod Export:\n    pub use Local::g as h\n    pub use Local::T as U\n";
    for (prefix, path, name) in [
        ("", "std::time::nanos", "nanos"),
        ("", "std::text::bytes::len", "len"),
        ("", "std::data::list::map", "map"),
        (local, "Local::g", "g"),
        (local, "Export::h", "h"),
    ] {
        let source = format!("{prefix}pub id (x: {path}) = x");
        let checked = lib.inspect_script(source.clone().into()).err().unwrap();
        let compiled = lib.compile_script(source.clone().into()).err().unwrap();
        assert_eq!(checked, compiled);
        assert_eq!(checked.cause, Cause::Unknown(name.into()), "{source}");
        assert_eq!(source[checked.range].trim_start_matches("::"), name);
    }
    let value = format!(
        "{local}pub projection (x: Export::U) = x.n\n(Export::h 42, projection (Local::T {{n:7}}), (std::time::nanos 1).nanos)"
    );
    let compiled = lib.compile_script(value.into()).unwrap();
    assert_eq!(compiled.run(&mut vec![], 100).unwrap(), ["(42, 7, 1)"]);
}

#[test]
fn qualified_standard_opt_reuses_the_prelude_enum() {
    let lib = Prelude::standard().unwrap();
    let source = "pub f (x: std::data::opt::opt int): std::data::opt::opt int = x\nf (opt::just 42)\nf opt::nil";
    let (script, types) = lib.inspect_script(source.into()).unwrap();
    assert_eq!(types[0].1.as_deref(), Some("opt int -> opt int"));
    assert_eq!(
        script.run(&mut vec![], 100).unwrap(),
        ["opt::just 42", "opt::nil"]
    );
    let bad = source.replace("just 42", "just true");
    let check = lib.inspect_script(bad.clone().into()).err().unwrap();
    let compiled = lib.compile_script(bad.into()).err().unwrap();
    assert_eq!(check.cause, Cause::InconsistentTypes);
    assert_eq!(compiled, check);

    let shadow = r#"mod std:
    pub mod data:
        pub mod opt:
            pub type opt 'a with:
                struct self:
                    value: 'a
pub f (x: std::data::opt::opt int) = x.value
f (std::data::opt::opt {value:17})"#;
    let compiled = lib.compile_script(shadow.into()).unwrap();
    assert_eq!(compiled.run(&mut vec![], 100).unwrap(), ["17"]);
}

#[test]
fn the_qualified_option_belongs_to_the_installed_standard_prelude() {
    // A real custom prelude installs its own enum and operator declarations.
    // Retain the ordinary operators used by the bundled companion modules.
    let text = include_str!("../../../lib/std/prelude.yu").replace("prefix(fail)", "prefix(raise)");
    let custom = Prelude::load(text.into()).unwrap();
    let unqualified = "pub keep(x:opt int):opt int=x\nkeep (just 7)";
    let (script, types) = custom.inspect_script(unqualified.into()).unwrap();
    assert_eq!(types[0].1.as_deref(), Some("opt int -> opt int"));
    assert_eq!(script.run(&mut vec![], 64).unwrap(), ["opt::just 7"]);
    let qualified = unqualified.replace("opt int", "std::prelude::opt int");
    assert!(custom.inspect_script(qualified.clone().into()).is_err());
    assert!(custom.compile_script(qualified.into()).is_err());
}

#[test]
fn qualified_result_uses_both_slots_of_the_installed_enum() {
    let lib = Prelude::standard().unwrap();
    let base = r#"pub keep(x:RESULT int str):RESULT int str=x
keep (result::ok 7)
keep (result::err "sad")"#;
    let unqualified = base.replace("RESULT", "result");
    let (original, types) = lib.inspect_script(unqualified.into()).unwrap();
    let roots = original.run(&mut vec![], 64).unwrap();
    assert_eq!(
        types[0].1.as_deref(),
        Some("result int str -> result int str")
    );
    assert_eq!(roots, ["result::ok 7", r#"result::err "sad""#]);
    for path in ["std::prelude::result", "std::data::result::result"] {
        let source = base.replace("RESULT", path);
        let (script, qualified_types) = lib.inspect_script(source.clone().into()).unwrap();
        assert_eq!(types, qualified_types);
        assert_eq!(script.run(&mut vec![], 64).unwrap(), roots);
        for bad in [
            source.replace("ok 7", "ok false"),
            source.replace(r#"err "sad""#, "err 7"),
        ] {
            let inspected = lib.inspect_script(bad.clone().into()).err().unwrap();
            let compiled = lib.compile_script(bad.into()).err().unwrap();
            assert_eq!(inspected.cause, Cause::InconsistentTypes);
            assert_eq!(compiled, inspected);
        }
    }
}

#[test]
fn custom_prelude_does_not_install_standard_result_paths() {
    let text = include_str!("../../../lib/std/prelude.yu").replace("prefix(fail)", "prefix(raise)");
    let custom = Prelude::load(text.into()).unwrap();
    let base = "pub f(x:RESULT int str):RESULT int str=x\nf (result::ok 7)";
    let script = custom
        .compile_script(base.replace("RESULT", "result").into())
        .unwrap();
    assert_eq!(script.run(&mut vec![], 64).unwrap(), ["result::ok 7"]);
    for path in ["std::prelude::result", "std::data::result::result"] {
        let source = base.replace("RESULT", path);
        assert!(custom.inspect_script(source.clone().into()).is_err());
        assert!(custom.compile_script(source.into()).is_err());
    }
}

#[test]
fn named_imports_keep_the_standard_reference_constructor_and_annotation() {
    let lib = Prelude::standard().unwrap();
    for (imports, name) in [
        ("use std::prelude::ref", "ref"),
        ("use std::prelude::ref as rtype", "rtype"),
        ("use std::control::var::{ref as rtype}", "rtype"),
        (
            "use std::prelude::ref as rtype\nuse std::control::var::ref as rtype",
            "rtype",
        ),
        (
            "mod front:\n    pub use std::prelude::ref as rtype",
            "front::rtype",
        ),
        (
            "mod front:\n    pub use std::prelude::ref as rtype\nuse front::rtype as again",
            "again",
        ),
    ] {
        let source = format!(
            "{imports}\npub read(r: {name} 'e int) = r.get()\nread ({name} {{run: \\f -> {{f 7; ()}}}})"
        );
        let (script, types) = lib
            .inspect_script(source.clone().into())
            .unwrap_or_else(|e| panic!("{source}: {e:?}"));
        assert_eq!(script.run(&mut vec![], 100).unwrap(), ["7"], "{source}");
        // A re-exported type constructor does not create an initialized
        // value or a spurious entry in the public function type report.
        assert_eq!(
            types,
            [("read".into(), Some("ref 'e int -> ['e] int".into()))],
            "{source}"
        );
        let bad = source.replace("f 7", "f \"wrong\"");
        assert_eq!(
            lib.inspect_script(bad.clone().into())
                .err()
                .map(|e| e.cause),
            Some(Cause::InconsistentTypes),
            "{bad}"
        );
    }
}

#[test]
fn named_reference_import_does_not_capture_lexical_declarations() {
    let lib = Prelude::standard().unwrap();
    let source = r#"mod std:
    pub mod prelude:
        pub struct ref { own: int }
use std::prelude::ref as local
my x: local = local {own: 7}
x.own"#;
    assert_eq!(
        lib.compile_script(source.into())
            .unwrap()
            .run(&mut vec![], 100)
            .unwrap(),
        ["7"]
    );
    let source = r#"use std::prelude::ref as rtype
pub apply(rtype: int -> int) = rtype 6
apply (\x -> x + 1)"#;
    assert_eq!(
        lib.compile_script(source.into())
            .unwrap()
            .run(&mut vec![], 100)
            .unwrap(),
        ["7"]
    );
}

#[test]
fn entry_impls_use_the_lexical_reference_alias() {
    let lib = Prelude::standard().unwrap();
    for (imports, reference) in [
        ("use std::prelude::ref as rtype", "rtype"),
        (
            "mod front:\n    pub use std::control::var::ref as rtype",
            "front::rtype",
        ),
    ] {
        let source = format!(
            r#"{imports}
role Measure 'a:
    our a.score: int
impl bool: Measure:
    our b.score = {{
        my r: {reference} _ int = {reference} {{run: \f -> {{f 7; ()}}}}
        r.get()
    }}
true.score"#
        );
        let script = lib
            .compile_script(source.clone().into())
            .unwrap_or_else(|e| panic!("{source}: {e:?}"));
        assert_eq!(script.run(&mut vec![], 100).unwrap(), ["7"]);
        let bad = source.replace("f 7", "f \"wrong\"");
        assert_eq!(
            lib.compile_script(bad.clone().into())
                .err()
                .map(|e| e.cause),
            Some(Cause::InconsistentTypes),
            "{bad}"
        );
    }
}

#[test]
fn imported_reference_constructor_retains_the_actual_operation_row() {
    let lib = Prelude::standard().unwrap();
    let source = r#"use std::control::var::{ref as rtype}
pub act ask:
    pub get: () -> int
pub make (): rtype _ int = rtype {run: \f -> {f (ask::get()); ()}}
pub read (r: rtype 'e int) = r.get()
my handle (a:[ask] _) = catch a: ask::get(), k -> k 7
handle (read (make()))"#;
    let (script, types) = lib.inspect_script(source.into()).unwrap();
    assert_eq!(types[0].1.as_deref(), Some("() -> ref '[ask] int"));
    assert_eq!(types[1].1.as_deref(), Some("ref 'e int -> ['e] int"));
    assert_eq!(script.run(&mut vec![], 100).unwrap(), ["7"]);
}

#[test]
fn reference_imports_leave_impl_primitive_and_effect_paths_alone() {
    let lib = Prelude::standard().unwrap();
    const PRIMITIVE: &str = r#"mod builtin:
    pub marker = 1
role Measure 'a:
    our a.score: int
impl bool: Measure:
    our b.score = if b: 7 else: builtin::abort "not measured"
true.score"#;
    const EFFECT: &str = r#"role Measure 'a:
    type effects
    our a.score: [effects] int
impl bool: Measure:
    type effects = [std::io::console::out]
    our b.score = {say "seen"; 7}
true.score"#;
    for (source, expected_output) in [(PRIMITIVE, ""), (EFFECT, "seen\n")] {
        for import in ["", "use std::prelude::ref as rtype\n"] {
            let text = format!("{import}{source}");
            let script = lib
                .compile_script(text.clone().into())
                .unwrap_or_else(|e| panic!("{text}: {e:?}"));
            let mut out = Vec::new();
            assert_eq!(script.run(&mut out, 100).unwrap(), ["7"]);
            assert_eq!(out, expected_output.as_bytes());
        }
    }
}

#[test]
fn entry_impl_reference_paths_respect_lexical_std() {
    let lib = Prelude::standard().unwrap();
    let method = "role Measure 'a:\n    our a.score: int\nimpl bool: Measure:\n    our b.score = ";
    for (path, scope) in [
        ("std::prelude::ref", "mod std:\n    pub mod prelude:\n"),
        (
            "std::control::var::ref",
            "mod std:\n    pub mod control:\n        pub mod var:\n",
        ),
    ] {
        let indent = if path.contains("control") {
            "            "
        } else {
            "        "
        };
        let standard = format!("{{my $s = 7; my r: {path} _ int = &s; r.get()}}");
        let literal = format!(r#"{{my r = {path} {{run: \f -> {{f 7; ()}}}}; r.get()}}"#);
        for body in [&standard, &literal] {
            let control = format!("{method}{body}\ntrue.score");
            let (script, _) = lib.inspect_script(control.into()).unwrap();
            assert_eq!(script.run(&mut vec![], 100).unwrap(), ["7"]);
            for last in ["true.score", "42"] {
                let missing = format!("{scope}{indent}pub marker = 1\n{method}{body}\n{last}");
                let inspected = lib.inspect_script(missing.clone().into()).err().unwrap();
                let compiled = lib.compile_script(missing.clone().into()).err().unwrap();
                assert_eq!(compiled, inspected, "{missing}");
                assert_eq!(compiled.cause, Cause::Unknown("ref".into()), "{missing}");
                assert_eq!(missing[compiled.range].trim_start_matches("::"), "ref");
            }
        }
        for leaf in ["pub marker = 1", "pub ref = 8", "my ref = 8"] {
            let unused = format!("{scope}{indent}{leaf}\n{method}{standard}\n42");
            let inspected = lib.inspect_script(unused.clone().into()).err().unwrap();
            let compiled = lib.compile_script(unused.clone().into()).err().unwrap();
            assert_eq!(compiled, inspected, "{unused}");
            assert_eq!(compiled.cause, Cause::Unknown("ref".into()), "{unused}");
            assert_eq!(unused[compiled.range].trim_start_matches("::"), "ref");
        }
        let local = format!(
            "{scope}{indent}pub struct ref {{ own: int }}\n{method}{{my r: {path} = {path} {{own: 7}}; r.own}}\ntrue.score"
        );
        let (script, _) = lib.inspect_script(local.into()).unwrap();
        assert_eq!(script.run(&mut vec![], 100).unwrap(), ["7"]);
    }
}

#[test]
fn local_numeric_references_store_the_declared_representation() {
    let lib = Prelude::standard().unwrap();
    let source = r#"type moment = float
{my $r:((moment)) = 1.5; my &alias = &r; &alias = 2; $r}
{my $r:rat = 1/2; &r = 2; $r}
{my $r:float = 1.5; &r = 1/2; $r}
{my $r:float = 1.5; (&r).update (\_ -> 2); $r}"#;
    let (script, _) = lib.inspect_script(source.into()).unwrap();
    assert_eq!(
        script.run(&mut vec![], 100).unwrap(),
        ["2.0", "2/1", "0.5", "2.0"]
    );
    for bad in [
        "{my $x:int = 0; &x = 1.5; $x}",
        "{my $x:float = 1.5; &x = false; $x}",
    ] {
        assert_eq!(
            lib.inspect_script(bad.into()).err().unwrap().cause,
            Cause::InconsistentTypes,
            "{bad}"
        );
    }
}

#[test]
fn whole_numeric_writes_keep_the_existing_scalar_location() {
    let lib = Prelude::standard().unwrap();
    let source = r#"pub update() = {
    my $x = 1.5
    my &alias = &x
    my before = $x
    &alias = {say "rhs"; 2}
    (before, $x)
}
pub pick flag = {
    my $x = 1.5
    my $y = 0.5
    my &z = if flag: &x else: &y
    &z = {say "selected"; 2}
    ($x, $y)
}
update()
pick true
pick false
{my $r=1/2; &r=2; $r}
{my $r=1.5; &r=1/2; $r}"#;
    let (script, types) = lib.inspect_script(source.into()).unwrap();
    assert_eq!(
        types,
        [
            ("update".into(), Some("() -> [out] (float, float)".into())),
            ("pick".into(), Some("bool -> [out] (float, float)".into())),
        ]
    );
    let mut stdout = Vec::new();
    assert_eq!(
        script.run(&mut stdout, 128).unwrap(),
        ["(1.5, 2.0)", "(2.0, 0.5)", "(1.5, 2.0)", "2/1", "0.5"]
    );
    assert_eq!(stdout, b"rhs\nselected\nselected\n");
    let not_numeric = "{my $x = 1.5; &x = false; $x}";
    assert_eq!(
        lib.inspect_script(not_numeric.into()).err().unwrap().cause,
        Cause::InconsistentTypes
    );
}

#[test]
fn numeric_write_selects_one_location_without_replaying_the_operand() {
    let lib = Prelude::standard().unwrap();
    let source = r#"pub choose flag = {
    my $x:float = 1.5
    my $y:float = 0.5
    my &z = if flag: &x else: &y
    &z = {say "rhs"; 2}
    ($x, $y)
}
choose true
choose false"#;
    let (script, _) = lib.inspect_script(source.into()).unwrap();
    let mut stdout = Vec::new();
    assert_eq!(
        script.run(&mut stdout, 128).unwrap(),
        ["(2.0, 0.5)", "(1.5, 2.0)"]
    );
    assert_eq!(stdout, b"rhs\nrhs\n");
}

#[test]
fn captured_handler_payload_keeps_the_numeric_storage_representation() {
    let source = r#"act feed:
    our push: int -> float
my one ()=1.0
our h(f,x:[feed] _)=catch x:
    feed::push n, k -> {my y=n+2; h((\_ -> {my $r:float=0.5; &r=y; $r}),k (f ()))}
our sample n=h(one,feed::push(n)*10000+feed::push(n+1)*100+feed::push(n+2))
sample 4"#;
    let lib = Prelude::standard().unwrap();
    let (script, _) = lib.inspect_script(source.into()).unwrap();
    assert_eq!(script.run(&mut vec![], 512).unwrap(), ["10607.0"]);
    for invalid in ["n==2", "[n]"] {
        let src = source.replace("n+2;", &format!("{invalid};"));
        assert_eq!(
            lib.inspect_script(src.into()).err().unwrap().cause,
            Cause::InconsistentTypes,
            "{invalid}"
        );
    }
}

#[test]
fn inferred_float_reference_rounds_once_at_initialization() {
    let lib = Prelude::standard().unwrap();
    let source = r#"pub example(flag: bool) = {
    my $r = {say "init"; 9007199254740993}
    my &alias = &r
    my before = $r.show
    if flag: &alias = {say "write"; 2.5}
    (before, $r)
}
example(false)
example(true)"#;
    for source in [
        source.to_owned(),
        source.replace("my $r =", "my $r: float ="),
    ] {
        let script = lib.compile_script(source.into()).unwrap();
        let mut stdout = Vec::new();
        assert_eq!(
            script.run(&mut stdout, 128).unwrap(),
            [
                r#"("9007199254740992.0", 9007199254740992.0)"#,
                r#"("9007199254740992.0", 2.5)"#,
            ]
        );
        assert_eq!(stdout, b"init\ninit\nwrite\n");
    }
}

#[test]
fn module_initializers_bind_reference_reads_as_ordered_values() {
    let lib = Prelude::standard().unwrap();
    for (source, expected) in [
        (
            "my $r = 1
my old = $r
&r = 42
(old, $r)",
            &["()", "(1, 42)"][..],
        ),
        (
            "my $r = 1
my snapshot = $r
my alias = &r
&r = 42
(snapshot, alias.get())",
            &["()", "(1, 42)"][..],
        ),
        (
            "our read() = later
our later = true
read()",
            &["true"][..],
        ),
        (
            "my $r = {part:{x:1,y:2},}
my old = ($r)
&r.part.x = 42
(old.part.x, $r.part.x, $r.part.y)",
            &["()", "(1, 42, 2)"][..],
        ),
        (
            "struct point {x:int,y:int}
my $r = point {x:1,y:2}
my old = $r
&r.x = 42
(old.x, $r.x, $r.y)",
            &["()", "(1, 42, 2)"][..],
        ),
        (
            "my $r = (1, 2)
my old = $r
&r = (42, 2)
(old, $r)",
            &["()", "((1, 2), (42, 2))"][..],
        ),
        (
            "{
    my $r = {x:1,}
    my before = $r
    &r.x = 42
    (before.x, $r.x)
}",
            &["(1, 42)"][..],
        ),
    ] {
        let (script, _) = lib.inspect_script(source.into()).unwrap();
        assert_eq!(
            script.run(&mut Vec::new(), 100).unwrap(),
            expected,
            "{source}"
        );
    }
}

#[test]
fn a_missing_reference_read_is_not_a_literal_or_a_value_name() {
    let lib = Prelude::standard().unwrap();
    for (source, cause, reference) in [
        (
            "my old = $missing",
            Cause::Unknown("$missing".into()),
            "$missing",
        ),
        (
            "my old = $x\nmy $x = 1",
            Cause::BeforeInitialization("$x".into()),
            "$x",
        ),
    ] {
        for diagnostic in [
            lib.compile_script(source.into()).err().unwrap(),
            lib.inspect_script(source.into()).err().unwrap(),
        ] {
            assert_eq!(diagnostic.cause, cause);
            assert_eq!(&source[diagnostic.range], reference);
        }
    }
}

#[test]
fn a_reference_initializer_that_does_not_return_does_not_create_a_cell() {
    use yu_core::effect::nominal::syntax::script::RunError;
    let lib = Prelude::standard().unwrap();
    let aborts = r#"pub go() = {
    my $r = {say "before"; builtin::abort "initializer stopped"}
    my &alias = &r
    &alias = {say "after"; 1}
    $alias
}
go()"#;
    let script = lib.compile_script(aborts.into()).unwrap();
    let mut stdout = Vec::new();
    assert!(
        matches!(script.run(&mut stdout, 128), Err(RunError::Abort(m)) if &*m == "initializer stopped")
    );
    assert_eq!(stdout, b"before\n");

    let returns = r#"pub go() = sub:
    my $r = return 7
    say "after"
    $r
go()"#;
    let script = lib.compile_script(returns.into()).unwrap();
    let mut stdout = Vec::new();
    assert_eq!(script.run(&mut stdout, 128).unwrap(), ["7"]);
    assert!(stdout.is_empty());

    let live = r#"pub go(aborts:bool) = {
    my $r:int = if aborts: builtin::abort "initializer stopped" else: 1
    &r = 2
    $r
}
go(false)"#;
    let script = lib.compile_script(live.into()).unwrap();
    assert_eq!(script.run(&mut Vec::new(), 128).unwrap(), ["2"]);

    let bad = r#"pub go() = {my $r:int = builtin::abort "initializer stopped"; &r = false; $r}
0"#;
    let err = lib.inspect_script(bad.into()).err().unwrap();
    assert_eq!(err.cause, Cause::InconsistentTypes);
    let origins = err.origins.unwrap();
    assert_eq!(&bad[origins.expected.range], "int");
    assert_eq!(&bad[origins.actual.range], "false");
}

#[test]
fn destructured_reference_does_not_exist_after_an_escape() {
    let lib = Prelude::standard().unwrap();
    let source = include_str!("fixtures/reference-binding-escape.yu");
    let script = lib.compile_script(source.into()).unwrap();
    let mut stdout = Vec::new();
    script.run(&mut stdout, 128).unwrap();
    assert_eq!(stdout, b"3\n7\n13\n17\n19\n(29, 29)\n31\n47\n");
    for (source, expected) in [
        ("our f {x:&r} = $r\nsay 7", "{x: ref 'e 'a} -> ['e] 'a"),
        ("our f ((&r,y)) = $r\nsay 7", "(ref 'e 'a, any) -> ['e] 'a"),
    ] {
        let (_, types) = lib.inspect_script(source.into()).unwrap();
        assert_eq!(types, [("f".into(), Some(expected.into()))]);
    }

    for bad in [
        "say: sub {my {x:&r}={x:1,}; 9}",
        "say: sub {my (&r,y)=(1,2); 9}",
        "say: sub {my {x:&r}=return 7; true+1}",
        "our f()=sub {my {x:&r}=return 7; my z:int=false; z}\nsay 3",
        "say: sub:\n    my {x:&r} = return 7\n    my t:ref _ int = &r\n    &r = false\n    9",
        "our f() = {my $x:int=1; my {x:&r}={x:&x,}; &r=false; $x}\nsay 3",
    ] {
        let e = lib.compile_script(bad.into()).err().expect(bad);
        assert_eq!(e.cause, Cause::InconsistentTypes, "{bad}");
    }
    assert!(
        lib.compile_script("say: sub {my {x:&r}=return 7; $absent}".into())
            .is_err()
    );
}

#[test]
fn the_string_reference_companion_is_not_a_type_export() {
    use serde::Deserialize;
    use std::{fs, process::Command};
    use yu_core::effect::nominal::syntax::script::cps::Error;

    #[derive(Deserialize)]
    struct Case {
        name: String,
        source: String,
        error: Option<String>,
        span: Option<String>,
        stdout: Option<String>,
        types: Option<Vec<(String, String)>>,
        ordinary_only: Option<bool>,
    }
    let cases: Vec<Case> =
        serde_json::from_str(include_str!("fixtures/reference-type-paths.json")).unwrap();
    let lib = Prelude::standard().unwrap();
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("references.yu");
    for case in cases {
        let source = format!("// 名前 🦋\n{}", case.source);
        fs::write(&path, &source).unwrap();
        if let Some(expected) = &case.error {
            let issue = lib
                .inspect_script(source.clone().into())
                .err()
                .expect(&case.name);
            let span = case.span.as_ref().unwrap();
            let start = source.rfind(span).unwrap();
            assert_eq!(issue.cause, Cause::Unknown("ref".into()), "{}", case.name);
            assert_eq!(issue.range, start..start + span.len(), "{}", case.name);
            assert_eq!(
                lib.compile_script(source.clone().into()).err().as_ref(),
                Some(&issue)
            );
            let Err(Error::Script(diagnostic)) =
                lib.compile_cps_program_at(source.clone().into(), None)
            else {
                panic!("expected declaration rejection: {}", case.name);
            };
            assert_eq!(diagnostic, issue);
            for mode in [
                &["check", "--types-full"][..],
                &["run"][..],
                #[cfg(feature = "cps-experiment")]
                &["run", "--experimental-cps"][..],
            ] {
                let result = Command::new(env!("CARGO_BIN_EXE_yuami"))
                    .args(mode)
                    .arg(&path)
                    .output()
                    .unwrap();
                assert!(!result.status.success(), "{}: {mode:?}", case.name);
                assert!(result.stdout.is_empty());
                let stderr = String::from_utf8_lossy(&result.stderr);
                assert!(stderr.contains(expected), "{}: {stderr}", case.name);
                if mode[0] == "check" {
                    assert!(
                        stderr.contains(&format!(":{start}..{}: {expected}", start + span.len())),
                        "{}: {stderr}",
                        case.name
                    );
                }
            }
        } else {
            let (script, types) = lib
                .inspect_script(source.clone().into())
                .unwrap_or_else(|e| panic!("{}: {e:?}", case.name));
            let expected_types: Vec<_> = case
                .types
                .as_ref()
                .unwrap()
                .iter()
                .map(|(n, t)| (n.clone(), Some(t.clone())))
                .collect();
            assert_eq!(types, expected_types, "{}", case.name);
            let mut out = Vec::new();
            script.run(&mut out, 65536).unwrap();
            let expected = case.stdout.as_ref().unwrap();
            assert_eq!(&out, expected.as_bytes(), "{}", case.name);
            if !case.ordinary_only.unwrap_or(false) {
                let program = lib
                    .compile_cps_program_at(source.clone().into(), None)
                    .unwrap();
                assert_eq!(program.run(65536).unwrap(), out);
            }
            let check = Command::new(env!("CARGO_BIN_EXE_yuami"))
                .args(["check", "--types-full"])
                .arg(&path)
                .output()
                .unwrap();
            let run = Command::new(env!("CARGO_BIN_EXE_yuami"))
                .arg("run")
                .arg(&path)
                .output()
                .unwrap();
            let written: String = case
                .types
                .unwrap()
                .into_iter()
                .map(|(n, t)| format!("{n}: {t}\n"))
                .collect();
            assert!(check.status.success(), "{}: {check:?}", case.name);
            assert_eq!(check.stdout, written.as_bytes());
            assert!(run.status.success(), "{}: {run:?}", case.name);
            assert_eq!(run.stdout, out);
        }
    }
}
