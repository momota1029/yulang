#![cfg(feature = "syntax")]
//! §§2.1–4. One linked declaration order, distinct lexical and export names.
use std::{fs, path::PathBuf, process::Command};
use yu_core::effect::nominal::syntax::{
    Cause, Diagnostic, ModuleError, Prelude,
    script::{Host, RunError, Script},
};

fn compile(src: &str) -> Result<Script, Diagnostic> {
    Prelude::standard().unwrap().compile_script(src.into())
}

#[path = "script_modules/annotations.rs"]
mod annotations;

#[path = "script_modules/band.rs"]
mod band;

#[path = "script_modules/effects.rs"]
mod effects;

#[path = "script_modules/enums.rs"]
mod enums;

#[path = "script_modules/impls.rs"]
mod impls;

#[path = "script_modules/infix.rs"]
mod infix;

#[path = "script_modules/programs.rs"]
mod programs;

#[path = "script_modules/types.rs"]
mod types;

#[test]
fn unused_ordinary_signatures_reject_undeclared_type_names() {
    let prelude = Prelude::standard().unwrap();
    for header in [
        "pub f(x: missing)=x",
        "pub f(x: missing int)=7",
        "pub f(x:{a:int,a:missing})=7",
        "pub f(x:{a?:int,a:missing int})=7",
        "pub f(x:{a:int,a:list missing})=7",
        "pub f(x): missing int=x",
        "pub f(x: list (missing int))=7",
        "pub f(x): missing=x",
        r"pub f=\(x: missing) -> x",
        "pub f(x: list (missing))=x",
        "pub f(x): array missing=x",
        r"pub f=\(x: list (list missing)) -> x",
    ] {
        for header in [header.to_owned(), format!("mod nested:\n    {header}")] {
            let src = format!("my missing=10\n{header}\n42");
            let start = src.rfind("missing").unwrap();
            for issue in [
                prelude.compile_script(src.clone().into()).err().unwrap(),
                prelude.inspect_script(src.into()).err().unwrap(),
            ] {
                assert_eq!(issue.cause, Cause::Unknown("missing".into()), "{header}");
                assert_eq!(issue.range, start..start + "missing".len(), "{header}");
            }
        }
    }
}

#[test]
fn unused_applications_check_nested_names_and_kinds_in_their_own_scope() {
    let p = Prelude::standard().unwrap();
    let types = "struct R 'a {n:'a}\nstruct F 'f {v:'f int}";
    let valid = format!(
        "{types}
struct Holder {{v:F R}}
my ignore(x:F list)=0
my accept(x:R (vec float))=0
my blank:list (R (opt int))=[]
42"
    );
    assert_eq!(run(&valid), ["42"]);

    for body in [
        "my xs:list (R missing)=[]",
        "my f(x:R (opt missing))=42",
        "my f(x:R (vec missing))=42",
    ] {
        let src = format!("{types}\n{body}\n42");
        for err in [
            p.inspect_script(src.clone().into()).err().expect(body),
            p.compile_script(src.clone().into()).err().expect(body),
        ] {
            assert_eq!(err.cause, Cause::Unknown("missing".into()), "{body}");
            assert_eq!(&src[err.range], "missing");
        }
    }
    for body in [
        "pub f(x:ref _ R)=42",
        "my f ()=\n    my v:list (R (R bool int))=[]\n    1",
        r"pub f=\(x:F int) -> 0",
        "struct Holder {v:R (F bool)}",
    ] {
        let src = format!("{types}\n{body}\n42");
        for err in [
            p.inspect_script(src.clone().into()).err().expect(body),
            p.compile_script(src.into()).err().expect(body),
        ] {
            assert!(
                matches!(err.cause, Cause::InconsistentKinds { .. }),
                "{body}: {err:?}"
            );
        }
    }
}

#[test]
fn ordinary_inline_ascriptions_resolve_dormant_type_names() {
    let prelude = Prelude::standard().unwrap();
    for program in [
        "our p()=(1 as missing_type)",
        "our p()=(1 as missing_type int)",
        "our p()=([] as list (missing_type int))",
        "our p()=(1, 2) as (int, missing_type int)",
        "our p()=({x:1,} as {x:missing_type int})",
        "our p()={my unused=(1 as ((missing_type)));2}",
        r"our p=\()->(1 as missing_type)",
        "mod child:\n    our p()=(1 as missing_type)",
        "our p()=([] as list missing_type)",
        "our p()=([] as list (list missing_type))",
        "our p()=([] as array missing_type)",
        "our p()=(1, 2) as (int, missing_type)",
        "our p()=({x:1,y:2,} as {x:int,y:missing_type})",
        "our p()=((1, 2), 3) as ((int, missing_type), int)",
        "our p()=[] as list (int, missing_type)",
        "our p()=({x:1,y:[2],} as {x:int,y:list missing_type})",
        "our p()=({x:1,} as {x?:int,x:missing_type})",
    ] {
        let source = format!("my missing_type=10\n{program}\nsay 3");
        let start = source.rfind("missing_type").unwrap();
        for diagnostic in [
            prelude.compile_script(source.clone().into()).err().unwrap(),
            prelude.inspect_script(source.into()).err().unwrap(),
        ] {
            assert_eq!(
                diagnostic.cause,
                Cause::Unknown("missing_type".into()),
                "{program}"
            );
            assert_eq!(
                diagnostic.range,
                start..start + "missing_type".len(),
                "{program}"
            );
        }
    }
    for (program, spelling) in [
        ("our p()=(1 as int int)", "int int"),
        ("our p()=([] as list int bool)", "list int bool"),
        ("our p()=([] as list)", "list"),
    ] {
        let source = format!("{program}\nsay 3");
        for diagnostic in [
            prelude.compile_script(source.clone().into()).err().unwrap(),
            prelude.inspect_script(source.clone().into()).err().unwrap(),
        ] {
            assert_eq!(diagnostic.cause, Cause::Arity, "{program}");
            assert_eq!(source[diagnostic.range].trim(), spelling, "{program}");
        }
    }
    for source in [
        "type scalar=int\nour p()=(41 as scalar)+1\np()",
        "our p()=(41 as int)+1\np()",
    ] {
        assert_eq!(run(source), ["42"], "{source}");
    }
    for source in [
        "our p()=(1 as ((int)))\n3",
        "our f(x:vec float)=x\n3",
        "our f(x:mat float)=x\n3",
        "our p(x)=x as vec float\n3",
        "our p(x)=x as mat float\n3",
        "mod child:\n    pub type scalar=int\nour p()=(1 as child::scalar)\n3",
        "our p()=([] as list (list int))\n3",
        "our p()=(1, 2) as (int, int)\n3",
        "our p()=({x:1,y:2,} as {x:int,y:int})\n3",
        "our p()=({missing_type:1,} as {missing_type:int})\n3",
        "our p()=({x:1,} as {x:int,x:missing_type})\n3",
        "our p()=({x:1,} as {x:int,x?:missing_type})\n3",
        "our p()=(1,) as (int,)\n3",
        "type elem=list int\nour p()=([] as list elem)\n3",
        "type seq 'a=list 'a\nour p()=([] as seq int)\n3",
        "our p()=([] as std::data::list::list (list int))\n3",
        "our p()=([] as std::prelude::list int)\n3",
        "struct list 'e {f:()->['e] int}\nour p(x)=x as list 'e\n3",
        "struct int 'a {v:'a}\nour p(x)=x as int str\n3",
        "struct wrap 'f 'a {v:'f 'a}\nour f(x:wrap list int)=7\n3",
        "struct wrap 'f 'a {v:'f 'a}\nour p(x)=x as wrap list int\n3",
        "our f(x:'f 'a)=7\n3",
        "type seq 'a=list 'a\nour f(x:seq int)=7\n3",
        "mod owner:\n    pub struct box 'a {v:'a}\nuse owner::box as b\nour p(x)=x as b int\n3",
        "mod owner:\n    pub struct box 'a {v:'a}\nour p(x)=x as owner::box int\n3",
        "our p()=({x:1,} as {x:int,x:missing_type int})\n3",
        "our f(x:{a:int,a:missing_type int})=7\n3",
        "our f(x:{a:int,a:list (missing_type int)})=7\n3",
        "our f(x:{a:int,a:(int,missing_type int)})=7\n3",
    ] {
        assert_eq!(run(source), ["3"], "{source}");
    }
    for source in [
        "our p()=([] as list int)\np()",
        "our p()=([] as list (list int))\np()",
    ] {
        assert_eq!(run(source), ["[]"], "{source}");
    }
}

#[test]
fn unused_qualified_inline_heads_keep_the_namespace_check() {
    let prelude = Prelude::standard().unwrap();
    for (body, name, spelling) in [
        (
            "our p(x)=x as std::text::regex::captures int",
            "captures",
            "::captures",
        ),
        (
            "our p(x)=x as std::text::regex::absent int",
            "absent",
            "::absent",
        ),
        (
            "our p(x:std::text::regex::captures int)=x",
            "captures",
            "::captures",
        ),
        (
            "our p(x)=x as (int,std::text::regex::captures)",
            "captures",
            "::captures",
        ),
        (
            "our p(x)=x as std::text::path::of_bytes int",
            "of_bytes",
            "::of_bytes",
        ),
        (
            "our p(x)=x as std::text::path::absent int",
            "absent",
            "::absent",
        ),
        ("our p(x)=x as (int,absent::item)", "absent", "absent::item"),
        (
            "our p()=({x:1,} as {x:int,x:absent::item})",
            "absent",
            "absent::item",
        ),
        (
            "our p()=({x:1,} as {x:int,x:absent::item int})",
            "absent",
            "absent::item int",
        ),
        ("our p(x)=x as {a:absent::item}", "absent", "absent::item"),
        (
            "our p(x)=x as {a?:int,a:absent::item}",
            "absent",
            "absent::item",
        ),
        (
            "our p(x)=x as list (int,absent::item)",
            "absent",
            "absent::item",
        ),
        (
            "our p(x)=x as (int,std::control::var::absent)",
            "absent",
            "::absent",
        ),
        (
            "our p(x)=x as (int,std::data::list::absent)",
            "absent",
            "::absent",
        ),
        (
            "our p()=(1 as absent::item int)",
            "absent",
            "absent::item int",
        ),
        (
            "our p(x)=x as absent::ref _ int",
            "absent",
            "absent::ref _ int",
        ),
        (
            "our p()=([] as list (absent::item int))",
            "absent",
            "absent::item int",
        ),
        (
            "our p()=(1,2) as (int,absent::item int)",
            "absent",
            "absent::item int",
        ),
        (
            "our p()=({x:1,} as {x:absent::item int})",
            "absent",
            "absent::item int",
        ),
        (
            "our p()=({x:1,} as {x?:int,x:absent::item int})",
            "absent",
            "absent::item int",
        ),
        (
            "our p(x)=x as std::control::var::absent int",
            "absent",
            "::absent",
        ),
        (
            "our p(x)=x as std::data::list::absent int",
            "absent",
            "::absent",
        ),
        (
            "mod owner:\n    my struct box 'a {v:'a}\nour p(x)=x as owner::box int",
            "box",
            "::box",
        ),
        (
            "mod owner:\n    pub struct box 'a {v:'a}\nour p(x)=x as owner::missing int",
            "missing",
            "::missing",
        ),
        (
            "mod owner:\n    pub my box=3\nour p(x)=x as owner::box int",
            "box",
            "::box",
        ),
    ] {
        let source = format!("// 型 🦋\n{body}\nsay 3");
        for issue in [
            prelude.compile_script(source.clone().into()).err().unwrap(),
            prelude.inspect_script(source.clone().into()).err().unwrap(),
        ] {
            assert_eq!(issue.cause, Cause::Unknown(name.into()), "{source}");
            assert_eq!(source[issue.range].trim(), spelling, "{source}");
        }
    }
    for (body, root, expected) in [
        (
            "mod owner:\n    pub type scalar=int\nour p()=(1,2) as (int,owner::scalar)",
            "3",
            "3",
        ),
        (
            "mod std:\n    pub mod control:\n        pub mod var:\n            pub type scalar=int\nour p(x)=x as (int,std::control::var::scalar)",
            "3",
            "3",
        ),
        ("our p()=[] as std::data::list::list int", "p()", "[]"),
        ("our p(x)=x as std::control::var::ref _ int", "3", "3"),
        ("our p(x)=x as std::prelude::ref _ int", "3", "3"),
        (
            "mod std:\n    pub mod prelude:\n        pub struct ref 'a 'b {value:'b}\nour p(x)=x as std::prelude::ref int str",
            "3",
            "3",
        ),
        (
            "mod owner:\n    pub type seq 'a=list 'a\nour p()=[] as owner::seq int",
            "p()",
            "[]",
        ),
        (
            "mod owner:\n    pub struct box 'a {v:'a}\nour p(x)=x as owner::box int",
            "3",
            "3",
        ),
        (
            "mod owner:\n    struct box 'a {v:'a}\nour p(x)=x as owner::box int",
            "3",
            "3",
        ),
        (
            "role Container 'a:\n    type item\n    our a.get: item\nstruct box 'a {value:'a}\nimpl Container (box 'x):\n    type item='x\n    our b.get=b.value\nour read b = b.get",
            "read (box {value:42})",
            "42",
        ),
    ] {
        let source = format!("{body}\n{root}");
        assert_eq!(run(&source), [expected], "{source}");
    }
}

#[test]
fn unused_local_signatures_in_a_linked_file_keep_the_first_error() {
    let dir = tempfile::tempdir().unwrap();
    let main = dir.path().join("main.yu");
    let child = dir.path().join("child.yu");
    let source = "mod child;\nsay 1";
    let body = "our p()={my plain=42; my g(x:missing_type)=1; my y:later=2; plain}";
    fs::write(&main, source).unwrap();
    fs::write(&child, body).unwrap();
    let issue = Prelude::standard()
        .unwrap()
        .compile_at(source.into(), Some(&main), false)
        .err()
        .unwrap();
    assert_eq!(issue.cause, Cause::Unknown("missing_type".into()));
    assert_eq!(issue.source.as_deref(), Some(child.as_path()));
    assert_eq!(&body[issue.range], "missing_type");
}

#[test]
fn closed_structure_field_names_keep_the_declaring_file_and_scope() {
    let root = tempfile::tempdir().unwrap();
    let main = root.path().join("main.yu");
    let outer = root.path().join("o.yu");
    let child = root.path().join("p.yu");
    let source = "mod o;\nmod p;\nsay 1";
    fs::write(&main, source).unwrap();
    fs::write(&outer, "my struct hidden {n:int}").unwrap();
    let body = "our struct s {x:hidden}";
    fs::write(&child, body).unwrap();
    let library = Prelude::standard().unwrap();
    let issue = library
        .compile_at(source.into(), Some(&main), false)
        .err()
        .unwrap();
    assert_eq!(issue.cause, Cause::Unknown("hidden".into()));
    let start = body.find("hidden").unwrap();
    assert_eq!(issue.range, start..start + "hidden".len());
    assert_eq!(
        issue.source.as_deref().and_then(|p| p.file_name()).unwrap(),
        "p.yu"
    );

    for body in [
        "my struct hidden {n:int}\nour struct s {x:hidden}",
        "our struct s {x:hidden}\nmy struct hidden {n:int}",
        "our struct s {x:s}",
    ] {
        fs::write(&child, body).unwrap();
        let program = library
            .compile_at(source.into(), Some(&main), false)
            .unwrap_or_else(|issue| panic!("{body}: {issue:?}"));
        let mut output = Vec::new();
        program.run(&mut output, 64).unwrap();
        assert_eq!(output, b"1\n", "{body}");
    }
}

#[test]
fn generic_structure_fields_resolve_written_names_before_use() {
    let prelude = Prelude::standard().unwrap();
    for source in [
        "struct S 'a {extra:Missing,value:'a}\nour box x=S {extra:1,value:x}\nsay 1",
        "struct S 'a {value:'a, extra:array (list Missing)}",
        "struct S 'a {value:'a, f:('a,Missing) -> int}",
        "struct S 'a {f:list 'a -> Missing}",
        "struct S 'a {field:Missing 'a}",
        "struct S 'a {field:result 'a Missing}",
        "struct S 'a ('a,Missing)",
        "type S 'a with:\n    struct self {value:'a, extra:Missing}",
        "my Missing=1\nstruct S 'a {value:'a, extra:Missing}",
        "mod left:\n    my struct Missing {x:int}\nmod right:\n    our struct S 'a {value:'a,x:Missing}",
    ] {
        let start = source.rfind("Missing").unwrap();
        for issue in [
            prelude.compile_script(source.into()).err().expect(source),
            prelude.inspect_script(source.into()).err().expect(source),
        ] {
            assert_eq!(issue.cause, Cause::Unknown("Missing".into()), "{source}");
            assert_eq!(issue.range, start..start + "Missing".len(), "{source}");
        }
    }
}

#[test]
fn generic_structure_fields_keep_type_variables_and_late_bound_names() {
    for declarations in [
        "struct S 'a {value:'a, link:later 'a}\nstruct later 'b {x:'b}",
        "struct S 'a {value:'a, link:S 'a}",
        "struct S 'a {value:'a, link:later}\ntype later=int",
        "struct S 'a 'e {value:'a, run:'b -> ['e] 'b}",
        "struct S 'f 'a {x:'f 'a}\nstruct Pair 'a 'b {x:'a,y:'b}\nstruct Hold 'a {v:S (Pair int) 'a}",
        "mod inner:\n    our struct S 'a {value:'a, link:late}\n    my struct late {n:int}",
    ] {
        assert_eq!(
            run(&format!("{declarations}\n42")),
            ["42"],
            "{declarations}"
        );
    }
}

#[test]
fn structure_fields_check_qualified_names_in_their_own_module() {
    let lib = Prelude::standard().unwrap();
    for source in [
        "struct S {x:missing::T}",
        "struct S 'a {value:'a, link:list (missing::T)}",
        "mod outer:\n    our struct S 'a {f:'a -> missing::T}\nsay 1",
        "struct S 'a {value:'a, link:std::data::list::missing 'a}",
    ] {
        let checked = lib.inspect_script(source.into()).err().expect(source);
        let compiled = lib.compile_script(source.into()).err().expect(source);
        assert_eq!(checked, compiled, "{source}");
        assert_eq!(checked.cause, Cause::Unknown("missing".into()), "{source}");
        assert!(source[checked.range].contains("missing"), "{source}");
    }

    for source in [
        "struct S 'a {link:outer::T 'a}\nmod outer:\n    pub struct T 'b {n:'b}",
        "mod outer:\n    mod child:\n        pub struct T {n:int}\n    pub struct S 'a {value:'a, f:child::T}",
        "mod outer:\n    pub struct T {n:int}\nuse outer::T as known\nstruct S 'a {value:'a, f:known}",
        "struct S 'a {link:std::data::list::list 'a}",
    ] {
        assert_eq!(run(&format!("{source}\n42")), ["42"], "{source}");
    }
}

#[test]
fn ordinary_signature_names_preserve_type_variables_and_declarations() {
    for src in [
        "pub f(x:_)=x\npub id(x:'a):'a=x\nf 42\nid 42",
        "type scalar=int\npub f(x:scalar):scalar=x\nf 42\nf 42",
        "type scalar=int\npub f(x:list (scalar)):list scalar=x\n(f [42])[0]\n42",
        "pub f(x:list 'a):list 'a=x\n42\n42",
        "pub f(x:list _)=x\n(f [42])[0]\n42",
        "pub f(x:list ()):list ()=x\n42\n42",
        "mod child:\n    my type scalar=int\n    pub f(x:scalar):scalar=x\nchild::f 42\nchild::f 42",
        "mod geometry:\n    pub struct point { n:int }\nuse geometry::point as p\npub f(x:p):p=x\n(f (p {n:42,})).n\n42",
        "type packet={number:int}\npub f(p:packet):packet=p\n(f {number:42,}).number\n42",
        "use std::text::path::*\npub f(x:path):path=x\n42\n42",
        "use std::text::parse::*\npub f(x:char):char=x\n42\n42",
    ] {
        assert_eq!(run(src), ["42", "42"], "{src}");
    }
}

fn run(src: &str) -> Vec<String> {
    compile(src)
        .unwrap_or_else(|e| panic!("{src}: {e:?}"))
        .run(&mut Vec::new(), 100)
        .unwrap()
}

#[test]
fn private_product_bindings_keep_their_projections_after_linking() {
    for prefix in [
        "",
        "use std::window::*\n",
        "mod unused:\n    pub value = 0\n",
    ] {
        let src = format!(
            "{prefix}my (x, y) = (3, 4)\nmy {{left, right}} = {{left:x, right:y}}\nx\ny\nleft * 10 + right"
        );
        assert_eq!(run(&src), ["3", "4", "34"], "{src}");
        let duplicate = format!("{prefix}my (x, x) = (1, 2)");
        assert_eq!(
            compile(&duplicate).err().unwrap().cause,
            Cause::Duplicate("x".into())
        );
    }
}

#[test]
fn a_module_function_reads_both_fields_after_one_initializer() {
    let src = "mod m:
    pub combine n = n + x * 10 + y
    my (x, y) = (3, 4)
m::combine 8";
    assert_eq!(run(src), ["42"]);
}

#[test]
fn flat_scalar_range_alias_agrees_with_module_linking() {
    let scalar = "type range=int
pub keep(value:range):range=value";
    for prefix in ["", "mod unused:\n    pub value=0\n"] {
        let source = format!("{prefix}{scalar}\nkeep 42");
        let (script, types) = Prelude::standard()
            .unwrap()
            .inspect_script(source.into())
            .unwrap();
        assert!(types.contains(&("keep".into(), Some("int -> int".into()))));
        assert_eq!(script.run(&mut Vec::new(), 100).unwrap(), ["42"]);
        let negative = format!("{prefix}{scalar}\nkeep (1..3)");
        assert_eq!(
            compile(&negative).err().unwrap().cause,
            Cause::InconsistentTypes
        );
    }

    let local = "type range=int\nmy value:range=42\nvalue";
    assert_eq!(run(local), ["42"]);
    let grouped = "type range=bool
pub keep(value:(range,int)):(range,int)=value
keep (true,42)";
    assert_eq!(run(grouped), ["(true, 42)"]);

    // Record columns deliberately keep the bundled Range contract.
    let record = "type range=int
type fields={span:range}
pub keep(value:fields):fields=value
(keep {span:1..3,}).span";
    assert_eq!(
        run(record),
        ["range::within (bound::included 1, bound::included 3)"]
    );
}

#[test]
fn private_record_alias_fields_use_the_defining_scope() {
    let source = r#"type leaf = int
type common = {value:leaf}
mod flags:
    type leaf = bool
    type cell = {value:leaf}
    pub keep(p:cell):cell=p
mod numbers:
    type leaf = bool
    type cell = {item:common}
    type twice = cell
    pub keep(p:twice):twice=p
(flags::keep {value:true,}).value
(numbers::keep {item:{value:42,},}).item.value"#;
    assert_eq!(run(source), ["true", "42"]);

    let bad = source.replace("item:{value:42,}", "item:{value:false,}");
    assert_eq!(compile(&bad).err().unwrap().cause, Cause::InconsistentTypes);
    let hidden = "mod a:\n    my type secret={n:int}\npub f(p:secret)=p\n42";
    assert_eq!(
        compile(hidden).err().unwrap().cause,
        Cause::Unknown("secret".into())
    );
}

#[test]
fn unused_record_aliases_report_their_own_file() {
    let dir = std::env::temp_dir().join(format!("yu-module-record-alias-{}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    let _cleanup = Folder(dir.clone());
    let file = dir.join("entry.yu");
    let child = dir.join("helper.yu");
    let prelude = Prelude::standard().unwrap();
    let root = "mod helper;\n42";
    fs::write(&file, root).unwrap();
    for (code, cause, expected) in [
        (
            "type item = {tag:int,tag:int}",
            Cause::Duplicate("tag".into()),
            "tag:int",
        ),
        (
            "type item = {next:item}",
            Cause::Unsupported(yu_syntax::SyntaxKind::TypeExpression),
            "{next:item}",
        ),
    ] {
        fs::write(&child, code).unwrap();
        let err = prelude
            .compile_at(root.into(), Some(&file), false)
            .err()
            .unwrap();
        assert_eq!(err.source.as_deref(), Some(child.as_path()));
        assert_eq!(err.cause, cause);
        assert_eq!(code.get(err.range).map(str::trim), Some(expected));
    }
}

#[test]
fn case_imports_resolve_at_the_original_arm() {
    let src = "my n=100\nmod m:\n    my n=42\n    pub f x=case x: 1 -> n, _ -> 0\nm::f 1";
    assert_eq!(run(src), ["42"]);
    let src =
        "mod a:\n    pub n=42\nmod b:\n    pub n=10\nuse a::*\nuse b::*\ncase 1: 1 -> n, _ -> 0";
    assert_eq!(
        compile(src).err().unwrap().cause,
        Cause::Ambiguous("n".into())
    );
}

#[test]
fn lexical_parents_and_qualified_exports_are_distinct() {
    for src in [
        "my secret=41\nmod inner:\n    pub get=secret+1\ninner::get",
        "my a=2\nmod m:\n    our f x=x+a\nm::f 40",
        "mod m:\n    pub x=41\n    my x=0\nm::x + 1",
        "mod m:\n    pub mod n:\n        pub x=42\nm::n::x",
        "my a=41\nmod m:\n    pub a=a+1\nm::a",
        "mod m:\n    my a=1\n    pub f x y = a+x+y\nm::f 40 1",
    ] {
        assert_eq!(run(src), ["42"]);
    }
    assert_eq!(
        run("mod geometry:\n    pub origin=(0,0)\ngeometry::origin"),
        ["(0, 0)"]
    );
    for src in [
        "mod m:\n    my x=42\nm::x",
        "mod m:\n    my x=42\nuse m::x\nx",
        "mod m:\n    my mod n:\n        pub x=42\nm::n::x",
        "mod m:\n    my f x = missing x\n42",
    ] {
        assert!(
            matches!(compile(src).err().unwrap().cause, Cause::Unknown(_)),
            "{src}"
        );
    }
}

#[test]
fn linked_curried_scalar_results_are_checked_after_shadowing() {
    let lib = Prelude::standard().unwrap();
    let source = r#"mod child:
    pub f (x:int) (x:bool): bool = x
    pub alpha (x:int) (y:bool): bool = y
child::f ({say "first"; 1}) ({say "second"; true})
child::alpha 2 false"#;
    let (script, types) = lib.inspect_script(source.into()).unwrap();
    assert_eq!(
        types,
        [
            ("child::f".into(), Some("int -> bool -> bool".into())),
            ("child::alpha".into(), Some("int -> bool -> bool".into())),
        ]
    );
    let mut out = Vec::new();
    assert_eq!(script.run(&mut out, 32).unwrap(), ["true", "false"]);
    assert_eq!(out, b"first\nsecond\n");

    let wrong = r#"mod child:
    pub f (x:int) (x:bool): int = x
0"#;
    let issue = compile(wrong).err().unwrap();
    assert_eq!(issue.cause, Cause::InconsistentTypes);
    assert_eq!(issue.range.start, wrong.rfind("= x").unwrap() + 2);
    for source in [
        "mod child:\n    pub f(x:int,x:bool):bool=x\n0",
        "mod child:\n    pub f (x:int) (x:bool):bool = if x: true else: f 0 true\n0",
        "mod child:\n    pub f (x:int) (x:bool):bool = g 0\n    pub g (z:int):bool = f z true\n0",
        "mod child:\n    pub f() = {my g (x:int) (x:bool):bool=x; g 1 true}\nchild::f()",
    ] {
        assert_eq!(
            compile(source).err().unwrap().cause,
            Cause::Duplicate("x".into()),
            "{source}",
        );
    }
}

#[test]
fn file_module_curried_scalar_results_use_the_original_binding() {
    let dir = std::env::temp_dir().join(format!("yu-file-curried-scalar-{}", std::process::id()));
    fs::create_dir_all(&dir).unwrap();
    let _cleanup = Folder(dir.clone());
    let file = dir.join("child.yu");
    let entry = dir.join("main.yu");
    let src = "mod child;\nchild::f 1 true";
    fs::write(&entry, src).unwrap();
    fs::write(&file, "pub f (x:int) (x:bool):bool = x").unwrap();
    let lib = Prelude::standard().unwrap();
    assert_eq!(
        lib.compile_at(src.into(), Some(&entry), false)
            .unwrap()
            .run(&mut Vec::new(), 16)
            .unwrap(),
        ["true"]
    );
    let output = Command::new(env!("CARGO_BIN_EXE_yulang"))
        .args(["check", "--types-full"])
        .arg(&entry)
        .output()
        .unwrap();
    assert!(output.status.success(), "{:?}", output);
    assert_eq!(output.stdout, b"child::f: int -> bool -> bool\n");

    let dormant = "mod child;\n0";
    let wrong = "pub f (x:int) (x:bool):int = x";
    fs::write(&file, wrong).unwrap();
    let issue = lib
        .compile_at(dormant.into(), Some(&entry), false)
        .err()
        .unwrap();
    assert_eq!(issue.cause, Cause::InconsistentTypes);
    assert_eq!(issue.source.as_deref(), Some(file.as_path()));
    assert_eq!(&wrong[issue.range], "x");
}

#[test]
fn transitive_initialization_across_modules_uses_the_ordinary_graph() {
    assert_eq!(run("my a=m::f 41\nmod m:\n    pub f x=x+1\na"), ["42"]);
    let src = "my answer=m::f 40\nmod m:\n    pub f x=x+offset\n    my offset=1+1\nanswer";
    assert_eq!(
        compile(src).err().unwrap().cause,
        Cause::BeforeInitialization("offset".into())
    );
    assert_eq!(
        run("mod m:\n    pub f x=x+offset\n    my offset=1+1\nm::f 40"),
        ["42"]
    );
}

#[test]
fn imports_preserve_identity_and_report_ambiguity_at_use() {
    let src = "mod a:\n    pub x=41\nmod b:\n    pub x=12\nuse a::*\nuse b::*\n";
    assert_eq!(run(&format!("{src}my ok=42\nok")), ["42"]);
    assert_eq!(run(&format!("{src}my x=42\nx")), ["42"]);
    assert_eq!(run(&format!("{src}use a::x as other\nother+1")), ["42"]);
    assert_eq!(run(&format!("{src}use a::x\nx+1")), ["42"]);
    assert_eq!(
        compile(&format!("{src}x")).err().unwrap().cause,
        Cause::Ambiguous("x".into())
    );
    assert_eq!(run("mod a:\n    pub x=42\nuse a::*\nuse a::*\nx"), ["42"]);
}

#[test]
fn reexported_constructor_aliases_follow_the_lexical_scope() {
    let src = r#"mod numbers:
    pub struct cell {x: int}
mod flags:
    pub struct cell {y: bool}
mod left:
    pub use numbers::cell as item
mod right:
    pub use flags::cell as item
mod a:
    use left::*
    pub read x = (item {x: x}).x
    pub call item = item 40
mod b:
    use right::item as build
    pub read y = (build {y: y}).y
(a::read 42, b::read true, a::call (\x -> x + 1))"#;
    assert_eq!(run(src), ["(42, true, 41)"]);
}

#[test]
fn a_constructor_probe_preserves_an_ambiguous_value_at_its_use() {
    let src = "mod one:
    pub target x = x + 1
mod two:
    pub target x = x + 2
struct unrelated {n: int}
use one::*
use two::*
my sample () = target 0
sample ()";
    for import in ["", "use std::prelude::ref as pointer"] {
        let text = format!("{import}\n{src}");
        let err = compile(&text).err().unwrap();
        let start = text.rfind("target").unwrap();
        assert_eq!(err.cause, Cause::Ambiguous("target".into()));
        assert_eq!(err.range, start..start + "target".len());
        assert_eq!(
            run(&text.replace("use one::*", "use one::{target, *}")),
            ["1"]
        );
    }
}

#[test]
fn grouped_star_prefers_only_the_explicit_destinations_in_either_order() {
    let modules = "mod a:\n    pub x=40\n    pub y=1\n    pub extra=1\nmod b:\n    pub x=0\n    pub y=7\n    pub z=8\n";
    for group in ["*, x, y as z", "x, *, y as z", "x, y as z, *"] {
        for imports in [
            format!("use a::{{{group}}}\nuse b::*"),
            format!("use b::*\nuse a::{{{group}}}"),
        ] {
            let src = format!("{modules}{imports}\n");
            assert_eq!(run(&format!("{src}x+z+extra")), ["42"]);
            assert_eq!(
                compile(&format!("{src}y")).err().unwrap().cause,
                Cause::Ambiguous("y".into())
            );
        }
    }
    for bad in ["use b::x", "use b::z as x", "my x=0"] {
        assert_eq!(
            compile(&format!("{modules}use a::{{*, x}}\n{bad}\nx"))
                .err()
                .unwrap()
                .cause,
            Cause::Duplicate("x".into())
        );
    }
    assert_eq!(
        run(&format!("{modules}use a::{{x,*}}\nmy y=2\nx+y")),
        ["42"]
    );
    assert_eq!(
        compile(&format!("{modules}use a::{{*, absent}}\nx"))
            .err()
            .unwrap()
            .cause,
        Cause::Unknown("absent".into())
    );
}

#[test]
fn grouped_star_reexports_resolve_to_the_original_declarations() {
    let src = "mod a:\n    pub x=40\n    pub y=1\nmod b:\n    pub x=0\nmod c:\n    pub use b::*\n    pub use a::{*, x, y as z}\nc::x+c::y+c::z";
    assert_eq!(run(src), ["42"]);
}

#[test]
fn grouped_star_opens_the_library_and_binds_its_aliases() {
    let src = "use std::data::list::{first, *, last as final_value}\n(first [1], last [1,2], final_value [1,2])";
    // Compare the same opt values to separate imports. The command-line
    // renderer and the script host qualify opt constructors differently.
    let separate = "use std::data::list::*\nuse std::data::list::first\nuse std::data::list::last as final_value\n(first [1], last [1,2], final_value [1,2])";
    assert_eq!(run(src), run(separate));
}

#[test]
fn prelude_constructors_participate_in_globs_after_local_and_explicit_names() {
    let src = "mod names:\n    pub ok=1\n    pub err=2\nuse names::*\n";
    assert_eq!(run(&format!("{src}my answer=42\nanswer")), ["42"]);
    for name in ["ok", "err"] {
        assert_eq!(
            compile(&format!("{src}{name}")).err().unwrap().cause,
            Cause::Ambiguous(name.into())
        );
    }
    assert_eq!(run(&format!("{src}use names::ok\nok")), ["1"]);
    assert_eq!(run(&format!("{src}my err=4\nerr")), ["4"]);
    assert_eq!(run(&format!("{src}names::err")), ["2"]);
    assert_eq!(run(&format!("{src}my fail n=n+1\nfail 41")), ["42"]);
}

#[test]
fn ordinary_execution_skips_test_modules_and_test_execution_runs_both() {
    let lib = Prelude::standard().unwrap();
    let src = "mod test named:\n    my t = say 1\n    my passing = assert true\nmod test:\n    my t = say 2\n    my anon = assert true\n42";
    let mut output = Vec::new();
    assert_eq!(compile(src).unwrap().run(&mut output, 10).unwrap(), ["42"]);
    assert!(output.is_empty());
    let test = lib.compile_at(src.into(), None, true).unwrap();
    assert_eq!(test.run(&mut output, 10).unwrap(), ["42"]);
    assert_eq!(output, b"1\n2\n");
    let failing = "mod test:\n    my bad = assert false\n42";
    assert_eq!(run(failing), ["42"]);
    assert!(
        matches!(lib.compile_at(failing.into(),None,true).unwrap().run(&mut Vec::new(),10),
        Err(RunError::Abort(msg)) if &*msg=="assertion failed")
    );
}

struct Folder(PathBuf);
impl Drop for Folder {
    fn drop(&mut self) {
        fs::remove_dir_all(&self.0).unwrap();
    }
}

#[test]
fn implicit_paths_remain_available_unless_a_module_shadows_them() {
    for prefix in ["", "    pub apply f x = f x\n"] {
        let src = format!(
            "mod m:
{prefix}    pub wrap x = opt::just x
    pub emit x = out::write x
    pub ok x = result::ok x
m::wrap 1
m::emit \"done\"
m::ok 2"
        );
        let mut output = Vec::new();
        assert_eq!(
            compile(&src).unwrap().run(&mut output, 100).unwrap(),
            ["opt::just 1", "()", "result::ok 2"]
        );
        assert_eq!(output, b"done");
    }
    assert_eq!(
        run("mod opt:
    pub just x = x
mod m:
    pub apply f x = f x
    pub demo x = opt::just x
m::demo 11"),
        ["11"]
    );
}

#[test]
fn imports_use_the_same_lexical_module_as_qualified_references() {
    let local = "mod std:
    pub mod data:
        pub mod list:
            pub first xs = 99
";
    assert_eq!(
        run(&format!(
            "{local}use std::data::list::{{first as get}}
use std::data::list::*
mod front:
    pub use std::data::list::first as take
(std::data::list::first [7], get [7], first [7], front::take [7])"
        )),
        ["(99, 99, 99, 99)"]
    );
    let import = "use std::data::list::first as get
get [7]";
    for (source, missing) in [
        (local.replace("pub first", "my first"), "first"),
        (local.replace("pub first", "pub other"), "first"),
        (local.replace("pub mod list", "my mod list"), "list"),
        (local.replace("pub mod data", "pub mod other"), "data"),
    ] {
        let source = format!("{source}{import}");
        assert_eq!(
            compile(&source).err().unwrap().cause,
            Cause::Unknown(missing.into()),
            "{source}"
        );
    }

    // Linked scripts without a local std still use the bundled module.
    assert_eq!(
        run(&format!(
            "mod unrelated:
    pub marker = 1
{import}"
        )),
        ["opt::just 7"]
    );
    // A normally pre-opened glob still opens the selected local module.
    assert_eq!(
        run("mod std:
    pub mod control:
        pub mod flow:
            pub keep() = 77
use std::control::flow::*
keep()"),
        ["77"]
    );
    // An imported ordinary function must not become an effect request.
    assert_eq!(
        run("mod std:
    pub mod control:
        pub mod nondet:
            pub branch() = 37
use std::control::nondet::branch as choose
choose()"),
        ["37"]
    );
}

#[test]
fn a_local_glob_does_not_install_bundled_helpers() {
    let local = "mod std:
    pub mod text:
        pub mod parse:
            pub local() = 37
use std::text::parse::*
";
    assert_eq!(run(&format!("{local}local()")), ["37"]);
    assert_eq!(
        compile(&format!("{local}word()")).err().unwrap().cause,
        Cause::Unknown("word".into())
    );
    assert_eq!(
        run("use std::text::parse::*
our parse_word() = word()
37"),
        ["37"]
    );
}

#[test]
fn ordered_inspection_uses_export_names_in_declaration_order() {
    let src = "mod a:
    our n = 21
    my n = true
    pub id x = x
    my mod concealed:
        pub q = 1
    pub mod inner:
        pub n = 0
our foo = a::id a::n
foo";
    let (script, types) = Prelude::standard()
        .unwrap()
        .inspect_script(src.into())
        .unwrap();
    assert_eq!(
        types,
        [
            ("a::n".into(), Some("int".into())),
            ("a::id".into(), Some("'a -> 'a".into())),
            ("a::inner::n".into(), Some("int".into())),
            ("foo".into(), Some("int".into())),
        ]
    );
    assert_eq!(script.run(&mut Vec::new(), 100).unwrap(), ["21"]);
}

#[test]
fn linked_headers_precede_initializers_but_computations_stay_ordered() {
    let lib = Prelude::standard().unwrap();
    let (script, types) = lib
        .inspect_script(
            "our f h y = m::go h y
our sep = true
mod m:
    pub go g x = g x
my id x = x
f id 4"
                .into(),
        )
        .unwrap();
    let apply = "('a -> ['e] 'b) -> 'a -> ['e] 'b";
    assert_eq!(
        types,
        [
            ("f".into(), Some(apply.into())),
            ("sep".into(), Some("bool".into())),
            ("m::go".into(), Some(apply.into())),
        ]
    );
    assert_eq!(script.run(&mut Vec::new(), 100).unwrap(), ["4"]);
    assert_eq!(
        run("our value = m::apply id 2
mod m:
    pub apply f x = f x
my id x=x
value"),
        ["2"]
    );
    let (script, types) = lib
        .inspect_script(
            "mod m:
    pub f x y = n
    my n=20+22
my first = m::f 0 0
first"
                .into(),
        )
        .unwrap();
    assert_eq!(types, [("m::f".into(), Some("any -> any -> int".into()))]);
    assert_eq!(script.run(&mut Vec::new(), 100).unwrap(), ["42"]);
}

#[test]
fn imported_functions_wait_for_computed_slots_even_when_unused() {
    let dir = tempfile::tempdir().unwrap();
    let entry = dir.path().join("entry.yu");
    let child = dir.path().join("late.yu");
    let src = "use mod late::*\nsay (least [4.0,3.0,7.0],bump 39)";
    let code = r#"pub least(xs: list float) = xs.fold xs[0] (\a x -> if x < a: x else: a)
pub bump x = x+seed
my seed = {say "seed"; 1+2}
my pair = {say "pair"; (1,2)}
"#;
    let lib = Prelude::standard().unwrap();
    let build = || lib.compile_at(src.into(), Some(&entry), false);
    fs::write(&entry, src).unwrap();
    fs::write(&child, code).unwrap();
    let mut out = Vec::new();
    build().unwrap().run(&mut out, 100).unwrap();
    assert_eq!(out, b"seed\npair\n(3.0, 42)\n");

    for (body, span) in [("pair", "pair"), (r#""wrong""#, r#""wrong""#)] {
        let changed = format!("{code}my unused (x: int): int = {body}");
        fs::write(&child, &changed).unwrap();
        let err = build().err().unwrap();
        assert_eq!(err.cause, Cause::InconsistentTypes);
        assert_eq!(err.source.as_deref(), Some(child.as_path()));
        assert_eq!(&changed[err.range], span);
    }
}

#[test]
fn imported_file_schemes_and_errors_keep_the_declaration_site() {
    let dir = std::env::temp_dir().join(format!("yu-module-rows-{}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    let _cleanup = Folder(dir.clone());
    let file = dir.join("entry.yu");
    let helper = dir.join("helper.yu");
    let src = "act ask:
    our get: () -> int
mod helper;
use helper::apply as invoke
our read x = invoke helper::fetch x
catch read 1: ask::get(), k -> 22";
    let code = "pub apply f x = f x\npub fetch x = ask::get()\n";
    fs::write(&file, src).unwrap();
    fs::write(&helper, code).unwrap();
    let view = Command::new(env!("CARGO_BIN_EXE_yulang"))
        .args(["check", "--types"])
        .arg(&file)
        .output()
        .unwrap();
    assert!(view.status.success(), "{:?}", view.stderr);
    assert_eq!(view.stdout, b"helper::apply: ('a -> ['e] 'b) -> 'a -> ['e] 'b\nhelper::fetch: any -> [ask] int\nread: any -> [ask] int\n");
    let lib = Prelude::standard().unwrap();
    let build = || lib.compile_at(src.into(), Some(&file), false);
    assert_eq!(build().unwrap().run(&mut Vec::new(), 100).unwrap(), ["22"]);
    for (body, cause, span) in [
        ("typo f x", Cause::Unknown("typo".into()), "typo"),
        (
            "if 1: f x else: x",
            Cause::InconsistentTypes,
            "if 1: f x else: x",
        ),
    ] {
        let child = format!("{code}pub bad f x = {body}");
        fs::write(&helper, &child).unwrap();
        let error = build().err().unwrap();
        assert_eq!(error.cause, cause);
        assert_eq!(error.source.as_deref(), Some(helper.as_path()));
        assert_eq!(&child[error.range], span);
    }
    for signature in [
        "pub bad(x: missing)=x",
        "pub bad(x): missing=x",
        r"pub bad=\(x: missing) -> x",
    ] {
        let child = format!("{code}{signature}");
        fs::write(&helper, &child).unwrap();
        let error = build().err().unwrap();
        assert_eq!(error.cause, Cause::Unknown("missing".into()));
        assert_eq!(error.source.as_deref(), Some(helper.as_path()));
        assert_eq!(&child[error.range], "missing");
    }
}

#[test]
fn child_files_load_relative_to_their_parent_and_keep_diagnostic_origins() {
    let dir = std::env::temp_dir().join(format!("yu-module-test-{}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    let _cleanup = Folder(dir.clone());
    let file = dir.join("entry.yu");
    let flat = dir.join("helper.yu");
    let nested = dir.join("helper/mod.yu");
    let src = "my secret=41\nmod helper;\nhelper::answer";
    fs::write(&file, src).unwrap();
    let lib = Prelude::standard().unwrap();
    let build = || lib.compile_at(src.into(), Some(&file), false);
    assert!(
        matches!(build().err().unwrap().cause,Cause::ModuleLoad(e) if matches!(*e,ModuleError::Missing(..)))
    );
    fs::create_dir(dir.join("helper")).unwrap();
    fs::write(&flat, "pub answer=secret+1").unwrap();
    let cli = |args: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_yulang"))
            .args(args)
            .arg(&file)
            .output()
            .unwrap()
    };
    assert_eq!(cli(&["run", "--print-roots"]).stdout, b"run roots [42]\n");
    fs::write(&nested, "pub answer=42").unwrap();
    assert!(
        matches!(build().err().unwrap().cause,Cause::ModuleLoad(e) if matches!(*e,ModuleError::Conflict(..)))
    );
    fs::remove_file(&flat).unwrap();
    assert_eq!(build().unwrap().run(&mut Vec::new(), 10).unwrap(), ["42"]);
    for code in [
        "pub answer = true+1",
        "pub answer = missing",
        "my helper x y = x\npub answer = true+1",
        "my helper x y = x\npub answer = missing",
    ] {
        fs::write(&nested, code).unwrap();
        let err = build().err().unwrap();
        assert_eq!(err.source.as_deref(), Some(nested.as_path()));
        let error = cli(&["check"]);
        assert!(!error.status.success());
        assert!(String::from_utf8_lossy(&error.stderr).contains("helper/mod.yu"));
    }
    fs::write(&file, "mod test:\n    my bad=assert false\n42").unwrap();
    assert!(cli(&["run"]).status.success());
    let test = cli(&["test"]);
    assert!(!test.status.success());
    assert!(String::from_utf8_lossy(&test.stderr).contains("assertion failed"));
}

#[test]
fn use_mod_loads_the_head_and_imports_from_the_loaded_scope() {
    let dir = std::env::temp_dir().join(format!("yu-use-mod-{}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    let _cleanup = Folder(dir.clone());
    let file = dir.join("entry.yu");
    fs::create_dir(dir.join("math")).unwrap();
    fs::write(
        dir.join("math.yu"),
        "pub mod consts;\npub x=consts::base+2\nmy hidden=0",
    )
    .unwrap();
    fs::write(dir.join("math/consts.yu"), "pub base=40").unwrap();
    fs::create_dir(dir.join("render")).unwrap();
    fs::write(dir.join("render/mod.yu"), "pub describe x=x").unwrap();
    let lib = Prelude::standard().unwrap();
    let load = |s: &str| lib.inspect_at(s.into(), Some(&file));
    for src in [
        "use mod math::*\nuse mod render::*\ndescribe x",
        "mod math;\nuse math::*\nmod render;\nuse render::*\ndescribe x",
        "use mod math::consts::base as n\nn+2",
        "use mod math::{x as answer}\nanswer",
        "use mod math::* without x\nmath::x",
    ] {
        let (script, types) = load(src).unwrap();
        assert!(types.contains(&("math::x".into(), Some("int".into()))));
        assert_eq!(script.run(&mut Vec::new(), 32).unwrap(), ["42"]);
    }
    assert_eq!(
        load("use mod math::*\nhidden").err().unwrap().cause,
        Cause::Unknown("hidden".into())
    );
    assert!(
        matches!(load("use mod absent::*").err().unwrap().cause, Cause::ModuleLoad(e) if matches!(*e, ModuleError::Missing(..)))
    );
    assert_eq!(
        load("use mod math::* without x\nx").err().unwrap().cause,
        Cause::Unknown("x".into())
    );
    fs::write(dir.join("math/mod.yu"), "pub x=0").unwrap();
    assert!(
        matches!(load("use mod math::*").err().unwrap().cause, Cause::ModuleLoad(e) if matches!(*e, ModuleError::Conflict(..)))
    );
}

#[test]
fn standard_reexports_preserve_the_original_declarations() {
    let src = "use std::control::var::*\nuse std::control::var::*\n{\n    my $x = 1\n    &x = $x + 1\n    $x\n}";
    assert_eq!(run(src), ["2"]);
    assert!(
        Prelude::load("".into())
            .unwrap()
            .compile_script("use std::control::var::*\n1".into())
            .is_err()
    );
    assert!(compile("use std::control::var::*\nref_update::update 1").is_err());
    assert_eq!(
        run("mod m:\n    use std::control::var::*\n    pub n=42\nm::n"),
        ["42"]
    );
    assert_eq!(
        run("use std::data::opt::*\nuse std::data::opt::opt::*\njust 1"),
        run("opt::just 1")
    );
    assert_eq!(
        run("use std::data::result::result::*\nresult::ok 1"),
        run("result::ok 1")
    );
    let mut out = Vec::new();
    compile("use std::io::*\nuse std::io::console::*\nprintln \"a\"\nstd::io::println \"b\"")
        .unwrap()
        .run(&mut out, 100)
        .unwrap();
    assert_eq!(out, b"a\nb\n");
}

#[test]
fn layout3_reexports_preserve_points_and_errors_across_modules() {
    let src = r#"use std::mark::layout3::*
use std::mark::layout3::frame::{point3 as position,layout_error as issue}
use std::mark::layout3::sweep::station3 as row
my section(p:position) = row {position:p,width:3,thickness:2}
my knots = [section(xyz 0 0 0),section(xyz 3 0 4)]
my make() =
    my sweep = follow3 "cord" world3.back knots 2
    my form = sweep_mesh3 sweep 8 true
    (builtin::length form.vertices,builtin::length form.faces)
case (issue::wrap: make()):
    ok sizes -> sizes
    err e -> builtin::abort e.show
case (layout_error::wrap: follow3 "axis" (xyz 3 0 4) knots 1):
    err (issue::parallel name) -> name == "axis"
    _ -> false"#;
    assert_eq!(run(src), ["(24, 18)", "true"]);
}

#[test]
fn layout3_reexports_keep_the_same_drawing_mark_through_a_camera_move() {
    let src = r#"use std::mark::layout3::*
use std::mark::layout3::views::mark2 as spot
use std::mark::layout3::camera::image3 as sample
my shot() =
    my eye = xyz 10 0 4
    my frame = lens3 "scene" (xyz 0 (-70) 0) (xyz 0 0 0) world3.up 50
    my target = sample {mark:spot {u:5,v:(-2)},depth:100}
    my start = pin_lens3 "eye" frame eye target
    my end = retreat_pinned3 "height" start 24 16 eye [xyz 0 0 28]
    my hit:image3 = project_lens3 "eye" end eye
    (hit.mark.u == 5,hit.mark.v == (-2),hit.depth == 200)
case (layout_error::wrap: shot()):
    ok result -> result
    err e -> builtin::abort e.show"#;
    assert_eq!(run(src), ["(true, true, true)"]);
}

#[test]
fn layout3_reexports_reduce_whole_sections_and_keep_drawing_marks() {
    let src = r#"use std::mark::layout3::*
use std::mark::layout3::mesh::simplify_rows3 as reduce
my outline() =
    my t = [0.0,1.0,3.0,4.0]
    my rows = t.map: \z -> [xyz 0 0 z,xyz 2 0 z]
    my first = simplify_rows3 "edge" t rows [] 0
    my next = reduce "pin" t rows [2] 0
    (first,next)
case (layout_error::wrap: outline()):
    ok result -> result
    err e -> builtin::abort e.show"#;
    assert_eq!(run(src), ["([0, 3], [0, 2, 3])"]);
}

#[test]
fn standard_list_methods_and_qualified_calls_reopen_the_same_element() {
    let (script, types) = Prelude::standard()
        .unwrap()
        .inspect_script(
            r#"use std::data::list::{first as read}
our left xs = read xs
our right xs = std::data::list::last xs
our wrapped (xs: list str) = xs.first
my empty: list int = []
(left empty, empty.last, right [1,2], wrapped ["a","b"], [true].last)"#
                .into(),
        )
        .unwrap();
    assert_eq!(
        types,
        [
            ("left".into(), Some("list 'a -> opt 'a".into())),
            ("right".into(), Some("list 'a -> opt 'a".into())),
            ("wrapped".into(), Some("list str -> opt str".into())),
        ]
    );
    assert_eq!(
        script.run(&mut Vec::new(), 100).unwrap(),
        [r#"(opt::nil, opt::nil, opt::just 2, opt::just "a", opt::just true)"#]
    );
    assert!(compile("our wrong()=builtin::length 1").is_err());
}

#[test]
fn result_helpers_share_constructors_and_propagate_errors_without_calling_back() {
    let src = r#"use std::data::result::{unwrap_or, map}
my r = map (ok 1) (\n -> n+1)
my bad = (result::err false).map (\n -> builtin::abort "called")
my pass = (err "bad").and_then (\n -> builtin::abort "called")
(unwrap_or r 4, bad, pass, std::data::result::and_then r (\n -> ok (n+2)), bad.unwrap_or 42)"#;
    assert_eq!(
        run(src),
        [r#"(2, result::err false, result::err "bad", result::ok 4, 42)"#]
    );
}

#[test]
fn integer_helpers_use_signed_arbitrary_precision_remainders() {
    let src = r#"use std::int::*
our residue x y = std::int::mod x y
our same x y = eq x y
(residue 9 4, mod (-9) 4, mod 9 (-4), mod 100000000000000000000000000003 10,
    same 7 7, std::int::lt 1 2, std::int::le 2 2, std::int::gt 2 1, std::int::ge 1 1,
    std::int::mul (std::int::add 2 1) (std::int::sub 8 2))"#;
    let (script, types) = Prelude::standard()
        .unwrap()
        .inspect_script(src.into())
        .unwrap();
    assert_eq!(
        types,
        [
            ("residue".into(), Some("int -> int -> int".into())),
            ("same".into(), Some("int -> int -> bool".into())),
        ]
    );
    assert_eq!(
        script.run(&mut Vec::new(), 100).unwrap(),
        ["(1, -1, 1, 3, true, true, true, true, true, 18)"]
    );
    assert!(
        matches!(compile("std::int::mod 7 0").unwrap().run(&mut Vec::new(),100),Err(RunError::Abort(msg)) if &*msg=="division by zero")
    );
    assert!(compile("our invalid x=std::int::mod x false").is_err());
}

#[test]
fn imported_operations_keep_their_act_and_lexical_scope() {
    let src = "use std::control::nondet::{branch as flip}\nour choose() = flip()\nour decisions() = (flip()).list\n(decisions(), (flip()).list)";
    let (script, types) = Prelude::standard()
        .unwrap()
        .inspect_script(src.into())
        .unwrap();
    assert_eq!(
        types,
        [
            ("choose".into(), Some("() -> [nondet] bool".into())),
            ("decisions".into(), Some("() -> list bool".into())),
        ]
    );
    assert_eq!(
        script.run(&mut Vec::new(), 100).unwrap(),
        ["([true, false], [true, false])"]
    );
    assert_eq!(
        run("use std::control::nondet::*\nmy branch()=42\nbranch()"),
        ["42"]
    );
    assert_eq!(
        run("mod m:\n    use std::control::nondet::*\n    pub b()=branch()\n(m::b()).list"),
        ["[true, false]"]
    );
    assert!(
        matches!(compile("branch()").err().unwrap().cause, Cause::Unknown(name) if name=="branch")
    );
}

#[test]
fn qualified_operation_arms_resolve_public_reexports() {
    let target = "catch std::control::nondet::branch():";
    for operation in [
        "nondet::branch",
        "std::control::nondet::nondet::branch",
        "std::control::nondet::branch",
    ] {
        let source = format!("{target}\n    {operation}(), k -> k true");
        assert_eq!(run(&source), ["true"]);
    }
    for name in ["missing::nondet::branch", "std::control::nondet::guard"] {
        let source = format!("{target}\n    {name}(), k -> k true");
        assert!(matches!(
            compile(&source).err().unwrap().cause,
            Cause::Unknown(_)
        ));
    }
    let named = "my take(a:[nondet] _) = catch a:
    std::control::nondet::branch(), k -> k true
take (std::control::nondet::branch())";
    assert_eq!(run(named), ["true"]);
    let different_act = r#"act nondet:
    our branch: () -> bool
catch (catch std::control::nondet::branch():
    nondet::branch(), k -> k false):
    std::control::nondet::branch(), k -> k true"#;
    assert_eq!(run(different_act), ["true"]);
}

#[test]
fn qualified_operation_arms_follow_renamed_exports() {
    let front = "mod front:
    pub use std::control::nondet::branch as choose
";
    for source in [
        format!(
            "{front}catch front::choose():
    front::choose(), k -> k true"
        ),
        format!(
            "{front}our take(a: [nondet] _) = catch a:
    front::choose(), k -> k true
take(front::choose())"
        ),
        format!(
            "{front}mod back:
    pub use front::choose as quoted
catch back::quoted():
    back::quoted(), k -> k true"
        ),
        format!(
            "{}catch nondet::choose():
    nondet::choose(), k -> k true",
            front.replace("mod front", "mod nondet")
        ),
    ] {
        assert_eq!(run(&source), ["true"]);
    }

    let target = "catch std::control::nondet::branch():
    front::choose(), k -> k true";
    for (source, cause) in [
        (
            front.replace("pub use", "use"),
            Cause::Unknown("choose".into()),
        ),
        (
            front.replace("::branch", "::guard"),
            Cause::Unknown("front".into()),
        ),
        (
            String::from("mod front:\n    pub choose() = false\n"),
            Cause::InvalidHandler,
        ),
    ] {
        assert_eq!(
            compile(&format!("{source}{target}")).err().unwrap().cause,
            cause,
            "{source}"
        );
    }
}

#[test]
fn qualified_operation_arms_do_not_bypass_lexical_modules() {
    for (module, path) in [
        (
            "mod nondet:
    pub branch() = false",
            "nondet::branch",
        ),
        (
            "mod std:
    pub mod control:
        pub mod nondet:
            pub mod nondet:
                pub branch() = false",
            "std::control::nondet::nondet::branch",
        ),
    ] {
        assert_eq!(run(&format!("{module}\n{path}()")), ["false"]);
        let source = format!("{module}\ncatch nondet::branch():\n    {path}(), k -> k true");
        let error = compile(&source).err().unwrap();
        assert_eq!(error.cause, Cause::InvalidHandler);
        assert!(source[error.range].trim().ends_with("branch"));
    }

    let source = "mod nondet:
    pub use std::control::nondet::branch
catch std::control::nondet::branch():
    nondet::branch(), k -> k true";
    assert_eq!(run(source), ["true"]);
    for other in ["guard", "reject"] {
        let wrong = source.replace(
            "pub use std::control::nondet::branch",
            &format!("pub use std::control::nondet::{other} as branch"),
        );
        assert_eq!(compile(&wrong).err().unwrap().cause, Cause::InvalidHandler);
    }
    let missing = source.replace(
        "pub use std::control::nondet::branch",
        "pub other() = false",
    );
    assert_eq!(
        compile(&missing).err().unwrap().cause,
        Cause::Unknown("branch".into())
    );

    let private_scope = "mod inner:
    mod nondet:
        pub branch() = false
    pub local() = nondet::branch()
inner::local()
catch std::control::nondet::branch():
    nondet::branch(), k -> k true";
    assert_eq!(run(private_scope), ["false", "true"]);
}

#[test]
fn standard_range_functions_preserve_endpoints_and_open_traversal() {
    let src = r#"use std::data::range::*
our span x y = range x y
my stop xs = sub::sub:
    for x in xs: return x
    100
([..span 2 5], [..inclusive 2 5], [..exclusive 2 5], [..from_exclusive_to_inclusive 2 5], [..to_included 2], [..to_excluded 2], stop (full()), stop (from_included 8), stop (std::data::range::from_excluded 8))"#;
    let (script, types) = Prelude::standard()
        .unwrap()
        .inspect_script(src.into())
        .unwrap();
    assert_eq!(types, [("span".into(), Some("int -> int -> range".into()))]);
    assert_eq!(
        script.run(&mut Vec::new(), 100).unwrap(),
        ["([2, 3, 4], [2, 3, 4, 5], [3, 4], [3, 4, 5], [0, 1, 2], [0, 1], 0, 8, 9)"]
    );
}

#[test]
fn public_library_structures_retain_their_owner_and_operator_methods() {
    let src = r#"struct duration { nanos: int }
my t = std::time::instant { epoch_nanos: 42 }
my dt = std::time::hours 1 + std::time::mins 2 + std::time::micros 3
my later = std::time::instant_add t dt
((std::time::instant_since later t).nanos, t < later, (dt - std::time::mins 2).nanos, (std::data::opt::opt::just t).debug)"#;
    assert_eq!(
        run(src),
        [r#"(3720000003000, true, 3600000003000, "opt::just(instant { epoch_nanos: 42 })")"#]
    );
    assert!(
        compile(
            "struct duration { nanos: int }\nmy d=duration {nanos:3}\n(std::time::days 1 + d).nanos"
        )
        .is_err()
    );
    assert!(compile("std::time::instant {epoch_nanos:1} < std::time::duration {nanos:2}").is_err());
}

#[test]
fn instant_uses_private_calendar_helpers_and_euclidean_day_boundaries() {
    let src = r#"my pad x y = "hijacked"
my floor_div x y = 9
my show_time n = (std::time::instant { epoch_nanos: n }).show
(show_time (-1), show_time 0, show_time 951782400000000000, show_time (-2203891200000000000), show_time 1782995696789000000)"#;
    assert_eq!(
        run(src),
        [
            r#"("1969-12-31T23:59:59.999999999Z", "1970-01-01T00:00:00Z", "2000-02-29T00:00:00Z", "1900-03-01T00:00:00Z", "2026-07-02T12:34:56.789Z")"#
        ]
    );
    assert!(compile("std::time::pad 4 7").is_err());
    assert!(compile("use std::time::*\npad 4 7").is_err());
}

#[test]
fn integer_division_truncates_towards_zero_and_checks_divisor() {
    assert_eq!(
        run("(std::int::div (-7) 3, std::int::div 7 (-3), std::int::div (-7) (-3))"),
        ["(-2, -2, 2)"]
    );
    assert!(
        matches!(compile("std::int::div 1 0").unwrap().run(&mut Vec::new(),100), Err(RunError::Abort(msg)) if &*msg=="division by zero")
    );
}

#[test]
fn waiting_for_a_path_element_keeps_the_clock_display_in_the_same_function() {
    let source = r#"pub observe () =
    my v = std::time::clock::now()
    my paths = ["abc"].map: \s -> std::text::path::of_bytes: std::text::str::to_bytes s
    (v.show, paths.map: \p -> p.show)
say: catch observe ():
    std::time::clock::now(), k -> k (std::time::instant {epoch_nanos:1})
    x -> x"#;
    let mut out = Vec::new();
    compile(source)
        .unwrap()
        .run_with_host(&mut out, 100, Host::Preview)
        .unwrap();
    assert_eq!(out, b"(1970-01-01T00:00:00.000000001Z, [abc])\n");
}

#[test]
fn clock_dispatch_uses_the_declared_reply_and_the_runtime_host() {
    let src = r#"our now() = std::time::clock::now()
our stamp() = (now()).show
our nanos() = (now()).epoch_nanos
nanos() > 0"#;
    let (code, types) = Prelude::standard()
        .unwrap()
        .inspect_script(src.into())
        .unwrap();
    assert_eq!(
        types,
        [
            (
                "now".into(),
                Some("() -> [clock] std::time::instant".into())
            ),
            ("stamp".into(), Some("() -> [clock] str".into())),
            ("nanos".into(), Some("() -> [clock] int".into())),
        ]
    );
    assert!(
        matches!(code.run_with_host(&mut Vec::new(), 100, Host::Unsupported),
        Err(RunError::Abort(msg)) if msg.contains("host capability std::time::clock"))
    );
    assert_eq!(code.run(&mut Vec::new(), 100).unwrap(), ["true"]);
    let local = r#"act clock:
    our now: () -> int
clock::now()"#;
    assert!(matches!(
        compile(local),
        Err(Diagnostic {
            cause: Cause::Unhandled(_),
            ..
        })
    ));
    let shadow = local.replace("clock::now()", "our current() = std::time::clock::now()");
    let (_, types) = Prelude::standard()
        .unwrap()
        .inspect_script(shadow.into())
        .unwrap();
    assert_eq!(
        types[0].1.as_deref(),
        Some("() -> [std::time::clock] std::time::instant")
    );
}

#[test]
fn an_effectful_field_runs_only_inside_the_callers_delimiter() {
    let src = r#"struct box { load: () -> [std::time::clock] str }
my read(): [std::time::clock] str = (std::time::clock::now()).show
my b = box { load: read }
my fake(x: [_] _) = catch x:
    std::time::clock::now(), k -> k (std::time::instant { epoch_nanos: 123 })
    value -> value
fake (b.load())"#;
    let code = compile(src).unwrap();
    assert_eq!(
        code.run_with_host(&mut Vec::new(), 100, Host::Unsupported)
            .unwrap(),
        [r#""1970-01-01T00:00:00.000000123Z""#]
    );
    for wrong in [
        "123",
        "std::time::duration { nanos: 123 }",
        "std::time::instant { epoch_nanos: false }",
    ] {
        let invalid = src.replace("std::time::instant { epoch_nanos: 123 }", wrong);
        assert!(matches!(
            compile(&invalid),
            Err(Diagnostic {
                cause: Cause::InconsistentTypes,
                ..
            })
        ));
    }
    let unused = src.split("my fake").next().unwrap();
    assert!(
        compile(unused)
            .unwrap()
            .run_with_host(&mut Vec::new(), 100, Host::Unsupported)
            .unwrap()
            .is_empty()
    );
    for (wrong, cause) in [
        ("[] str", Cause::UndeclaredEffect("clock".into())),
        ("[std::time::clock] int", Cause::InconsistentTypes),
    ] {
        let invalid = unused.replacen("[std::time::clock] str", wrong, 1);
        assert_eq!(compile(&invalid).err().unwrap().cause, cause);
    }
    let twice = src.replace("fake (b.load())", "fake (b.load() + b.load())");
    let code = compile(&twice).unwrap();
    assert!(
        matches!(code.run_with_host(&mut Vec::new(), 100, Host::Unsupported), Err(RunError::Abort(msg)) if msg.contains("host capability std::time::clock"))
    );
}

#[test]
fn a_stored_arrow_checks_arguments_and_converts_the_result_at_call_time() {
    let src = "struct box { read: () -> float }\nmy read x = 1\nmy b = box { read: read }\n";
    assert_eq!(run(&format!("{src}b.read()")), ["1.0"]);
    assert!(matches!(
        compile(&format!("{src}b.read(2)")),
        Err(Diagnostic {
            cause: Cause::InconsistentTypes,
            ..
        })
    ));
}

#[test]
fn enum_companions_reopen_the_defining_scheme_and_callback_row() {
    let (_, types) = Prelude::standard()
        .unwrap()
        .inspect_script(
            r#"act ask:
    our get: () -> int
our mapped f = (result::ok 10).map f
our direct f = std::data::result::map (ok 10) f
our value () = mapped (\_ -> ask::get())
our fallback x = (result::err "missing").unwrap_or x
our rendered () = (just 2).debug"#
                .into(),
        )
        .unwrap();
    let map = "(int -> ['e] 'a) -> ['e] result 'a never";
    assert_eq!(
        types,
        [
            ("mapped".into(), Some(map.into())),
            ("direct".into(), Some(map.into())),
            ("value".into(), Some("() -> [ask] result int never".into())),
            ("fallback".into(), Some("'a -> 'a".into())),
            ("rendered".into(), Some("() -> str".into())),
        ]
    );
}

#[test]
fn host_module_schemes_use_the_defining_declarations_and_clock() {
    let src = r#"struct duration { nanos:str }
pub read (x:duration) = x.nanos
pub span x y = std::time::days x + std::time::hours y + std::time::mins 3
pub stamp x = (std::time::instant_add (std::time::clock::now()) (span x 1)).debug
pub since t = (std::time::instant_since t (std::time::clock::now())).nanos
pub compare x = std::time::instant {epoch_nanos:x} < std::time::clock::now()
pub describe n = (std::time::nanos n).debug
pub add x = x.add 1"#;
    let lib = Prelude::standard().unwrap();
    let (_, types) = lib.inspect_script(src.into()).unwrap();
    assert_eq!(
        types,
        [
            ("read", "duration -> str"),
            ("span", "int -> int -> std::time::duration"),
            ("stamp", "int -> [clock] str"),
            ("since", "std::time::instant -> [clock] int"),
            ("compare", "int -> [clock] bool"),
            ("describe", "int -> str"),
            ("add", "'a -> ('a | int) where ('a | int): Add")
        ]
        .map(|(name, ty)| (name.into(), Some(ty.into())))
    );
    for body in [
        "std::time::hours x + std::time::instant {epoch_nanos:1}",
        "std::time::instant_since (std::time::days x) (std::time::clock::now())",
        "std::time::duration_add (duration {nanos:x}) (std::time::days 1)",
    ] {
        let src = format!("struct duration {{nanos:int}}\npub bad x = {body}");
        assert_eq!(
            lib.inspect_script(src.into()).err().unwrap().cause,
            Cause::InconsistentTypes,
            "{body}"
        );
    }
}

#[test]
fn operator_and_dot_share_the_nominal_method_and_latent_row() {
    let src = r#"act ask:
    our get: () -> int
struct counter {n:int} with:
    pub c.add y = if y: c.n else: ask::get()
pub plus x y = counter {n:x} + y
pub method x y = (counter {n:x}).add y
pub unrelated x = x + 1
((catch plus 9 true: ask::get(), k -> k 8), (catch method 10 false: ask::get(), k -> k 8))"#;
    let (script, types) = Prelude::standard()
        .unwrap()
        .inspect_script(src.into())
        .unwrap();
    let ty = "int -> bool -> [ask] int";
    assert_eq!(
        types,
        [
            ("plus", ty),
            ("method", ty),
            ("unrelated", "'a -> ('a | int) where ('a | int): Add")
        ]
        .map(|(name, ty)| (name.into(), Some(ty.into())))
    );
    assert_eq!(script.run(&mut Vec::new(), 64).unwrap(), ["(9, 8)"]);
}

#[test]
fn private_methods_are_lexical_to_the_companion_before_record_fallback() {
    let declarations = r#"pub mod owner:
    my base = 40
    pub struct point { x:int } with:
        my p.secret = p.x + base
        our p.expose = p.secret
    pub make n = point {x:n}
"#;
    let visible = format!("{declarations}our f n = (owner::make n).expose\nf 2");
    let (script, types) = Prelude::standard()
        .unwrap()
        .inspect_script(visible.into())
        .unwrap();
    assert_eq!(
        types,
        [
            ("owner::make".into(), Some("int -> owner::point".into())),
            ("f".into(), Some("int -> int".into())),
        ]
    );
    assert_eq!(script.run(&mut Vec::new(), 100).unwrap(), ["42"]);

    for body in [
        "(owner::point {x:2}).secret",
        "our project p = p.secret\nproject (owner::point {x:2})",
    ] {
        let diagnostic = compile(&format!("{declarations}{body}")).err().unwrap();
        assert_eq!(diagnostic.cause, Cause::InconsistentTypes);
        let shape = diagnostic.shape.unwrap();
        assert_eq!(shape.actual, "owner::point");
        assert_eq!(shape.required, "record {secret}");
    }
    let outside =
        format!("{declarations}    pub outside n = (point {{x:n}}).secret\nowner::outside 2");
    assert_eq!(
        compile(&outside).err().unwrap().cause,
        Cause::InconsistentTypes
    );
    assert_eq!(
        run(r#"mod owner:
    pub struct point { secret:int } with:
        my p.secret = 41
(owner::point {secret:1}).secret"#),
        ["1"]
    );
}

#[test]
fn linked_structures_and_aliases_use_declaration_identity() {
    let catalog = r#"mod a:
    pub struct point {x:int} with:
        our p.norm = p.x
mod b:
    pub struct point {y:int} with:
        pub p.norm = p.y + 10
"#;
    let body = r#"use a::point as left
use b::point as right
((left {x:3}).norm,(right {y:4}).norm)"#;
    assert_eq!(run(&format!("{catalog}{body}")), ["(3, 14)"]);
    let duplicates = format!("{catalog}use a::*\nuse b::*\n");
    assert_eq!(run(&format!("{duplicates}(a::point {{x:5}}).norm")), ["5"]);
    assert_eq!(
        compile(&format!("{duplicates}(point {{x:5}}).norm"))
            .err()
            .unwrap()
            .cause,
        Cause::Ambiguous("point".into())
    );
    assert_eq!(
        run(
            "struct point {x:int}\nmod owner:\n    my point n = n\n    pub f x = point x\nowner::f 7"
        ),
        ["7"]
    );
    let hidden = catalog.replace("pub struct", "my struct");
    assert_eq!(
        compile(&format!("{hidden}(a::point {{x:5}}).norm"))
            .err()
            .unwrap()
            .cause,
        Cause::Unknown("point".into())
    );
}

#[test]
fn transparent_scalar_aliases_follow_the_declaring_module() {
    let lib = Prelude::standard().unwrap();
    for module in ["", "mod unused:\n    pub sample = false\n"] {
        let src = format!("type meters = int\n{module}my d: meters = 42\nsay: d");
        let mut out = Vec::new();
        compile(&src).unwrap().run(&mut out, 10).unwrap();
        assert_eq!(out, b"42\n");
    }
    let src = r#"type meters = distance
type distance = int
mod child:
    type step = meters
    pub keep (x:step): step = x
mod sibling:
    type meters = bool
    pub keep (x:meters): meters = x
pub top (x:meters): meters = x
(top 41, child::keep 42, sibling::keep true)"#;
    let (script, types) = lib.inspect_script(src.into()).unwrap();
    assert_eq!(script.run(&mut Vec::new(), 16).unwrap(), ["(41, 42, true)"]);
    for (name, ty) in [
        ("top", "int -> int"),
        ("child::keep", "int -> int"),
        ("sibling::keep", "bool -> bool"),
    ] {
        assert!(types.contains(&(name.into(), Some(ty.into()))), "{types:?}");
    }
    assert_eq!(
        run(&src.replace("sibling::keep true", "sibling::keep false")),
        ["(41, 42, false)"]
    );
}

#[test]
fn saturated_aliases_close_over_the_declaration_scope() {
    let local =
        "mod owner:\n    type generic 'a = int\n    pub value:generic str = 42\nowner::value";
    assert_eq!(run(local), ["42"]);
    assert!(compile(&local.replace(":generic str", ":generic")).is_err());
    let src = r#"type key 'x = list 'x
type nested 'a = key (key 'a)
mod child:
    my type key 'x = opt 'x
    pub f (x:nested int):nested int = x
    pub g (x:key int):key int = x
(child::f [[3]],child::g (just 1))"#;
    assert_eq!(run(src), run("([[3]], just 1)"));
    assert!(compile(&src.replace("[[3]]", "(just (just 3))")).is_err());
    assert!(compile(&src.replace("(just 1)", "[1]")).is_err());
}

#[test]
fn linked_scalar_aliases_do_not_escape_or_hide_nearer_nominal_types() {
    for src in [
        "mod owner:\n    type hidden = int\n    pub value = 42\nmy d: hidden = 42\nd",
        "mod owner:\n    type hidden = int\n    pub value = 42\nmod other:\n    pub d: hidden = 42\nother::d",
        "mod owner:\n    my type hidden = int\n    pub value = 42\nmy d: owner::hidden = 42\nd",
        "mod owner:\n    my type hidden = int\n    pub value = 42\nuse owner::hidden\n42",
        "mod owner:\n    type first = second\n    type second = first\n    pub value = 42\nowner::value",
        "mod owner:\n    type missing = absent\n    pub value = 42\nowner::value",
        "mod owner:\n    type generic 'a = int\n    pub value = 42\nmy d:generic str = 42\nd",
    ] {
        assert!(compile(src).is_err(), "{src}");
    }
    let collision = r#"mod owner:
    type distance = int
    pub struct distance {v:int}
    pub value = 42
owner::value"#;
    assert_eq!(
        compile(collision).err().unwrap().cause,
        Cause::Duplicate("distance".into())
    );

    let nominal_child = r#"type meters = int
mod owner:
    pub struct meters {value:int}
    pub read (x:meters): int = x.value
owner::read (owner::meters {value:42})"#;
    assert_eq!(run(nominal_child), ["42"]);
    let alias_child = r#"struct meters {value:int}
mod owner:
    type meters = int
    pub read (x:meters): meters = x
    pub input (x:meters) = x
    pub output (x:int): meters = x
    pub value: meters = 41
(owner::read 42, owner::input 43, owner::output 44, owner::value)"#;
    assert_eq!(run(alias_child), ["(42, 43, 44, 41)"]);

    let imported_nominal = r#"type meters = int
mod shape:
    pub struct meters {value:int}
mod reader:
    use shape::meters
    pub read (x:meters): int = x.value
reader::read (shape::meters {value:42})"#;
    assert_eq!(run(imported_nominal), ["42"]);
    let import_collision = imported_nominal.replace(
        "    use shape::meters",
        "    use shape::meters\n    type meters = int",
    );
    assert_eq!(
        compile(&import_collision).err().unwrap().cause,
        Cause::Duplicate("meters".into())
    );
}

#[test]
fn a_private_scalar_alias_is_unavailable_even_in_dormant_functions() {
    let lib = Prelude::standard().unwrap();
    let declaration = "mod owner:\n    type scalar = int\n    pub value = 42\n";
    for tail in [
        "pub dormant (x:scalar) = x\n0",
        "mod other:\n    pub dormant (x:scalar) = x\n0",
    ] {
        let source = format!("{declaration}{tail}");
        let offset = source.rfind("scalar").unwrap();
        for issue in [
            compile(&source).err().unwrap(),
            lib.inspect_script(source.clone().into()).err().unwrap(),
        ] {
            assert_eq!(issue.cause, Cause::Unknown("scalar".into()));
            assert_eq!(issue.range, offset..offset + "scalar".len());
        }
    }
    let qualified = r#"type scalar = int
mod scalar:
    pub struct point {value:int}
pub read (x:scalar::point): int = x.value
read (scalar::point {value:42})"#;
    assert_eq!(run(qualified), ["42"]);
    let unknown = qualified.replace("x:scalar::point", "x:scalar::absent");
    let issue = compile(&unknown).err().unwrap();
    assert_eq!(issue.cause, Cause::Unknown("absent".into()));
    assert_eq!(&unknown[issue.range], "::absent");
    let not_a_path = r#"type scalar = int
mod unused:
    pub value = 0
pub dormant (x:scalar::absent) = x
0"#;
    assert!(compile(not_a_path).is_err());
}

#[test]
fn scalar_aliases_in_operation_domains_keep_their_declaring_scope() {
    let body = r#"act some:
    our send: meters -> meters
catch some::send 42:
    some::send x, k -> k x
    v -> v"#;
    for module in ["", "mod unused:\n    pub k=0\n"] {
        assert_eq!(run(&format!("{module}type meters=int\n{body}")), ["42"]);
    }
    let scoped = r#"type meters = int
mod owner:
    act some:
        our send: meters -> meters
    pub get() = catch some::send 42:
        some::send x, k -> k x
        v -> v
owner::get()"#;
    assert_eq!(run(scoped), ["42"]);
    let wrong_input = body.replace("some::send 42", "some::send true");
    assert!(
        compile(&format!(
            "mod unused:\n    pub k=0\ntype meters=int\n{wrong_input}"
        ))
        .is_err()
    );
    let wrong_reply = body.replace("k -> k x", "k -> k true");
    assert!(
        compile(&format!(
            "mod unused:\n    pub k=0\ntype meters=int\n{wrong_reply}"
        ))
        .is_err()
    );
}

#[test]
fn file_module_aliases_retain_parents_and_original_error_spans() {
    let dir = std::env::temp_dir().join(format!("yu-file-scalar-alias-{}", std::process::id()));
    fs::create_dir_all(&dir).unwrap();
    let _cleanup = Folder(dir.clone());
    let entry = dir.join("entry.yu");
    let child = dir.join("child.yu");
    let source = "type meters = int\nmod child;\nchild::keep 42";
    let imported = "type step = meters\npub keep (x:step): step = x";
    fs::write(&entry, source).unwrap();
    fs::write(&child, imported).unwrap();
    let lib = Prelude::standard().unwrap();
    let script = lib.compile_at(source.into(), Some(&entry), false).unwrap();
    assert_eq!(script.run(&mut Vec::new(), 16).unwrap(), ["42"]);

    let bad = "type step = absent\npub keep (x:int): int = x";
    fs::write(&child, bad).unwrap();
    let issue = lib
        .compile_at(source.into(), Some(&entry), false)
        .err()
        .unwrap();
    assert_eq!(issue.source.as_deref(), Some(child.as_path()));
    assert_eq!(&bad[issue.range], "absent");
}

#[test]
fn a_private_operator_method_is_not_a_visible_override_outside_the_companion() {
    let declarations =
        "struct point {x:int} with:\n    my p.add n = p.x + n\n    pub p.expose n = p + n\n";
    assert_eq!(
        run(&format!("{declarations}(point {{x:3}}).expose 2")),
        ["5"]
    );
    for expression in ["point {x:3} + 2", "(point {x:3}).add 2"] {
        assert!(compile(&format!("{declarations}{expression}")).is_err());
    }
}

#[test]
fn same_named_structures_in_annotations_keep_the_declaration_scope() {
    let declarations = r#"struct point {x:int}
mod owner:
    pub struct point {y:int}
    pub read (p:point) = p.y
our outer (p:owner::point) = p.y
"#;
    let source =
        format!("{declarations}(owner::read (owner::point {{y:1}}), outer (owner::point {{y:2}}))");
    let (script, types) = Prelude::standard()
        .unwrap()
        .inspect_script(source.into())
        .unwrap();
    assert_eq!(script.run(&mut Vec::new(), 100).unwrap(), ["(1, 2)"]);
    assert_eq!(
        types,
        ["owner::read", "outer"].map(|name| (name.into(), Some("owner::point -> int".into())))
    );
    for access in ["owner::read", "outer"] {
        let wrong = format!("{declarations}{access} (point {{x:3}})");
        assert_eq!(
            compile(&wrong).err().unwrap().cause,
            Cause::InconsistentTypes
        );
    }
}

#[test]
fn applied_structure_annotations_keep_scope_and_type_arguments() {
    let definitions = r#"struct box 'a { value:'a }
mod m:
    pub struct box 'a { value:'a }
    pub struct positional 'a ('a)
    pub from_here (x:box int) = x.value
use m::box as inner
pub read (x:m::box int) = x.value
pub imported (x:inner int) = x.value
pub positional (x:m::positional int) = x.0
pub make ():m::box int = m::box {value:9}
"#;
    let source = format!(
        "{definitions}my selected:m::box int = m::box {{value:11}}\n\
         (read selected, imported selected, m::from_here selected, positional (m::positional(8)), make().value)"
    );
    let (script, types) = Prelude::standard()
        .unwrap()
        .inspect_script(source.into())
        .unwrap();
    assert_eq!(
        script.run(&mut Vec::new(), 100).unwrap(),
        ["(11, 11, 11, 8, 9)"]
    );
    assert_eq!(
        types,
        [
            ("m::from_here", "m::box int -> int"),
            ("read", "m::box int -> int"),
            ("imported", "m::box int -> int"),
            ("positional", "m::positional int -> int"),
            ("make", "() -> m::box int"),
        ]
        .map(|(name, ty)| (name.into(), Some(ty.into())))
    );
    for expression in ["m::box {value:true}", "box {value:7}"] {
        let source = format!("{definitions}read ({expression})");
        let error = compile(&source).err().unwrap();
        assert_eq!(error.cause, Cause::InconsistentTypes);
        assert!(source[error.range].contains(expression));
    }
    let extra = format!("{definitions}pub invalid (x:m::box int bool) = x");
    assert_eq!(compile(&extra).err().unwrap().cause, Cause::Arity);
    let absent =
        format!("{definitions}pub invalid (x:absent::box int) = x\ninvalid (m::box {{value:7}})");
    assert!(compile(&absent).is_err());
    let private =
        "mod m:\n    my struct hidden 'a { value:'a }\npub forbidden (x:m::hidden int) = x";
    let error = compile(private).err().unwrap();
    assert_eq!(error.cause, Cause::Unknown("hidden".into()));
    assert!(private[error.range].contains("hidden"));
}

#[test]
fn named_structure_arguments_are_resolved_at_the_annotation() {
    let definitions = r#"struct value { n:int }
mod m:
    pub struct value { n:int }
    pub struct box 'a { item:'a }
    pub read (x:box value) = x.item.n
pub read (x:m::box m::value) = x.item.n
"#;
    for name in ["m::read", "read"] {
        let good = format!("{definitions}{name} (m::box {{item:m::value {{n:7}}}})");
        assert_eq!(run(&good), ["7"]);
        let bad = format!("{definitions}{name} (m::box {{item:value {{n:7}}}})");
        assert_eq!(compile(&bad).err().unwrap().cause, Cause::InconsistentTypes);
    }
}

#[test]
fn private_types_in_unused_signatures_are_checked_before_inference() {
    let prefix = "pub mod owner:\n    my struct hidden { value: int }\n    pub inside (x: hidden): hidden = x\n    pub mod child:\n        pub nested (x: hidden): hidden = x\n";
    compile(prefix).unwrap();
    for annotation in [
        "(x: owner::hidden) = x",
        "x: owner::hidden = x",
        "(x: owner::hidden -> int) = x",
    ] {
        let src = format!("{prefix}pub mod sibling:\n    pub outside {annotation}");
        let error = compile(&src).err().unwrap();
        assert_eq!(error.cause, Cause::Unknown("hidden".into()));
        assert!(src[error.range].contains("hidden"));
    }
}

#[test]
fn named_imports_keep_export_positions_and_diagnostic_order() {
    let module = "mod m:\n    pub x=40\n    pub y=2\n    my x=0\n    my z=1\n";
    assert_eq!(
        run(&format!("{module}use m::x as a\nuse m::{{x as a, y}}\na+y")),
        ["42"]
    );
    assert_eq!(
        compile(&format!("{module}use m::{{x as a, y as a, z}}\na"))
            .err()
            .unwrap()
            .cause,
        Cause::Duplicate("a".into())
    );
    assert_eq!(
        compile(&format!("{module}use m::{{x, z}}\nx"))
            .err()
            .unwrap()
            .cause,
        Cause::Unknown("z".into())
    );
}

#[test]
fn imported_positional_values_keep_their_own_declaration_order() {
    let dir = std::env::temp_dir().join(format!("yu-positional-owners-{}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    let _cleanup = Folder(dir.clone());
    fs::write(
        dir.join("left.yu"),
        "my struct pair(int, str)\npub make() = pair(4, \"left\")",
    )
    .unwrap();
    fs::write(
        dir.join("right.yu"),
        "my struct pair(str, int)\npub make() = pair(\"right\", 8)",
    )
    .unwrap();
    let entry = dir.join("main.yu");
    let src = "mod left;\nmod right;\n(left::make().0, right::make().0)";
    let lib = Prelude::standard().unwrap();
    let script = lib.compile_at(src.into(), Some(&entry), false).unwrap();
    assert_eq!(
        script.run(&mut Vec::new(), 128).unwrap(),
        [r#"(4, "right")"#],
    );
}

#[test]
fn direct_and_imported_files_use_the_same_candidates_and_binding_positions() {
    let dir = std::env::temp_dir().join(format!("yu-roots-{}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    let _cleanup = Folder(dir.clone());
    let file = dir.join("math.yu");
    let child = dir.join("math/offset/mod.yu");
    let sibling = dir.join("offset.yu");
    fs::create_dir_all(child.parent().unwrap()).unwrap();
    let source = "use mod offset::*\npub struct point { x:int } with:\n    pub p.result = base + p.x\npub get x = (point {x:x}).result";
    fs::write(&file, source).unwrap();
    let lib = Prelude::standard().unwrap();
    let cases = [
        (file.clone(), format!("{source}\nget 2")),
        (dir.join("client.yu"), "mod math;\nmath::get 2".into()),
    ];
    for (path, expected) in [(&child, "42"), (&sibling, "43")] {
        fs::write(
            path,
            if path == &child {
                "pub base=40"
            } else {
                "pub base=41"
            },
        )
        .unwrap();
        for (entry, src) in &cases {
            let script = lib
                .compile_at(src.clone().into(), Some(entry), false)
                .unwrap();
            assert_eq!(script.run(&mut Vec::new(), 128).unwrap(), [expected]);
        }
        fs::remove_file(path).unwrap();
    }
    // Even malformed files count as candidates. Conflict precedes parsing.
    fs::write(&child, "pub base=40").unwrap();
    fs::write(&sibling, "invalid =").unwrap();
    for (entry, src) in &cases {
        let err = lib
            .inspect_at(src.clone().into(), Some(entry))
            .err()
            .unwrap();
        assert!(matches!(err.cause, Cause::ModuleLoad(e)
            if *e == ModuleError::Conflict(sibling.clone(),child.clone())));
    }
}

#[test]
fn an_unused_imported_unicode_escape_reports_its_original_literal() {
    let dir = std::env::temp_dir().join(format!("yu-mod-unicode-{}", std::process::id()));
    fs::create_dir_all(&dir).unwrap();
    let _cleanup = Folder(dir.clone());
    let entry = dir.join("entry.yu");
    let child = dir.join("piece.yu");
    let source = "mod piece;\npiece::value";
    let imported = "pub value = 7\nour dormant() = \"\\u{D800}\"";
    fs::write(&entry, source).unwrap();
    fs::write(&child, imported).unwrap();
    let error = Prelude::standard()
        .unwrap()
        .compile_at(source.into(), Some(&entry), false)
        .err()
        .unwrap();
    assert_eq!(
        error.cause,
        Cause::Unsupported(yu_syntax::SyntaxKind::StringLiteral)
    );
    assert_eq!(error.source.as_deref(), Some(child.as_path()));
    assert_eq!(&imported[error.range], r#""\u{D800}""#);
}

#[test]
fn an_unused_imported_float_literal_reports_its_original_token() {
    let dir = std::env::temp_dir().join(format!("yu-mod-float-{}", std::process::id()));
    fs::create_dir_all(&dir).unwrap();
    let _cleanup = Folder(dir.clone());
    let entry = dir.join("entry.yu");
    let child = dir.join("piece.yu");
    let source = "mod piece;\npiece::value";
    let imported = "pub value = 7\nour dormant() = 1.0e309";
    fs::write(&entry, source).unwrap();
    fs::write(&child, imported).unwrap();
    let error = Prelude::standard()
        .unwrap()
        .compile_at(source.into(), Some(&entry), false)
        .err()
        .unwrap();
    assert_eq!(error.cause, Cause::FloatRange);
    assert_eq!(error.source.as_deref(), Some(child.as_path()));
    assert_eq!(&imported[error.range], "1.0e309");
}

#[test]
fn dormant_reference_in_a_linked_module_reports_the_missing_binding() {
    let dir = std::env::temp_dir().join(format!("yu-mod-reference-{}", std::process::id()));
    fs::create_dir_all(&dir).unwrap();
    let _cleanup = Folder(dir.clone());
    let entry = dir.join("entry.yu");
    let child = dir.join("piece.yu");
    let source = "mod piece;\npiece::value";
    let imported = "pub value = 7\nmy x = 1\nour dormant() = &x";
    fs::write(&entry, source).unwrap();
    fs::write(&child, imported).unwrap();
    let error = Prelude::standard()
        .unwrap()
        .compile_at(source.into(), Some(&entry), false)
        .err()
        .unwrap();
    assert_eq!(error.cause, Cause::Unknown("$x".into()));
    assert_eq!(error.source.as_deref(), Some(child.as_path()));
    assert_eq!(&imported[error.range], "&x");
}

#[test]
fn a_closed_standard_member_is_checked_in_the_original_child_file() {
    let dir = std::env::temp_dir().join(format!("yu-mod-closed-export-{}", std::process::id()));
    fs::create_dir_all(&dir).unwrap();
    let _cleanup = Folder(dir.clone());
    let entry = dir.join("entry.yu");
    let child = dir.join("piece.yu");
    let source = "mod piece;\n7";
    let imported = "pub dormant() = std::data::list::not_exported()";
    fs::write(&entry, source).unwrap();
    fs::write(&child, imported).unwrap();
    let prelude = Prelude::standard().unwrap();
    let error = prelude
        .compile_at(source.into(), Some(&entry), false)
        .err()
        .unwrap();
    assert_eq!(error.cause, Cause::Unknown("not_exported".into()));
    assert_eq!(error.source.as_deref(), Some(child.as_path()));
    assert_eq!(&imported[error.range], "::not_exported");

    let shadow =
        "mod std:\n    pub mod data:\n        pub mod list:\n            pub not_exported() = 8\n";
    fs::write(&child, format!("{shadow}{imported}")).unwrap();
    let use_child = "mod piece;\npiece::dormant()";
    fs::write(&entry, use_child).unwrap();
    let script = prelude
        .compile_at(use_child.into(), Some(&entry), false)
        .unwrap();
    assert_eq!(script.run(&mut Vec::new(), 100).unwrap(), ["8"]);
}

#[test]
fn closed_text_module_heads_keep_the_child_scope() {
    let dir = tempfile::tempdir().unwrap();
    let entry = dir.path().join("main.yu");
    let child = dir.path().join("piece.yu");
    let source = "mod piece;\n7";
    fs::write(&entry, source).unwrap();
    let prelude = Prelude::standard().unwrap();
    for (body, name) in [
        ("our f(x)=x as std::text::regex::captures int", "captures"),
        ("our f(x:std::text::regex::captures int)=x", "captures"),
        ("our f(x)=x as std::text::path::of_bytes int", "of_bytes"),
        (
            "pub f()=if true: 1 else: std::text::regex::not_exported()",
            "not_exported",
        ),
        ("pub f()=std::text::path::not_exported()", "not_exported"),
    ] {
        let body = format!("// 型 🦋\n{body}");
        fs::write(&child, &body).unwrap();
        let err = prelude
            .compile_at(source.into(), Some(&entry), false)
            .err()
            .unwrap();
        assert_eq!(err.cause, Cause::Unknown(name.into()), "{body}");
        assert_eq!(err.source.as_deref(), Some(child.as_path()));
        assert_eq!(&body[err.range], format!("::{name}"));
    }
    for (module, leaf) in [("regex", "captures"), ("path", "of_bytes")] {
        let body = format!(
            "mod std:\n    pub mod text:\n        pub mod {module}:\n            pub struct {leaf} 'a {{v:'a}}\nour f(x)=x as std::text::{module}::{leaf} int\npub done()=8"
        );
        fs::write(&child, &body).unwrap();
        let use_child = "mod piece;\npiece::done()";
        fs::write(&entry, use_child).unwrap();
        let actual = prelude
            .compile_at(use_child.into(), Some(&entry), false)
            .unwrap();
        assert_eq!(actual.run(&mut Vec::new(), 100).unwrap(), ["8"]);
    }
}

#[test]
fn an_operation_name_in_a_child_is_checked_in_the_defining_scope() {
    let dir = tempfile::tempdir().unwrap();
    let entry = dir.path().join("main.yu");
    let child = dir.path().join("piece.yu");
    let source = "act ask:\n    our get: () -> int\nmod piece;\nsay 1";
    let imported = "our f()=ask::missing()";
    fs::write(&entry, source).unwrap();
    fs::write(&child, imported).unwrap();
    let prelude = Prelude::standard().unwrap();
    let issue = prelude
        .compile_at(source.into(), Some(&entry), false)
        .err()
        .unwrap();
    assert_eq!(issue.cause, Cause::Unknown("missing".into()));
    assert_eq!(issue.source.as_deref(), Some(child.as_path()));
    let start = imported.find("ask::missing").unwrap();
    assert_eq!(issue.range, start..start + 3);

    // The same spelling can be an ordinary exported member or an enum
    // constructor, with precedence over a parent's effect family.
    for (header, body) in [
        ("mod ask:\n    our missing()=7", "our f()=ask::missing()"),
        (
            "enum ask:\n    missing int",
            "our f()=case ask::missing 7:\n    ask::missing n -> n",
        ),
    ] {
        fs::write(&child, format!("{header}\n{body}")).unwrap();
        let source = source.replace("say 1", "piece::f()");
        fs::write(&entry, &source).unwrap();
        let script = prelude
            .compile_at(source.into(), Some(&entry), false)
            .unwrap();
        assert_eq!(script.run(&mut Vec::new(), 100).unwrap(), ["7"]);
    }
}

#[test]
fn dormant_assignment_in_a_linked_module_reports_the_original_target() {
    let dir = std::env::temp_dir().join(format!("yu-mod-assignment-{}", std::process::id()));
    fs::create_dir_all(&dir).unwrap();
    let _cleanup = Folder(dir.clone());
    let entry = dir.join("entry.yu");
    let child = dir.join("piece.yu");
    let source = "mod piece;\npiece::value";
    let imported = "pub value = 7\nmy target = 1\nour dormant() = &target = 2";
    fs::write(&entry, source).unwrap();
    fs::write(&child, imported).unwrap();
    let error = Prelude::standard()
        .unwrap()
        .compile_at(source.into(), Some(&entry), false)
        .err()
        .unwrap();
    assert_eq!(error.cause, Cause::Unknown("$target".into()));
    assert_eq!(error.source.as_deref(), Some(child.as_path()));
    assert_eq!(&imported[error.range], "&target");
}

#[test]
fn a_directory_entry_never_looks_under_mod_and_cycles_use_file_identity() {
    let dir = std::env::temp_dir().join(format!("yu-mod-entry-{}", std::process::id()));
    fs::create_dir_all(dir.join("mod")).unwrap();
    let _cleanup = Folder(dir.clone());
    let entry = dir.join("mod.yu");
    let child = dir.join("piece.yu");
    let src = "mod piece;\npiece::x";
    fs::write(&entry, src).unwrap();
    fs::write(dir.join("mod/piece.yu"), "pub x=0").unwrap();
    let lib = Prelude::standard().unwrap();
    let load = || lib.compile_at(src.into(), Some(&entry), false);
    assert!(
        matches!(load().err().unwrap().cause, Cause::ModuleLoad(e) if matches!(*e,ModuleError::Missing(..)))
    );
    fs::write(&child, "pub x=3").unwrap();
    assert_eq!(load().unwrap().run(&mut Vec::new(), 64).unwrap(), ["3"]);
    #[cfg(unix)]
    {
        std::os::unix::fs::symlink(&entry, dir.join("again.yu")).unwrap();
        fs::write(&child, "mod again;\npub x=3").unwrap();
        let error = load().err().unwrap();
        assert_eq!(error.source.as_deref(), Some(child.as_path()));
        assert!(matches!(error.cause, Cause::ModuleLoad(e) if matches!(*e,ModuleError::Cycle(_))));
    }
}

#[test]
fn aliased_requirement_and_argument_keep_independent_files() {
    let dir = std::env::temp_dir().join(format!("yu-origin-test-{}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    let _cleanup = Folder(dir.clone());
    let file = dir.join("entry.yu");
    let helper = dir.join("helper.yu");
    let body = "// 日本語\npub f x = if x: 1 else: 2\n";
    let entry = "mod helper;\nmy g = helper::f\ng 42\n";
    fs::write(&helper, body).unwrap();
    fs::write(&file, entry).unwrap();
    let lib = Prelude::standard().unwrap();
    let err = lib
        .compile_at(entry.into(), Some(&file), false)
        .err()
        .unwrap();
    let origins = err.origins.unwrap();
    assert_eq!(origins.expected.source.as_deref(), Some(helper.as_path()));
    assert_eq!(origins.expected.range.start, body.find("if x").unwrap() + 3);
    assert_eq!(&body[origins.expected.range], "x");
    assert!(origins.actual.source.is_none());
    assert_eq!(&entry[origins.actual.range], "42");
    let output = Command::new(env!("CARGO_BIN_EXE_yulang"))
        .arg("check")
        .arg(&file)
        .output()
        .unwrap();
    let message = String::from_utf8(output.stderr).unwrap();
    for part in ["helper.yu:", "2 | pub f x = if x:", "entry.yu:", "3 | g 42"] {
        assert!(message.contains(part), "{message}");
    }
}

#[test]
fn qualified_signature_paths_are_checked_without_struct_declarations() {
    let lib = Prelude::standard().unwrap();
    let module = "mod a:\n    pub foo = 1\n    my hidden = 2\n";
    for (ty, name) in [
        ("a::ghost", "ghost"),
        ("list (a::ghost int)", "ghost"),
        ("a::missing::foo", "missing"),
        ("a::hidden", "hidden"),
    ] {
        for control in ["", "struct placeholder { n: int }\n"] {
            let source = format!("{module}{control}pub f (x: {ty}) = x");
            let checked = lib.inspect_script(source.clone().into()).err().unwrap();
            let compiled = compile(&source).err().unwrap();
            assert_eq!(checked.cause, Cause::Unknown(name.into()), "{source}");
            assert_eq!(checked, compiled, "{source}");
            assert!(source[checked.range].contains(name), "{source}");
        }
    }

    let source = "mod a:
    pub foo = 1
pub call (f: () -> [out] int) = f()
a::foo";
    // The callback's effect row is still checked by the effect resolver.
    let (script, types) = lib.inspect_script(source.into()).unwrap();
    assert_eq!(
        types[1].1.as_deref(),
        Some("(() -> ['e[out]] int) -> ['e] int")
    );
    assert_eq!(script.run(&mut vec![], 100).unwrap(), ["1"]);
}

#[test]
fn effect_row_payload_still_resolves_private_types() {
    let source = "act state 'a:
    pub get: () -> int
mod a:
    my struct secret { n: int }
pub f (g: () -> [state a::secret] int) = 0";
    let error = compile(source).err().unwrap();
    assert_eq!(error.cause, Cause::Unknown("secret".into()));
    assert!(source[error.range].contains("secret"));
}

#[test]
fn qualified_standard_str_annotations_preserve_scalar_values_and_lexical_shadowing() {
    let source = "pub f (x: std::text::str::str): std::text::str::str = x\nf \"a\"";
    let lib = Prelude::standard().unwrap();
    let (script, types) = lib.inspect_script(source.into()).unwrap();
    assert_eq!(types, [("f".into(), Some("str -> str".into()))]);
    assert_eq!(script.run(&mut vec![], 32).unwrap(), [r#""a""#]);
    let wrong = source.replace("\"a\"", "1");
    assert_eq!(
        compile(&wrong).err().unwrap().cause,
        Cause::InconsistentTypes
    );

    let shadow = "mod std:
    pub mod text:
        pub mod str:
            pub struct str { value: int }
pub f (x: std::text::str::str) = x.value
f (std::text::str::str { value: 17 })";
    assert_eq!(run(shadow), ["17"]);
    assert!(compile(&shadow.replace("std::text::str::str { value: 17 }", "\"a\"")).is_err());
}

#[test]
fn grouping_a_type_keeps_the_original_value_check() {
    let lib = Prelude::standard().unwrap();
    for (ty, printed, value, expected, wrong) in [
        ("((list int))", "list int", "[1,2]", "[1, 2]", "[false]"),
        (
            "(std::data::list::list int)",
            "list int",
            "[1,2]",
            "[1, 2]",
            "[false]",
        ),
        (
            "(opt int)",
            "opt int",
            "(opt::just 7)",
            "opt::just 7",
            "(opt::just false)",
        ),
        (
            "(list int,)",
            "(list int,)",
            "([1,2],)",
            "([1, 2],)",
            "[1,2]",
        ),
    ] {
        let declaration = format!("pub f(x: {ty}) = x");
        let source = format!("{declaration}\nf {value}");
        let (script, types) = lib.inspect_script(source.clone().into()).unwrap();
        assert_eq!(
            types,
            [("f".into(), Some(format!("{printed} -> {printed}")))],
            "{source}"
        );
        assert_eq!(
            script.run(&mut vec![], 128).unwrap(),
            [expected],
            "{source}"
        );
        let wrong = format!("{declaration}\nf {wrong}");
        assert_eq!(
            compile(&wrong).err().unwrap().cause,
            Cause::InconsistentTypes,
            "{wrong}"
        );
    }
}

#[test]
fn grouping_the_result_type_does_not_remove_its_effect_check() {
    let src = "act ask:
    our get: () -> int
our run(n: int, a: [ask] _) = catch a:
    ask::get(), k -> run(n, k n)
    v -> v
pub f(): [ask] (opt int) = opt::just (ask::get())
run(9, f())";
    let lib = Prelude::standard().unwrap();
    let (script, types) = lib.inspect_script(src.into()).unwrap();
    assert!(
        types
            .iter()
            .any(|(n, ty)| n == "f" && ty.as_deref() == Some("() -> [ask] opt int"))
    );
    assert_eq!(script.run(&mut vec![], 128).unwrap(), ["opt::just 9"]);
    let wrong = src.replace("[ask] (opt int)", "[out] (opt int)");
    assert!(compile(&wrong).is_err());
}

#[test]
fn a_unary_enum_annotation_keeps_its_structural_payload_type() {
    let lib = Prelude::standard().unwrap();
    for path in ["opt", "std::data::opt::opt"] {
        for (item, value, roots) in [
            ("list int", "[1,2]", ["opt::just [1, 2]", "opt::nil"]),
            (
                "opt int",
                "(opt::just 7)",
                ["opt::just(opt::just 7)", "opt::nil"],
            ),
            (
                "int, list int",
                "(7,[1,2])",
                ["opt::just (7, [1, 2])", "opt::nil"],
            ),
        ] {
            let decl = format!("pub f (x: {path} ({item})): {path} ({item}) = x");
            let src = format!("{decl}\nf (opt::just {value})\nf opt::nil");
            let (script, types) = lib.inspect_script(src.clone().into()).unwrap();
            let ty = format!("opt ({item})");
            assert_eq!(
                types,
                [("f".into(), Some(format!("{ty} -> {ty}")))],
                "{src}"
            );
            assert_eq!(script.run(&mut vec![], 128).unwrap(), roots, "{src}");
        }
        for value in ["opt::just [false]", "opt::just 7"] {
            let src = format!("pub f (x: {path} (list int)) = x\nf ({value})");
            assert_eq!(
                compile(&src).err().unwrap().cause,
                Cause::InconsistentTypes,
                "{src}"
            );
        }
    }
}

#[test]
fn imported_selected_reference_keeps_captures_and_rejects_a_dead_cell() {
    let dir = std::env::temp_dir().join(format!("yu-selected-reference-{}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    let _cleanup = Folder(dir.clone());
    let module = dir.join("refs.yu");
    let entry = dir.join("entry.yu");
    let producer = r#"pub make(flag: bool) = {
    my first = 7
    my second = 8
    my a: ref _ int = ref {run: \f -> {f first; ()}}
    my b: ref _ int = ref {run: \f -> {f second; ()}}
    if flag: a else: b
}"#;
    let source = "use mod refs::make\npub again(flag: bool) = make flag\n((again true).get(), (again false).get())";
    fs::write(&module, producer).unwrap();
    let lib = Prelude::standard().unwrap();
    let (script, types) = lib.inspect_at(source.into(), Some(&entry)).unwrap();
    assert!(
        types.contains(&("again".into(), Some("bool -> ref '[] int".into()))),
        "{types:?}"
    );
    assert_eq!(script.run(&mut Vec::new(), 100).unwrap(), ["(7, 8)"]);

    let captured = producer
        .replace("my first", "my $first")
        .replace("f first", "&first = f $first");
    fs::write(&module, captured).unwrap();
    let lib = Prelude::standard().unwrap();
    let error = lib.inspect_at(source.into(), Some(&entry)).err().unwrap();
    assert_eq!(error.cause, Cause::UnhandledReference);
}

#[test]
fn imported_tuple_reference_keeps_its_closed_contents() {
    let dir = std::env::temp_dir().join(format!("yu-tuple-reference-{}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    let _cleanup = Folder(dir.clone());
    fs::write(
        dir.join("refs.yu"),
        r#"pub make() = {my r: ref _ (float,str) = ref {run: \f -> {f (7,"s"); ()}}; r}"#,
    )
    .unwrap();
    let file = dir.join("entry.yu");
    let lib = Prelude::standard().unwrap();
    let src = "use mod refs::make\npub again() = make()\nagain().get()";
    let (script, types) = lib.inspect_at(src.into(), Some(&file)).unwrap();
    assert!(
        types.contains(&("again".into(), Some("() -> ref '[] (float, str)".into()))),
        "{types:?}"
    );
    assert_eq!(script.run(&mut Vec::new(), 100).unwrap(), [r#"(7.0, "s")"#]);
    let invalid = src.replace("again().get()", r#"again().update(\_ -> (false,"s"))"#);
    assert_eq!(
        lib.inspect_at(invalid.into(), Some(&file))
            .err()
            .unwrap()
            .cause,
        Cause::InconsistentTypes
    );
}

#[test]
fn imported_named_struct_constructor_projects_a_wider_record() {
    let dir = std::env::temp_dir().join(format!("yu-nominal-width-{}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    let _cleanup = Folder(dir.clone());
    fs::write(dir.join("geometry.yu"), "pub struct point { x:int, y:int }").unwrap();
    let source = "mod geometry;\nmy r = {x:1,y:2,z:true}\n(geometry::point r).y";
    let script = Prelude::standard()
        .unwrap()
        .compile_at(source.into(), Some(&dir.join("main.yu")), false)
        .unwrap();
    assert_eq!(script.run(&mut Vec::new(), 128).unwrap(), ["2"]);
}

#[test]
fn linked_catch_arms_take_priority_in_implicit_conditions() {
    let source = r#"mod flags:
    pub explicit () = if (catch junction::or(): junction::or(), k -> k false): 1 else: 2
    pub implicit () = if junction::or(): 1 else: 2
flags::explicit()
flags::implicit()"#;
    assert_eq!(run(source), ["2", "1"]);
}

#[test]
fn private_reference_keys_survive_module_linking_and_shadowing() {
    let src = r#"mod a:
    my $value = 1
    my &buf = &value
    &buf += 4
    pub seen = $value
mod b:
    my $value = 2
    for i in 1..<4:
        &value += i
    pub seen = $value
my $value = 9
(a::seen,b::seen,$value)"#;
    assert_eq!(run(src), ["()", "()", "(5, 8, 9)"]);
}
