#![cfg(feature = "syntax")]
//! §4.6. Transparent aliases denote existing types, not constructors.
use yu_core::effect::nominal::syntax::{Cause, Diagnostic, Prelude, script::Script};

fn compile(src: &str) -> Result<Script, Diagnostic> {
    Prelude::standard().unwrap().compile_script(src.into())
}

fn run(src: &str) -> Vec<String> {
    compile(src)
        .unwrap_or_else(|e| panic!("{src}: {e:?}"))
        .run(&mut Vec::new(), 100)
        .unwrap()
}

#[test]
fn annotations_use_the_primitive_lattice() {
    assert_eq!(run("type meters = int\nmy d: meters = 42\nd + 1"), ["43"]);
    assert_eq!(
        run("type length=meters\ntype meters=int\nmy xs:list length=[40,2]\nxs[0]+xs[1]"),
        ["42"]
    );
    assert_eq!(run("type flag=bool\nif (true as flag): 42 else: 0"), ["42"]);
    assert_eq!(run("type amount=frac\nmy x:amount=1/2\nx+x"), ["1/1"]);
    assert_eq!(run("type n=int\nmy g (a:n) (b:n):n=a+b\ng(40,2)"), ["42"]);
    for src in [
        "type n=int\nmy a:n=true\na",
        "type n=int\nmy f (arg:n)=arg+1\nf true",
        "type n=int\nmy xs:list n=[1]\nmy b:list bool=xs\n1",
    ] {
        assert!(compile(src).is_err(), "{src}");
    }
}

#[test]
fn repeated_parameter_annotations_check_each_argument_in_order() {
    let src = r#"type amount = frac
my scale (x:amount) (y:amount) = x + y
my note x = {say x; x}
scale (note 2) (1/2)
scale (1/4) (note 3)"#;
    let mut output = Vec::new();
    let code = compile(src).unwrap_or_else(|e| panic!("{src}: {e:?}"));
    assert_eq!(code.run(&mut output, 100).unwrap(), ["5/2", "13/4"]);
    assert_eq!(output, b"2\n3\n");
    assert!(compile(&format!("{src}\nscale 1 true")).is_err());
}

#[test]
fn grouped_aliases_keep_the_same_scalar_and_unit_types() {
    let src = r#"type length = ((meters))
type meters = (int)
type answer = (())
act ping:
    our ask: answer -> answer
pub twice (x: length): meters = x + x
pub send() = ping::ask()
twice 21
catch send():
    ping::ask(), k -> k ()
    x -> x"#;
    let (code, types) = Prelude::standard()
        .unwrap()
        .inspect_script(src.into())
        .unwrap();
    assert_eq!(
        types,
        [
            ("twice".to_owned(), Some("int -> int".to_owned())),
            ("send".to_owned(), Some("() -> [ping] ()".to_owned())),
        ]
    );
    assert_eq!(code.run(&mut Vec::new(), 100).unwrap(), ["42", "()"]);
}

#[test]
fn record_aliases_keep_the_declared_shape_and_effects() {
    let declarations = r#"type field = payload
pub type payload = RHS
type measure = int
type outer = {child:field,tag:int}
pub keep (p:field): payload = p
pub announce (p:outer): [out] outer = {say "seen"; p}
pub reported = announce {child:{value:42,extra:100},tag:8,hidden:9}
my {child:{value:fixed=0},tag} = reported
my {value:missing=7} = keep({})
my local:payload = {value:9,}
my {value:bound=0} = local
my {value:cast=0} = ({value:11,} as payload)
(fixed,tag,missing,bound,cast)"#;
    let prelude = Prelude::standard().unwrap();
    for shape in ["{value?:measure}", "(({value?:measure}))"] {
        let source = declarations.replace("RHS", shape);
        let (script, types) = prelude.inspect_script(source.clone().into()).unwrap();
        assert_eq!(
            types,
            [
                ("keep", "{value?: int} -> {value?: int}"),
                (
                    "announce",
                    "{child: {value?: int}, tag: int} -> [out] {child: {value?: int}, tag: int}"
                ),
                ("reported", "{child: {value?: int}, tag: int}"),
            ]
            .map(|(name, ty)| (name.into(), Some(ty.into()))),
        );
        let mut stdout = Vec::new();
        assert_eq!(script.run(&mut stdout, 100).unwrap(), ["(42, 8, 7, 9, 11)"]);
        assert_eq!(stdout, b"seen\n");
        assert!(prelude.compile_script(source.into()).is_ok());
    }
}

#[test]
fn record_aliases_preserve_closed_list_fields() {
    let prelude = Prelude::standard().unwrap();
    let direct = r#"type item = int
pub carry(p:{values:list (item)}): [out] {values:list (item)} = {say "seen"; p}
(carry {values:[42],}).values[0]"#;
    let named = direct
        .replace(
            "type item = int",
            "type item = int\ntype payload = (({values:list (item)}))",
        )
        .replace("p:{values:list (item)}", "p:payload")
        .replace("[out] {values:list (item)}", "[out] payload");
    for source in [direct, &named] {
        let (script, types) = prelude.inspect_script(source.into()).unwrap();
        assert_eq!(
            types,
            [(
                "carry".into(),
                Some("{values: list int} -> [out] {values: list int}".into())
            )],
        );
        let mut stdout = Vec::new();
        assert_eq!(script.run(&mut stdout, 100).unwrap(), ["42"]);
        assert_eq!(stdout, b"seen\n");
    }
}

#[test]
fn nested_sequence_fields_are_transparent_through_record_aliases() {
    let prelude = Prelude::standard().unwrap();
    for (field, expected) in [
        ("list (list int)", "list (list int)"),
        ("list row", "list (list int)"),
        ("array (list item)", "array (list int)"),
        ("list (array int)", "list (array int)"),
        ("array (array int)", "array (array int)"),
    ] {
        let shape = format!("{{values:{field}}}");
        let view = format!("{{values: {expected}}}");
        for named in [false, true] {
            let mut src = String::from("type item = int\ntype row = list item\n");
            let ty = if named {
                src.push_str(&format!("type payload = {shape}\n"));
                "payload"
            } else {
                shape.as_str()
            };
            src.push_str(&format!(
                "pub carry(p:{ty}): [out] {ty} = {{say \"seen\"; p}}\n(carry {{values:[[42]],}}).values[0][0]"
            ));
            let (script, types) = prelude.inspect_script(src.clone().into()).unwrap();
            assert_eq!(
                types,
                [("carry".into(), Some(format!("{view} -> [out] {view}")))],
                "{src}"
            );
            let mut stdout = Vec::new();
            assert_eq!(script.run(&mut stdout, 100).unwrap(), ["42"], "{src}");
            assert_eq!(stdout, b"seen\n");
        }
    }
    let src = "type payload = {xs:list (list int)}\nmy f(p:payload)=p.xs[0][0]\nf {xs:[[false]],}";
    assert_eq!(compile(src).err().unwrap().cause, Cause::InconsistentTypes);
    for element in ["missing", "payload"] {
        let src = format!("type payload = {{xs:list (list {element})}}\n0");
        assert!(compile(&src).is_err(), "{src}");
    }
}

#[test]
fn option_fields_keep_the_payload_in_aliases_and_updates() {
    for head in ["opt", "std::data::opt::opt"] {
        let src = format!(
            "type row={{p:{head} int}}
my f(a:row)=case a.p: just y -> y+1, nil -> 0
my $a:row={{p:nil,}}
f $a
&a.p=just 4
f $a"
        );
        assert_eq!(run(&src), ["0", "()", "5"]);
        assert!(compile(&src.replace("just 4", "just true")).is_err());
    }
    let src = "type row={p:opt (list int)}
my a:list row=[]
a+[{p:just [2],}]";
    assert_eq!(run(src), ["[{p: opt::just [2]}]"]);
    assert!(compile(&src.replace("[2]", "[false]")).is_err());
}

#[test]
fn aliases_keep_the_declaration_scope_under_option_constructors() {
    let lib = Prelude::standard().unwrap();
    for (payload, value, ty) in [
        ("item", "{x:7,}", "{x: int}"),
        ("{x:int}", "{x:7,}", "{x: int}"),
        ("unit", "()", "()"),
    ] {
        let src = format!(
            "mod data:
    pub type bag={{v:maybe}}
    my type maybe=opt {payload}
    my type item={{x:int}}
type item={{x:str}}
type maybe=str
pub take(x:data::bag)=x.v
take {{v:just {value},}}"
        );
        let (script, types) = lib.inspect_script(src.clone().into()).unwrap();
        assert_eq!(
            types,
            [("take".into(), Some(format!("{{v: opt {ty}}} -> opt {ty}")))]
        );
        assert!(script.run(&mut Vec::new(), 128).is_ok());
        assert!(compile(&src.replace(value, "true")).is_err());
    }
    let src = "type it=opt item
type item={x:int}
my $cell:it=nil
&cell=just {x:7,}
case $cell: just r -> r.x, nil -> 0";
    assert_eq!(run(src), ["()", "7"]);
    assert!(compile(&src.replace("x:7", "x:false")).is_err());
}

#[test]
fn an_alias_path_respects_a_lexical_std_module() {
    let shadow = r#"mod std:
    pub mod data:
        pub mod opt:
            pub type opt 'a with:
                struct self:
                    value: 'a"#;
    let src = format!(
        "{shadow}
type it=std::data::opt::opt int
pub f(x:it)=x.value
f (std::data::opt::opt {{value:17}})"
    );
    assert_eq!(run(&src), ["17"]);
    for alias in [
        "type it=std::data::opt::opt int\nmy x:it=nil",
        "type it=std::data::opt::opt {x:int}\nmy x:it=nil",
        "type row={p:std::data::opt::opt int}\nmy x:row={p:nil,}",
    ] {
        assert!(
            compile(&format!("{shadow}\n{alias}\nx")).is_err(),
            "{alias}"
        );
    }
}

#[test]
fn empty_lists_and_absent_options_recover_unit_columns() {
    for name in ["()", "unit", "token"] {
        let src = format!(
            "type token=unit
type batch={{items:list {name},head:opt {name}}}
my $b:batch={{items:[],head:nil}}
&b.items=[()]
&b.head=just ()
($b.items,$b.head)"
        );
        assert_eq!(run(&src), ["()", "()", "([()], opt::just ())"]);
        for bad in [
            src.replace("[()]", "[false]"),
            src.replace("just ()", "just false"),
        ] {
            assert!(compile(&bad).is_err(), "{bad}");
        }
    }
    let src = "type pair=(unit,int)
type packet={entry:opt pair}
my $p:packet={entry:nil,}
&p.entry=just ((),7)
$p.entry";
    assert_eq!(run(src), ["()", "opt::just ((), 7)"]);
    assert!(compile(&src.replace("(),7", "false,7")).is_err());
}

#[test]
fn unused_structural_aliases_check_every_constructor_argument() {
    for ty in [
        "list (list H)",
        "array (opt H)",
        "opt (list H)",
        "list (opt H)",
    ] {
        let src = format!("struct H 'a {{v:'a}}\ntype row={{x:{ty}}}");
        let issue = compile(&src).err().expect(&src);
        assert_eq!(&src[issue.range], "H", "{src}");
    }
    for src in [
        "type row={v:opt row}",
        "type cell=opt row\ntype row={child:cell}",
        "type cell=opt {child:cell}",
        "type cell=opt {v:missing}",
        "type row={v:opt int bool}",
        "type row={v:std::data::opt::opt int bool}",
    ] {
        assert!(compile(src).is_err(), "{src}");
    }
}

#[test]
fn grouped_value_record_columns_preserve_the_ordinary_shape() {
    let declarations = r#"type item = int
DECLpub keep(p:SHAPE): [out] SHAPE = {say "seen"; p}
my source = {child:{n:7,hidden:8},empty:{hidden:9,},pair:(13,"ok"),unit:(),xs:[12]}
pub value = keep source
my {x:n=3} = value
(value.child.n, value.empty, value.pair, value.unit, value.xs[0], n)"#;
    let plain = "{child:{n:int},empty:{},pair:(int,str),unit:(),xs:list (item),x?:item}";
    let grouped =
        "{child:({n:(int)}),empty:({}),pair:((int,str)),unit:(()),xs:(list (item)),x?:((item))}";
    let expected =
        "{child: {n: int}, empty: {}, pair: (int, str), unit: (), x?: int, xs: list int}";
    let prelude = Prelude::standard().unwrap();
    for shape in [plain, grouped] {
        for aliased in [false, true] {
            let alias = format!("type payload = {shape}\n");
            let (decl, ty) = if aliased {
                (alias.as_str(), "payload")
            } else {
                ("", shape)
            };
            let source = declarations.replace("DECL", decl).replace("SHAPE", ty);
            let (script, types) = prelude
                .inspect_script(source.clone().into())
                .unwrap_or_else(|e| panic!("{source}: {e:?}"));
            assert_eq!(
                types,
                [
                    (
                        "keep".into(),
                        Some(format!("{expected} -> [out] {expected}"))
                    ),
                    ("value".into(), Some(expected.into())),
                ],
                "{source}",
            );
            let mut stdout = Vec::new();
            assert_eq!(
                script.run(&mut stdout, 100).unwrap(),
                [r#"(7, {}, (13, "ok"), (), 12, 3)"#],
                "{source}",
            );
            assert_eq!(stdout, b"seen\n", "{source}");
        }
    }

    for source in [
        "my r:{x:int}={x:(42,),}\nr",
        "my r:{x:((int))}={x:(42,),}\nr",
        "my r:{x:(int)}={x:true,}\nr",
    ] {
        let e = compile(source).err().unwrap_or_else(|| panic!("{source}"));
        assert_eq!(e.cause, Cause::InconsistentTypes, "{source}");
        assert_eq!(
            &source[e.range],
            source.split('=').nth(1).unwrap().lines().next().unwrap()
        );
    }
    // Commas outside an ordinary scalar group still denote a tuple.
    // A scalar passed to the one-tuple must not become valid by ungrouping.
    assert!(compile("pub keep(p:{x:((int,))}):{x:((int,))}=p\nkeep {x:42,}").is_err());
    assert_eq!(
        run("pub keep(p:((int,))):((int,))=p\nkeep (42,)"),
        ["(42,)"]
    );
    let source = "type payload = {xs:(list (list int))}\nmy p:payload={xs:[[42]],}\np.xs[0][0]";
    assert_eq!(run(source), ["42"]);
}

#[test]
fn grouped_value_record_columns_do_not_change_packet_types() {
    for (source, site) in [
        (
            "act carrier:\n    our take: (int, (int)) -> int\n0",
            "(int)",
        ),
        ("act carrier:\n    our take: () -> (int, (int))\n0", "(int)"),
    ] {
        let e = compile(source).err().unwrap_or_else(|| panic!("{source}"));
        assert_eq!(
            e.cause,
            Cause::Unsupported(yu_syntax::SyntaxKind::ParenthesizedTypeGroup)
        );
        assert_eq!(&source[e.range], site);
    }
    assert_eq!(
        run(r#"act carrier:
    our take: (int, int) -> int
catch carrier::take((19,23)):
    carrier::take (a,b), k -> k (a+b)
    v -> v"#),
        ["42"],
    );
}

#[test]
fn singleton_tuple_columns_keep_shape_through_value_annotations() {
    let prelude = Prelude::standard().unwrap();
    let template = r#"DECLpub pass(p:SHAPE): [out] SHAPE = {say "passed"; p}
pub value = pass {child:{one:(42,),extra:99},extra:100}
my {maybe:fallback=([8],),window:w=(1..3,)} = value
(value.child, value.child.one.0, fallback, w.0)"#;
    let shape = "{child:{one:((int,))},maybe?:(list int,),window?:((range,))}";
    let alias = format!("type payload = {shape}\n");
    let expected = "{child: {one: (int,)}, maybe?: (list int,), window?: (range,)}";
    for (decl, ty) in [("", shape), (alias.as_str(), "payload")] {
        let source = template.replace("DECL", decl).replace("SHAPE", ty);
        let (script, types) = prelude
            .inspect_script(source.clone().into())
            .unwrap_or_else(|e| panic!("{source}: {e:?}"));
        assert_eq!(
            types,
            [
                (
                    "pass".into(),
                    Some(format!("{expected} -> [out] {expected}"))
                ),
                ("value".into(), Some(expected.into())),
            ]
        );
        let mut stdout = Vec::new();
        assert_eq!(
            script.run(&mut stdout, 100).unwrap(),
            ["({one: (42,)}, 42, ([8],), range::within (bound::included 1, bound::included 3))"]
        );
        assert_eq!(stdout, b"passed\n");
    }

    for (value, cause) in [
        ("42", Cause::InconsistentTypes),
        ("()", Cause::InconsistentTypes),
        ("{}", Cause::InconsistentTypes),
        ("(42,43)", Cause::Arity),
    ] {
        let usage = format!("pass {{one:{value},}}");
        let source = format!("pub pass(p:{{one:((int,))}}):{{one:(int,)}}=p\n{usage}");
        let e = compile(&source).err().unwrap_or_else(|| panic!("{source}"));
        assert_eq!(e.cause, cause, "{source}");
        assert_eq!(&source[e.range], usage);
    }
}

#[test]
fn singleton_value_columns_do_not_expand_the_operation_packet_abi() {
    for source in [
        "act carrier:\n    our take: (int,) -> int\n0",
        "act carrier:\n    our take: () -> (int,)\n0",
        "act carrier:\n    our take: (int, (int,)) -> int\n0",
        "act carrier:\n    our take: () -> (int, (int,))\n0",
    ] {
        let e = compile(source).err().unwrap_or_else(|| panic!("{source}"));
        assert_eq!(
            e.cause,
            Cause::Unsupported(yu_syntax::SyntaxKind::ParenthesizedTypeGroup)
        );
        assert_eq!(source[e.range].trim(), "(int,)");
    }
}

#[test]
fn empty_record_annotations_preserve_width_and_distinguish_unit() {
    let declarations = r#"pub width(p:SHAPE): SHAPE = p
pub nested(p:{child:SHAPE}): {child:SHAPE} = p
pub maybe(p:{child?:SHAPE}): {child?:SHAPE} = p
pub effectful(): [out] SHAPE = {say "seen"; {extra:7,}}
pub bound:SHAPE = {extra:8,}
my local:SHAPE = {extra:9,}
my {child:missing={}} = maybe {}
my {child:present={}} = maybe {child:{extra:10,},}
(width {extra:42,}, nested {child:{extra:21,},}, present, missing, bound, local, ({extra:11,} as SHAPE), effectful())"#;
    let prelude = Prelude::standard().unwrap();
    for (prefix, shape) in [("", "{}"), ("type empty_view = (({}))\n", "empty_view")] {
        let source = format!("{prefix}{}", declarations.replace("SHAPE", shape));
        let (script, types) = prelude.inspect_script(source.into()).unwrap();
        assert_eq!(
            types,
            [
                ("width", "{} -> {}"),
                ("nested", "{child: {}} -> {child: {}}"),
                ("maybe", "{child?: {}} -> {child?: {}}"),
                ("effectful", "() -> [out] {}"),
                ("bound", "{}"),
            ]
            .map(|(name, ty)| (name.into(), Some(ty.into())))
        );
        let mut stdout = Vec::new();
        assert_eq!(
            script.run(&mut stdout, 100).unwrap(),
            ["({}, {child: {}}, {}, {}, {}, {}, {}, {})"]
        );
        assert_eq!(stdout, b"seen\n");

        for (source, site) in [
            ("pub width(p:SHAPE):SHAPE=p\nwidth ()", "width ()"),
            ("pub unit_only(p: ()): () = p\nunit_only {}", "unit_only {}"),
            ("my bad:SHAPE = ()\n0", "()"),
            ("my bad=(() as SHAPE)\n0", "(() as SHAPE)"),
            ("pub bad():SHAPE=()\nbad()", "()"),
            (
                "pub narrowed():SHAPE={extra:1,}\n(narrowed()).extra",
                "(narrowed()).extra",
            ),
            (
                r#"pub bad(): [] SHAPE = {say "seen"; {extra:7,}}
0"#,
                "[]",
            ),
        ] {
            let source = format!("{prefix}{}", source.replace("SHAPE", shape));
            let diagnostic = compile(&source).err().unwrap_or_else(|| panic!("{source}"));
            assert_eq!(diagnostic.cause, Cause::InconsistentTypes, "{source}");
            assert_eq!(
                source[diagnostic.range].trim(),
                site.replace("SHAPE", shape),
                "{source}"
            );
        }
    }
}

#[test]
fn empty_record_annotations_do_not_change_operation_packets() {
    use yu_syntax::SyntaxKind::{NamedRecordType, TypeExpression};
    for (source, spelling, kind) in [
        (
            "act carrier:\n    our take: (int, {}) -> int\n0",
            "{}",
            NamedRecordType,
        ),
        (
            "act carrier:\n    our take: () -> (int, {})\n0",
            "{}",
            NamedRecordType,
        ),
        (
            "type empty_view = {}\nact carrier:\n    our take: (int, empty_view) -> int\n0",
            "empty_view",
            TypeExpression,
        ),
        (
            "type empty_view = {}\ntype wrapper = {child:empty_view}\nact carrier:\n    our take: () -> (int, wrapper)\n0",
            "wrapper",
            TypeExpression,
        ),
        (
            "type payload = {value:int}\nact carrier:\n    our take: (int, payload) -> int\n0",
            "payload",
            TypeExpression,
        ),
    ] {
        let diagnostic = compile(source).err().unwrap_or_else(|| panic!("{source}"));
        assert_eq!(diagnostic.cause, Cause::Unsupported(kind));
        let start = source.rfind(spelling).unwrap();
        assert_eq!(diagnostic.range, start..start + spelling.len());
    }
    assert_eq!(
        run(
            "act ping:\n    our send: () -> ()\ncatch ping::send():\n    ping::send(), k -> k ()\n    x -> x"
        ),
        ["()"]
    );
}

#[test]
fn a_record_alias_resolves_closed_tag_fields_at_the_declaration() {
    let src = "mod origin:
    my type number = float
    pub type state = {tag: :ready | :some number}
type number = str
type packet = {payload: origin::state}
pub read(x:packet) = case x.payload.tag: :ready -> 0.0, :some v -> v
read {payload: {tag: :some 7,},}
read {payload: {tag: :ready,},}";
    assert_eq!(run(src), ["7.0", "0.0"]);
    let (_, types) = Prelude::standard()
        .unwrap()
        .inspect_script(src.into())
        .unwrap();
    assert_eq!(
        types,
        [(
            "read".into(),
            Some("{payload: {tag: :ready | :some float}} -> float".into())
        )]
    );

    for src in [
        "type never_tag = {tag?: :{}}\nmy f(x:never_tag) = x\nmy bad() = f {tag: :ready,}",
        "type state = {tag: :{ready, some int}}\nmy bad():state = {tag: :some false,}",
        "type state = {tag: :a int}\nmy f(x:state) = x\nmy bad() = f {tag: :other,}",
    ] {
        let err = compile(src).err().expect(src);
        assert_eq!(err.cause, Cause::InconsistentTypes, "{src}");
    }
    for src in [
        "type row = {tag: :some row}\n0",
        "type row = {tag: :some missing}\n0",
    ] {
        assert!(compile(src).is_err(), "{src}");
    }
    let src = "type row = {tag: :ready | :ready}\n0";
    let err = compile(src).err().expect(src);
    assert_eq!(err.cause, Cause::Duplicate("ready".into()));
    assert_eq!(err.range.start, src.rfind("ready").unwrap());
}

#[test]
fn record_aliases_check_uses_without_creating_values() {
    let declarations = "type payload = {value?:int}\n";
    for (suffix, cause, site) in [
        ("say payload", Cause::Unknown("payload".into()), "payload"),
        (
            "pub wrong(p:payload):payload=p\nwrong {value:true,}",
            Cause::InconsistentTypes,
            "wrong {value:true,}",
        ),
        (
            "my p:payload = {value:true,}\n0",
            Cause::InconsistentTypes,
            "{value:true,}",
        ),
        (
            "my x = ({value:true,} as payload)\n0",
            Cause::InconsistentTypes,
            "({value:true,} as payload)",
        ),
        (
            r#"pub wrong(): [] payload = {say "seen"; {value:7,}}
0"#,
            Cause::InconsistentTypes,
            "[]",
        ),
    ] {
        let source = format!("{declarations}{suffix}");
        let e = compile(&source).err().unwrap_or_else(|| panic!("{source}"));
        assert_eq!(e.cause, cause, "{source}");
        assert_eq!(source[e.range].trim(), site, "{source}");
    }
    let invalid = "type outer = {field:inner}\ntype inner = {value:int,value:int}\n0";
    let duplicate = compile(invalid).err().unwrap();
    assert_eq!(duplicate.cause, Cause::Duplicate("value".into()));
    let at = invalid.rfind("value:int").unwrap();
    assert_eq!(duplicate.range, at..at + "value:int".len());
    for src in [
        "type recursive = {item:recursive}\n0",
        "type first = {item:second}\ntype second = first\n0",
        "type unknown = {item:missing}\n0",
        "type generic 'a = {item:'a}\n0",
    ] {
        assert!(compile(src).is_err(), "{src}");
    }
}

#[test]
fn record_aliases_preserve_builtin_columns_and_bound_nested_expansion() {
    let src = "type range = int
type payload = {span:range,n:int}
pub keep (p:payload): payload = p
(keep {span:1..3,n:42}).n";
    let (script, types) = Prelude::standard()
        .unwrap()
        .inspect_script(src.into())
        .unwrap();
    assert_eq!(
        types,
        [(
            "keep".into(),
            Some("{n: int, span: range} -> {n: int, span: range}".into())
        )],
    );
    assert_eq!(script.run(&mut Vec::new(), 100).unwrap(), ["42"]);
    for src in [
        "type range = {item:range}\n0",
        "type first = {item:range}\ntype range = first\n0",
    ] {
        assert!(compile(src).is_err(), "{src}");
    }

    let mut nested = "type item0 = {value:int}\n".to_string();
    for index in 1..=20 {
        nested.push_str(&format!(
            "type item{index} = {{left:item{},right:item{}}}\n",
            index - 1,
            index - 1,
        ));
    }
    nested.push('0');
    assert!(compile(&nested).is_err());
}

#[test]
fn alias_grouping_does_not_erase_tuples_or_resolve_cycles() {
    for src in [
        "type n = (int,)\nmy wrong : n = 7\nwrong",
        "type n = ((int, int))\nmy wrong : n = 7\nwrong",
        "type a = (b)\ntype b = ((a))\n0",
    ] {
        assert!(compile(src).is_err(), "{src}");
    }
}

#[test]
fn both_role_paths_use_the_canonical_key() {
    let top = "type meters=int
type flag=bool
role Decode 'a:
    type value
    our a.decode: value
impl Decode meters:
    type value = flag
    our n.decode = n == 0
(0).decode";
    assert_eq!(run(top), ["true"]);
    let attached = "type key=int
type result=int
role Index 'table 'key:
    type item
    our table.lookup: 'key -> item
struct entry { x: int } with:
    impl Index(key, item = result):
        our row.lookup _ = row.x
my t = entry { x: 42 }
t.lookup 0";
    assert_eq!(run(attached), ["42"]);
}

#[test]
fn reject_duplicate_names_and_do_not_erase_nominal_declarations() {
    let e = compile("type meters=int\ntype meters=bool\n0")
        .err()
        .unwrap();
    assert_eq!(e.cause, Cause::Duplicate("meters".into()));
    for src in [
        "type a=b\ntype b=a\n0",
        "type a=a\n0",
        "type a=missing\n0",
        "type a\n0",
        "type a=list int str\n0",
        "type a=list\n0",
    ] {
        assert!(compile(src).is_err(), "{src}");
    }
}

#[test]
fn a_saturated_alias_is_the_same_type_as_its_expansion() {
    let src = "type a=list int\nmy one:a=[1,2]\none[1]";
    assert_eq!(run(src), ["2"]);
    assert_eq!(run(src), run(&src.replace("one:a", "one:list int")));
    for ty in ["a", "list int"] {
        let err = compile(&format!("type a=list int\nmy one:{ty}=[true]\nsay 7"))
            .err()
            .unwrap();
        assert_eq!(err.cause, Cause::InconsistentTypes);
    }
}

#[test]
fn a_long_chain_is_resolved_once_without_recursive_calls() {
    let mut src = String::new();
    for i in 0..1000 {
        src.push_str(&format!("type t{i}=t{}\n", i + 1));
    }
    src.push_str("type t1000=int\nmy x:t0=40\nmy y:t999=2\nx+y");
    assert_eq!(run(&src), ["42"]);
}

#[test]
fn unit_is_the_empty_tuple_in_effects_and_value_annotations() {
    let src = r#"type answer = empty
type empty = ()
type input = unit
act ping:
    our ask: input -> answer
our send(x: unit): [ping] answer = ping::ask x
our keep(x: ()): input = x
my v: input = ()
catch send (keep v):
    ping::ask(), k -> k ()
    x -> x"#;
    let (code, types) = Prelude::standard()
        .unwrap()
        .inspect_script(src.into())
        .unwrap();
    assert_eq!(
        types,
        [
            ("send".into(), Some("() -> [ping] ()".into())),
            ("keep".into(), Some("() -> ()".into())),
        ]
    );
    assert_eq!(code.run(&mut Vec::new(), 100).unwrap(), ["()"]);
    for src in [
        "my x: unit = {}",
        "my x: unit = ((),)",
        "type empty = ()\nmy x: empty = 1",
        "our f(): unit = 1",
        "my f(p: int -> unit) = p\nf 2",
        "my f(p: int -> unit) = p\nf {x: 2}",
    ] {
        assert!(
            matches!(
                compile(src),
                Err(Diagnostic {
                    cause: Cause::InconsistentTypes,
                    ..
                })
            ),
            "{src}"
        );
    }
}

const PLACES: &str = "struct p {x: int, y: int} with:
    our a.sum = a.x + a.y
enum e:
    c int
    n
type t = p
type u = t
type te = e
type tp = (u, int)
";

/// The output of a program that names `p` and `e`, and of the program that
/// names their aliases instead.
fn same_with_aliases(source: &str, expected: &str) {
    let aliased = source
        .replace("{p}", "u")
        .replace("{e}", "te")
        .replace("{pair}", "tp");
    let direct = source
        .replace("{p}", "p")
        .replace("{e}", "e")
        .replace("{pair}", "(p, int)");
    for body in [direct, aliased] {
        let source = format!("{PLACES}{body}");
        let mut output = Vec::new();
        compile(&source)
            .unwrap_or_else(|e| panic!("{source}: {e:?}"))
            .run(&mut output, 2_000)
            .unwrap();
        assert_eq!(String::from_utf8(output).unwrap(), expected, "{source}");
    }
}

#[test]
fn an_alias_of_a_nominal_type_stands_where_the_type_can() {
    for (source, expected) in [
        (
            "our f(a: {p}): {p} = a\nsay: (f (p {x: 1, y: 2})).sum",
            "3\n",
        ),
        ("my d: {p} = p {x: 1, y: 2}\nsay d.sum", "3\n"),
        (
            "my d: list {p} = [p {x: 1, y: 2}]\nsay d",
            "[p { x: 1, y: 2 }]\n",
        ),
        (
            "our f(d: {pair}) = case d:\n    (a, b) -> a.sum + b\nsay: f (p {x: 1, y: 2}, 3)",
            "6\n",
        ),
        (
            "struct o {q: {p}}\nsay: (o {q: p {x: 1, y: 2}}).q.sum",
            "3\n",
        ),
        (
            "enum w:\n    k {p}\nsay: case w::k (p {x: 1, y: 2}):\n    w::k a -> a.sum",
            "3\n",
        ),
        (
            "our f(g: {p} -> {p}) = (g (p {x: 1, y: 2})).sum\nsay: f \\a -> a",
            "3\n",
        ),
        (
            "our f(g: int -> {e}) = case g 4:\n    e::c k -> k\n    e::n -> 0\nsay: f \\a -> e::c a",
            "4\n",
        ),
        (
            "our f(a: {e}) = case a:\n    e::c k -> k\n    e::n -> 0\nsay: f: e::c 3",
            "3\n",
        ),
        (
            "act q:\n    our get: int -> {p}\nsay: (catch q::get 1:\n    q::get k, r -> r (p {x: k, y: 2})).sum",
            "3\n",
        ),
        (
            "impl Display {p}:\n    our a.show = \"P\"\nsay: p {x: 1, y: 2}",
            "P\n",
        ),
        (
            "impl Eq {p}:\n    our a.eq b = a.x == b.x\nsay: p {x: 1, y: 2} == p {x: 1, y: 3}",
            "true\n",
        ),
    ] {
        same_with_aliases(source, expected);
    }
}

#[test]
fn a_conversion_sees_the_type_that_an_alias_names() {
    for (source, expected) in [
        (
            "our cast(a: int): {p} = p {x: a, y: 2}\nour f(a: p) = a.sum\nsay: f 3",
            "5\n",
        ),
        (
            "our cast(a: int): p = p {x: a, y: 2}\nour f(a: {p}) = a.sum\nsay: f 3",
            "5\n",
        ),
        (
            "our cast(a: int): p = p {x: a, y: 2}\nour f(a: ({p})) = a.sum\nsay: f 3",
            "5\n",
        ),
        (
            "our cast(a: int): p = p {x: a, y: 2}\nour f(a: int): {p} = a\nsay: (f 1).sum",
            "3\n",
        ),
        (
            "our cast(a: int): p = p {x: a, y: 2}\nour f(a: {pair}) = case a:\n    (z, w) -> z.sum + w\nsay: f (3, 4)",
            "9\n",
        ),
        (
            "our cast(a: int): p = p {x: a, y: 2}\nstruct o {q: {p}}\nsay: (o {q: 3}).q.sum",
            "5\n",
        ),
        (
            "our cast(a: {p}): int = a.sum\nmy d: int = p {x: 1, y: 2}\nsay d",
            "3\n",
        ),
    ] {
        same_with_aliases(source, expected);
    }
    // Two names of one type give one conversion.
    let twice = "our cast(a: int): p = p {x: a, y: 2}\nour cast(a: int): u = p {x: a, y: 3}";
    assert_eq!(
        compile(&format!("{PLACES}{twice}")).err().unwrap().cause,
        Cause::InvalidConstruction
    );
}

#[test]
fn nominal_fields_of_record_aliases_resolve_in_the_declaration_scope() {
    let flat = "type payload={h:X}
type X=H
struct H {n:list int}
struct B {n:list int}
pub f(m:payload)=
    my h=m.h
    my g()=h.n[0]
    g()
f {h:H {n:[7],},}";
    let (script, types) = Prelude::standard()
        .unwrap()
        .inspect_script(flat.into())
        .unwrap();
    assert_eq!(types, [("f".into(), Some("{h: H} -> int".into()))]);
    assert_eq!(script.run(&mut Vec::new(), 128).unwrap(), ["7"]);
    assert!(compile(&flat.replace("h:H {", "h:B {")).is_err());

    for owner in ["H", "model::H", "model::X"] {
        for kind in ["list", "array"] {
            let source = format!(
                "mod model:
    pub struct H {{n:list int}}
    pub type X=H
use model::*
struct B {{n:list int}}
type payload={{h:{kind} {owner}}}
pub f(m:payload)=m.h[0].n[0]
f {{h:[H {{n:[7],}}],}}"
            );
            assert_eq!(run(&source), ["7"]);
            assert!(
                compile(&source.replace("[H {", "[B {")).is_err(),
                "{source}"
            );
        }
    }
}

#[test]
fn appending_anonymous_rows_checks_declared_nominal_columns_even_after_empty_lists() {
    for init in ["", "{v:A {x:1,},}"] {
        let source = format!(
            "struct A {{x:int}}
struct B {{x:int}}
type row={{v:A}}
my xs:list row=[{init}]
xs+[{{v:A {{x:2,}},}}]"
        );
        assert!(compile(&source).is_ok(), "{source}");
        assert!(
            compile(&source.replace("A {x:2", "B {x:2")).is_err(),
            "{source}"
        );
    }
    for src in [
        "type row={v:Missing}\n0",
        "type row={v:list Missing}\n0",
        "type row={v:A}\nstruct A 'x {x:'x}\n0",
        "struct A {x:int}\ntype row={v:A}\nact X:\n    our take: row -> int\n0",
    ] {
        let issue = compile(src).err().expect(src);
        assert!(
            matches!(issue.cause, Cause::Unsupported(_)),
            "{src}: {issue:?}"
        );
    }
}

#[test]
fn an_alias_of_a_nominal_type_is_only_a_type() {
    for source in [
        "my d: u = 3",
        "our f(g: int -> u) = g 1\nf \\a -> a",
        "my d: tp = (1, 1)",
        "say u",
        "u {x: 1, y: 2}",
        "te::c 1",
        "type w = list p\nmy d: w = [1]",
    ] {
        assert!(compile(&format!("{PLACES}{source}")).is_err(), "{source}");
    }
}

#[test]
fn an_inferred_type_names_the_type_behind_an_alias() {
    let source = format!("{PLACES}our f(a: u, b: te): u = a\nour g(a: tp) = 1");
    let (_, types) = Prelude::standard()
        .unwrap()
        .inspect_script(source.as_str().into())
        .unwrap();
    for (name, ty) in [("f", "p -> e -> p"), ("g", "(p, int) -> int")] {
        assert!(types.contains(&(name.into(), Some(ty.into()))), "{types:?}");
    }
}

#[test]
fn transparent_any_keeps_the_value_and_hides_its_type() {
    let src = r#"type opaque=(any)
type hidden=opaque
type values=list hidden
our pass(x:hidden)=x
our head(xs:values)=xs[0]
our mask(x:int):opaque=x
pass (true,3)
head [1,2]
mask 42"#;
    let (code, types) = Prelude::standard()
        .unwrap()
        .inspect_script(src.into())
        .unwrap();
    assert_eq!(
        types,
        [
            ("pass".into(), Some("any -> any".into())),
            ("head".into(), Some("list any -> any".into())),
            ("mask".into(), Some("int -> any".into())),
        ]
    );
    assert_eq!(
        code.run(&mut Vec::new(), 100).unwrap(),
        ["(true, 3)", "1", "42"]
    );

    for src in [
        "type hidden=any\nour narrow(x:hidden):int=x",
        "type hidden=any\nour head(x:list hidden):int=x[0]",
        "type values=list any\nour keep(xs:values)=xs\nmy xs:list int=[1]\nkeep xs",
    ] {
        assert_eq!(
            compile(src).err().expect(src).cause,
            Cause::InconsistentTypes,
            "{src}"
        );
    }
}

#[test]
fn an_any_leaf_in_an_applied_alias_checks_only_the_other_fields_storage() {
    let decl = "type pair 't=(any,'t)\nour last(x:pair int)=x.1";
    assert_eq!(
        run(&format!("{decl}\nlast ({{a:true,}},2)\nlast (false,3)")),
        ["2", "3"]
    );
    for src in [
        format!("{decl}\nlast (false,true)"),
        "type pair 't=(any,'t)\nour bad(x:pair int):int=x.0".into(),
    ] {
        assert_eq!(
            compile(&src).err().expect(&src).cause,
            Cause::InconsistentTypes,
            "{src}"
        );
    }
}

#[test]
fn sequences_of_record_aliases_keep_their_declaration_scope() {
    let src = r#"mod data:
    pub type table = array rows
    my type rows = list row
    my type row = {n:number,value:any}
    my type number = float
type number = str
type row = {n:str,value:int}
type rows = list row
our get(p:data::table) = p[0][0].n
my $p:data::table=[[{n:4,value:7}]]
&p[0][0].value=(1,true)
get $p
$p[0][0].value"#;
    let (script, types) = Prelude::standard()
        .unwrap()
        .inspect_script(src.into())
        .unwrap();
    assert_eq!(
        types,
        [(
            "get".into(),
            Some("array (list {n: float, value: any}) -> float".into())
        )]
    );
    assert_eq!(
        script.run(&mut Vec::new(), 128).unwrap(),
        ["()", "4.0", "(1, true)"]
    );
    assert!(compile(&src.replace("n:4", "n:true")).is_err());
    assert!(compile(&format!("{src}\n$p[0][0].value + 1")).is_err());

    let src = r#"type row=list any
type col=array row
my $p:{v:col}={v:[[7]],}
&p.v[0][0]=(1,true)
$p.v[0][0]"#;
    assert_eq!(run(src), ["()", "(1, true)"]);
}

#[test]
fn structural_sequence_aliases_check_unused_fields_cycles_and_arity() {
    for src in [
        "type rows=list {w:int,w:bool}",
        "type rows=array {w:missing}",
        "type rows=list row\ntype row={children:rows}",
        "type rows=array {x:rows}",
        "type rows=list {w:int} bool",
        "type row={w:int}\ntype rows=array row\nmy xs:rows int=[]",
    ] {
        assert!(compile(src).is_err(), "{src}");
    }
    assert_eq!(
        run(
            "type cells=list {n:int}\ntype bucket={xs:cells}\nour get(p:bucket)=p.xs[0].n\nget {xs:[{n:7,}],}"
        ),
        ["7"]
    );
}

#[test]
fn an_effect_row_keeps_the_value_alias_and_the_declared_permission() {
    let src = r#"type xs=list {x:float,y:int}
our keep(p:xs): [out] xs={say "ok";p}
keep [{x:4,y:3}]"#;
    let (script, types) = Prelude::standard()
        .unwrap()
        .inspect_script(src.into())
        .unwrap();
    assert_eq!(
        types,
        [(
            "keep".into(),
            Some("list {x: float, y: int} -> [out] list {x: float, y: int}".into())
        )]
    );
    let mut out = Vec::new();
    assert_eq!(script.run(&mut out, 100).unwrap(), ["[{x: 4.0, y: 3}]"]);
    assert_eq!(out, b"ok\n");
    assert!(compile(&src.replace("[out]", "[]")).is_err());
    assert!(compile(&src.replace(";p}", ";[true]}")).is_err());
    assert_eq!(
        run("type values=list int\nour f ():[out] values={say 1;[4]}\nf ()"),
        ["[4]"]
    );
}

#[test]
fn record_fields_expand_aliases_of_whole_lists_and_arrays() {
    for kind in ["list", "array"] {
        let src = format!(
            "type values={kind} any
type row={{v:values,n:int}}
my $p:list row=[{{v:[7,true],n:1,}}]
&p[0]={{v:[(1,2),true],n:2,}}
$p[0].v[0]
$p[0].n+1"
        );
        assert_eq!(run(&src), ["()", "(1, 2)", "3"]);
        assert!(compile(&format!("{src}\n$p[0].v[1]+1")).is_err());

        let src = format!(
            "type values={kind} int
our first(obj:{{v:values,n:int}})=obj.v[0]+obj.n
first {{v:[7,8],n:1,}}"
        );
        assert_eq!(run(&src), ["8"]);
        assert!(compile(&src.replace("[7,8]", "[true]")).is_err());
    }
}

#[test]
fn any_list_fields_resolve_in_the_record_declaration_scope() {
    let src = "type row={v:list any,n:int}
my p:list row=[{v:[7,(2,true)],n:1,},{n:2,v:[false],}]
p[0].v[1]
p[0].n+p[1].n";
    assert_eq!(run(src), ["(2, true)", "3"]);
    assert!(compile(&format!("{src}\np[0].v[0]+1")).is_err());

    let src = "type hidden=any
type row={v:list hidden,n:int}
my $o:list row=[{v:[7,true],n:1,}]
&o[0]={v:[true,1],n:2,}
$o[0].v[1]";
    assert_eq!(run(src), ["()", "1"]);
    assert!(compile(&format!("{src}\n$o[0].v[1]+1")).is_err());
    assert_eq!(
        run("type hidden=any\nmy obj:{v:list hidden}={v:[7,true],}\nobj.v[1]"),
        ["true"]
    );
    assert_eq!(
        run("type hidden=any\nmy obj:{v:hidden}={v:(true,7),}\nobj.v"),
        ["(true, 7)"]
    );

    // A forward reference named any still orders declarations and
    // participates in cycles, just like every other alias.
    let src = "type row={v:list any,n:int}
type any=int
my obj:row={v:[7,2],n:1,}
obj.v[1]+1";
    assert_eq!(run(src), ["3"]);
    assert!(compile(&src.replace("[7,2]", "[7,true]")).is_err());
    assert!(compile("type row={v:list any,n:int}\ntype any=row").is_err());
    assert!(compile("type row={v:list missing,n:int}").is_err());
    assert_eq!(
        compile("type row={v:list any,n:int}\nmy a:list int=[1,2]\nmy obj:row={v:a,n:1,}")
            .err()
            .unwrap()
            .cause,
        Cause::InconsistentTypes
    );
}

#[test]
fn stored_arrow_endpoints_follow_aliases_of_any() {
    let src = r#"type hidden=any
my drop(x:any)=42
my call:hidden -> int=drop
my mask:int -> hidden=\x -> x
call (true,1)
mask 4"#;
    assert_eq!(run(src), ["42", "4"]);
    assert_eq!(
        compile(&format!("{src}\nmy x:int=mask 1"))
            .err()
            .unwrap()
            .cause,
        Cause::InconsistentTypes
    );
    assert_eq!(
        run("type any=int\ntype hidden=any\nour add(x:hidden)=x+1\nadd 2"),
        ["3"]
    );
}

#[test]
fn product_aliases_check_nominal_arguments_in_the_declaration_scope() {
    let declarations = "struct R 'a {n:'a}\nstruct F 'f {v:'f int}\ntype seq 'a = list 'a";
    for (field, value, use_field) in [
        ("R int", "R {n:7}", "r.x.n"),
        ("F R", "F {v:R {n:7}}", "r.x.v.n"),
        ("R (seq int)", "R {n:[7]}", "r.x.n[0]"),
        ("list (R int)", "[R {n:7}]", "r.x[0].n"),
        (
            "opt (R int)",
            "just (R {n:7})",
            "case r.x: just v -> v.n, _ -> 0",
        ),
    ] {
        let src = format!(
            "{declarations}\ntype row = {{x:{field}}}\nmy r:row={{x:{value},}}\n{use_field}"
        );
        assert_eq!(run(&src), ["7"], "{src}");
    }
    for field in [
        "R int bool",
        "F int",
        "R (R int bool)",
        "list (R int bool)",
        "opt (F int)",
    ] {
        let src = format!("{declarations}\ntype row = {{x:{field}}}\n7");
        let e = compile(&src).err().unwrap_or_else(|| panic!("{src}"));
        assert!(
            matches!(e.cause, Cause::InconsistentKinds { .. }),
            "{src}: {e:?}"
        );
    }
    for field in ["R row", "R (list row)", "R unknown"] {
        let src = format!("{declarations}\ntype row = {{x:{field}}}\n7");
        assert!(compile(&src).is_err(), "{src}");
    }
    let bad =
        format!("{declarations}\ntype row = {{x:R int}}\nmy r:row={{x:R {{n:false}},}}\nr.x.n");
    assert_eq!(compile(&bad).err().unwrap().cause, Cause::InconsistentTypes);
}
