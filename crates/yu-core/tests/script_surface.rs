#![cfg(feature = "syntax")]
//! §3.9 and §3c. Sugar uses ordinary application and control boundaries.
use yu_core::effect::nominal::syntax::{Cause, Diagnostic, Prelude, script::Script};

fn compile(src: &str) -> Result<Script, Diagnostic> {
    Prelude::standard().unwrap().compile_script(src.into())
}

fn run(src: &str) -> (Vec<String>, String) {
    let code = compile(src).unwrap_or_else(|e| panic!("{src}: {e:?}"));
    let mut out = Vec::new();
    let roots = code.run(&mut out, 100).unwrap();
    (roots, String::from_utf8(out).unwrap())
}

#[test]
fn directly_tagged_nested_positional_payloads() {
    let source = include_str!("fixtures/tagged-nested-tuple.yu");
    assert_eq!(run(source).1, "41\n41.0\n41\n41\n43\n43.0\n");
    let prelude = Prelude::standard().unwrap();
    let (_, types) = prelude.inspect_script(source.into()).unwrap();
    assert_eq!(
        types,
        [
            ("pick".into(), Some("int -> bool -> [out] int".into())),
            ("deep".into(), Some("int -> [out] float".into())),
        ]
    );
    let head = "our p(n:int)=case (:pt ((n,true),2)): :pt ((a,b),c)->a, ";
    for tail in ["say 3", "say: p 41"] {
        for (arm, expected) in [
            (
                ":pt ((d,e),f)->{my wrong:int=true;wrong}",
                Cause::InconsistentTypes,
            ),
            (":pt ((d,e),f) if 3->d", Cause::InconsistentTypes),
            (":pt ((d,(e:float)),f)->d", Cause::InconsistentTypes),
            (":pt ((d,e),d)->d", Cause::Duplicate("d".into())),
        ] {
            let source = format!("{head}{arm}\n{tail}");
            let err = prelude
                .compile_script(source.clone().into())
                .err()
                .expect(&source);
            assert_eq!(err.cause, expected, "{source}: {err:?}");
        }
    }
    // A labeled case makes graph inference decline this body. Lowering
    // must nevertheless check the dormant arm when the function is called.
    let source = format!(
        "{head}:pt ((d,e),f)->{{my ignored=(case 'go 0: _->0);my wrong:int=true;0}}\nsay: p 41"
    );
    let err = prelude
        .compile_script(source.clone().into())
        .err()
        .expect(&source);
    assert_eq!(err.cause, Cause::InconsistentTypes, "{err:?}");
    let incomplete = "our p(n:int,b:bool)=case (:pt ((n,b),2)): :pt ((x,true),y)->x, :pt ((x,false),y) if b->y\nsay: p(0,true)";
    let err = prelude
        .compile_script(incomplete.into())
        .err()
        .expect(incomplete);
    assert_eq!(err.cause, Cause::NonExhaustiveCase, "{err:?}");
}

#[test]
fn positional_pattern_type_names_resolve_before_demand() {
    let library = Prelude::standard().unwrap();
    for source in [
        "our p()={my (_:missing_type,x)=(1,2);x}\nsay 3",
        "our p()={my (u:missing_type,x)=(1,2);x}\nsay: p()",
        "our p()={my ((u:((missing_type)),x),y)=((1,2),3);x+y}\nsay 3",
        "our p()={my (_:missing_type,)=(1,);2}\nsay 3",
        "our p()={my ((u:missing_type,x))=(1,2);x}\nsay 3",
        "our p()={my (u:missing_type,x:other_missing)=(1,2);x}\nsay 3",
        r"our p()={my f=\((_:missing_type,x))->x;2}
say 3",
        r"our p=\((_:missing_type,x))->x
say 3",
        "our p((_:missing_type,x))=x\nsay 3",
        "our p()={my g((_:missing_type,x))=x;2}\nsay 3",
        "my (u:missing_type,x)=(1,2)\nsay 3",
    ] {
        let issue = library.compile_script(source.into()).err().expect(source);
        assert_eq!(
            issue.cause,
            Cause::Unknown("missing_type".into()),
            "{source}: {issue:?}"
        );
        assert_eq!(&source[issue.range], "missing_type");
    }

    let source = include_str!("fixtures/positional-type-names.yu");
    assert_eq!(run(source).1, "42\n42\n41\n2\n2\n");
    // A known type in ordinary callable tuple formals should not block
    // a declaration independently of whether the function is demanded.
    for source in [
        "our p((u:int,x))=u+x\nsay 3",
        r"our p=\((_:int,x))->x
say 3",
        "our p()={my g((u:int,x))=u+x;2}\nsay 3",
        r"our p()={my f=\((_:int,x))->x;2}
say 3",
    ] {
        assert_eq!(run(source).1, "3\n", "{source}");
    }
    // Resolve a type leaf at its own lexical site.
    let scoped = "type scalar=bool
mod m:
    type scalar=int
    pub p()={my (u:scalar,x)=(41,1);u+x}
say: m::p()";
    assert_eq!(run(scoped).1, "42\n");
    let bad = "our p()={my (_:int,x)=(true,2);x}\nsay 3";
    assert_eq!(
        library.compile_script(bad.into()).err().expect(bad).cause,
        Cause::InconsistentTypes
    );
    let duplicate = "our p()={my (x:int,x)=(1,2);x}\nsay 3";
    assert_eq!(
        library
            .compile_script(duplicate.into())
            .err()
            .expect(duplicate)
            .cause,
        Cause::Duplicate("x".into())
    );
}

#[test]
fn local_named_function_signatures_resolve_before_demand() {
    let library = Prelude::standard().unwrap();
    for source in [
        "our p()={my g(x:missing_type)=1;2}\nsay 3",
        "our p()={my g(x:missing_type)=1;g 41}\nsay: p()",
        "our p()={my g(_:missing_type)=1;2}\nsay 3",
        "our p()={my g(x:list ((missing_type)))=1;2}\nsay 3",
        "our p()={my g(_:array missing_type)=1;2}\nsay 3",
        "our p()={my g():missing_type=1;2}\nsay 3",
        "our p()={my g():missing_type=1;g()}\nsay: p()",
        "our p()={my g():((missing_type))=1;2}\nsay 3",
        r"our p=\()->{my g(x:missing_type)=1;2}
say 3",
    ] {
        let issue = library.compile_script(source.into()).err().expect(source);
        assert_eq!(
            issue.cause,
            Cause::Unknown("missing_type".into()),
            "{source}: {issue:?}"
        );
        assert_eq!(&source[issue.range], "missing_type");
    }
    let source = include_str!("fixtures/local-function-type-names.yu");
    assert_eq!(run(source).1, "42\n42\n41\n2\n");
    let (_, types) = library.inspect_script(source.into()).unwrap();
    assert_eq!(
        types,
        [
            ("formal_view".into(), Some("() -> int".into())),
            ("result_view".into(), Some("() -> int".into())),
            ("formal_effect".into(), Some("() -> [out] int".into())),
        ]
    );

    // Use the lexical alias at the declaration, not its outer namesake.
    let scoped = "type scalar=bool
mod m:
    type scalar=int
    pub p()={my g(x:scalar)=x+1;g 41}
say: m::p()";
    assert_eq!(run(scoped).1, "42\n");
}

#[test]
fn discarded_and_grouped_local_annotations_resolve_before_demand() {
    let library = Prelude::standard().unwrap();
    for source in [
        "our p()={my _:missing_type=1;2}\nsay 3",
        "our p()={my _:missing_type=1;2}\nsay: p()",
        r"our p()={my f=\(_:missing_type)->1;2}
say 3",
        r"our p()={my f=\(_:missing_type)->1;f 41}
say: p()",
        r"our p=\()->{my _:((missing_type))=1;2}
say 3",
        "our p()={my (_:missing_type)=1;2}\nsay 3",
        "our p()={my (n:missing_type)=1;2}\nsay 3",
        r"our p()={my f=\((_:list ((missing_type))))->1;2}
say 3",
        // The declaration's root-formal checks already use the same resolver.
        "our p(_:missing_type)=1\nsay 3",
        r"our p=\(_:missing_type)->1
say 3",
    ] {
        let issue = library.compile_script(source.into()).err().expect(source);
        assert_eq!(
            issue.cause,
            Cause::Unknown("missing_type".into()),
            "{source}: {issue:?}"
        );
        assert_eq!(&source[issue.range], "missing_type");
    }
    let source = include_str!("fixtures/discarded-local-type-names.yu");
    assert_eq!(run(source).1, "41\n2\n1\n2\n2\n2\n");
    for source in [
        "our p()={my _:int=true;2}\nsay 3",
        r"our p()={my f=\(_:int)->1;f true}
say: p()",
    ] {
        let issue = library.compile_script(source.into()).err().expect(source);
        assert_eq!(issue.cause, Cause::InconsistentTypes, "{source}: {issue:?}");
    }
}

#[test]
fn direct_named_lambda_body_resolves_written_names_before_demand() {
    let prelude = Prelude::standard().unwrap();
    for source in [
        r"our f=\()->{my x:missing_type=1;2}
say 3",
        r"our f=\()->{my g=\(x:list ((missing_type)))->1;2}
say 3",
        r"our f=\x->\(y:missing_type)->1
say 3",
        r"our f:()->int=\()->{my x:missing_type=1;2}
say 3",
        // The direct root formal still uses the declaration's signature check.
        r"our f=\(x:((missing_type)))->1
say 3",
    ] {
        let issue = prelude.compile_script(source.into()).err().expect(source);
        assert_eq!(issue.cause, Cause::Unknown("missing_type".into()));
        assert_eq!(&source[issue.range], "missing_type");
    }
    // Resolve the type where the lambda is written, not in the caller's module.
    let scoped = r"type scalar=int
mod m:
    type scalar=bool
    pub f=\()->{my g=\(x:scalar)->x;g true}
say: m::f()";
    assert_eq!(run(scoped).1, "true\n");
    let forward = r"our f=\()->{my g=\(x:later)->x+1;g 41}
type later=int
say: f()";
    assert_eq!(run(forward).1, "42\n");
    let annotated = r"our f:()->int=\()->{my x:((int))=41;x+1}
say: f()";
    assert_eq!(run(annotated).1, "42\n");

    // These are computed or composite values, not the direct-lambda declaration form.
    for source in [
        r"our f=if true: \()->{my x:((int))=41;x+1} else: \()->3
say 3",
        r"our f=(\()->{my x:((int))=41;x+1},1)
say 3",
    ] {
        assert_eq!(run(source).1, "3\n", "{source}");
    }
}

#[test]
fn local_lambda_annotation_names_resolve_before_demand() {
    let prelude = Prelude::standard().unwrap();
    for ty in [
        "missing_type",
        "((missing_type))",
        "list ((missing_type))",
        "array missing_type",
    ] {
        for tail in ["say 3", "say: p()"] {
            let source = format!(
                r"our p()={{my f=\(x:{ty})->1;2}}
{tail}"
            );
            let issue = prelude
                .compile_script(source.clone().into())
                .err()
                .expect(&source);
            assert_eq!(
                issue.cause,
                Cause::Unknown("missing_type".into()),
                "{source}: {issue:?}"
            );
            assert_eq!(&source[issue.range], "missing_type");
        }
    }
    // Grouping a known name does not turn it into an opaque type.
    assert_eq!(
        run(r"our p()={my f=\(x:((int)))->x+1;f 41}
say: p()")
        .1,
        "42\n"
    );
    for (source, expected) in [
        (
            r"type scalar=int
mod m:
    type scalar=bool
    pub p()={my f=\(x:scalar)->x;f true}
say: m::p()",
            "true\n",
        ),
        (
            r"our p()={my f=\(x:later)->x+1;f 41}
type later=int
say: p()",
            "42\n",
        ),
        (
            r"our p()={my f=\(x:_)->x+1;f 41}
say: p()",
            "42\n",
        ),
        (
            r"our p()={my f=\(x:list int)->x;f [1,2]}
say: p()",
            "[1, 2]\n",
        ),
    ] {
        assert_eq!(run(source).1, expected, "{source}");
    }
    let nested = r"our p()={my f=\(x:int)->\(y:missing_type)->x;2}
say 3";
    let issue = prelude.compile_script(nested.into()).err().expect(nested);
    assert_eq!(issue.cause, Cause::Unknown("missing_type".into()));
    assert_eq!(&nested[issue.range], "missing_type");
}

#[test]
fn local_value_annotation_names_resolve_before_demand() {
    let prelude = Prelude::standard().unwrap();
    for ty in [
        "missing_type",
        "((missing_type))",
        "list ((missing_type))",
        "array missing_type",
    ] {
        for tail in ["say 3", "say: p()"] {
            let source = format!("our p()={{my x:{ty}=1;2}}\n{tail}");
            let issue = prelude
                .compile_script(source.clone().into())
                .err()
                .expect(&source);
            assert_eq!(
                issue.cause,
                Cause::Unknown("missing_type".into()),
                "{source}: {issue:?}"
            );
            assert_eq!(&source[issue.range], "missing_type");
        }
    }
    let source = include_str!("fixtures/local-value-type-names.yu");
    assert_eq!(run(source).1, "3\n2\n2\n2\n2\n2\n");
}

#[test]
fn directly_tagged_records_share_the_ordinary_case_matrix() {
    let source = include_str!("fixtures/tagged-record-case.yu");
    assert_eq!(run(source).1, "41.0\n41\n41.0\n41\n41\n42\n41\n43\n44\n");
    let (_, types) = Prelude::standard()
        .unwrap()
        .inspect_script(source.into())
        .unwrap();
    assert_eq!(
        types,
        [
            ("typed".into(), Some("int -> [out] float".into())),
            ("guarded".into(), Some("int -> bool -> [out] int".into())),
            ("subset".into(), Some("int -> bool -> int".into())),
            ("whole".into(), Some("int -> int".into())),
            ("short".into(), Some("int -> [out] int".into())),
        ]
    );
    // A direct closed record can also be bound as a whole in each arm.
    let src = "our p(n:int)=case (:pt {a:n,}): :pt r->r.a, :pt s->{say 99;s.a}\np 41";
    let (script, types) = Prelude::standard()
        .unwrap()
        .inspect_script(src.into())
        .unwrap();
    assert_eq!(types, [("p".into(), Some("int -> [out] int".into()))]);
    let mut out = Vec::new();
    assert_eq!(script.run(&mut out, 100).unwrap(), ["41"]);
    assert!(out.is_empty());
    for tail in ["say 3", "p 41"] {
        let source = format!(
            "our p(n:int)=case (:pt {{a:n,}}): :pt r->r.a, :pt s->{{my bad:int=true;s.a}}\n{tail}"
        );
        assert_eq!(
            compile(&source).err().expect(&source).cause,
            Cause::InconsistentTypes
        );
    }
}

#[test]
fn directly_tagged_records_check_dormant_arms() {
    let prelude = Prelude::standard().unwrap();
    let head = "our p(n:int)=case (:pt {a:n,b:true}): :pt {a:x,b:y}->x, ";
    for arm in [
        ":pt {a:x,b:y}->{my wrong:int=true;wrong}",
        ":pt {a:x,b:y} if 3->x",
        ":pt {a:x,b:(y:float)}->x",
        ":pt {a:x,b:y}->{my wrong:int=true;x}",
        ":pt {b}->{my wrong:int=true;wrong}",
        "_->{my wrong:int=true;wrong}",
        ":pt r->{my wrong:int=true;r.a}",
    ] {
        for tail in ["say 3", "say: p 41"] {
            let source = format!("{head}{arm}\n{tail}");
            let issue = prelude
                .compile_script(source.clone().into())
                .err()
                .expect(&source);
            assert_eq!(issue.cause, Cause::InconsistentTypes, "{source}: {issue:?}");
        }
    }
    for arm in [":pt {b:true}->1", ":pt {a:x,b:y} if true->x"] {
        let source = format!("our p(n:int,b:bool)=case (:pt {{a:n,b:b}}): {arm}\np(41,true)");
        let issue = prelude
            .compile_script(source.clone().into())
            .err()
            .expect(&source);
        assert_eq!(issue.cause, Cause::NonExhaustiveCase, "{source}: {issue:?}");
    }
    let duplicate = format!("{head}:pt {{a:z,b:z}}->z\nsay 3");
    assert_eq!(
        prelude
            .compile_script(duplicate.clone().into())
            .err()
            .expect(&duplicate)
            .cause,
        Cause::Duplicate("z".into())
    );
    use yu_syntax::SyntaxKind as K;
    for (arm, kind, site) in [
        (
            ":pt {a:(z:missing_type),b:w}->0",
            K::TypeExpression,
            "missing_type",
        ),
        (":pt {a:(true:int),b:w}->0", K::IdentifierPattern, "true"),
        (":pt {a:(_:int),b:w}->0", K::IdentifierPattern, "_"),
    ] {
        let source = format!("{head}{arm}\nsay: p 41");
        let issue = prelude
            .compile_script(source.clone().into())
            .err()
            .expect(&source);
        assert_eq!(issue.cause, Cause::Unsupported(kind), "{source}: {issue:?}");
        assert_eq!(source[issue.range].trim(), site, "{source}");
    }
    let bad = "our p(n:int)=case (:pt {a:n,b:true}): :pt {a:x,b:y}->x, :pt {a:x,b:y}->{my ignored=(case 'go 0: _->0);my wrong:int=true;wrong}\np 41";
    assert_eq!(
        compile(bad).err().expect(bad).cause,
        Cause::InconsistentTypes
    );
    let positive = bad.replace("my wrong:int=true;wrong", "say 99;x");
    assert_eq!(run(&positive), (vec!["41".into()], String::new()));
}

#[test]
fn directly_tagged_scalar_annotations_bind_only_the_typed_view() {
    let source = include_str!("fixtures/tagged-scalar-annotation.yu");
    assert_eq!(run(source).1, "41.0\n41\n41.0\n41\n41.0\n8\n42.0\n");
    let (_, types) = Prelude::standard()
        .unwrap()
        .inspect_script(source.into())
        .unwrap();
    assert_eq!(
        types,
        [
            ("typed".into(), Some("int -> float".into())),
            ("guarded".into(), Some("int -> [out] int".into())),
            ("dormant".into(), Some("int -> [out] float".into())),
            ("flag".into(), Some("bool -> int".into())),
            ("exact".into(), Some("int -> float".into())),
        ]
    );
}

#[test]
fn directly_tagged_scalar_annotations_check_dormant_arms() {
    for (source, cause) in [
        (
            "our p(n:int)=case (:pt n): :pt (x:float)->x, :pt y->{my wrong:int=true;y}\nsay: p 41",
            Cause::InconsistentTypes,
        ),
        (
            "our p(n:int)=case (:pt n): :pt (x:float)->x, :pt y if 3->y\nsay: p 41",
            Cause::InconsistentTypes,
        ),
        (
            "our p()=case (:pt true): :pt x->x, :pt (y:float)->y\nsay: p()",
            Cause::InconsistentTypes,
        ),
        (
            "our p(n:int)=case (:pt n): :pt (x:float) if true->x\nsay: p 41",
            Cause::NonExhaustiveCase,
        ),
    ] {
        let issue = compile(source).err().expect(source);
        assert_eq!(issue.cause, cause, "{source}: {issue:?}");
    }
    use yu_syntax::SyntaxKind as K;
    for (source, kind, site) in [
        (
            "our p(n:int)=case (:pt n): :pt x->x, :pt (y:missing_type)->y\nsay: p 41",
            K::TypeExpression,
            "missing_type",
        ),
        (
            "our p(n:int)=case (:pt n): :pt x->x, :pt (true:int)->1\nsay: p 41",
            K::IdentifierPattern,
            "true",
        ),
        (
            "our p(n:int)=case (:pt n): :pt x->x, :pt (_:int)->1\nsay: p 41",
            K::IdentifierPattern,
            "_",
        ),
        (
            "enum color=red|blue\nuse color::*\nour p(n:int)=case (:pt n): :pt x->x, :pt (red:int)->1\nsay: p 41",
            K::IdentifierPattern,
            "red",
        ),
    ] {
        let issue = compile(source).err().expect(source);
        assert_eq!(issue.cause, Cause::Unsupported(kind), "{source}: {issue:?}");
        assert_eq!(source[issue.range].trim(), site, "{source}");
    }
    let bad = "our p(n:int)=case (:pt n): :pt (x:float)->x, :pt y->{my wrong:int=true;y}";
    for tail in ["say 3", "say: p 41"] {
        let source = format!("{bad}\n{tail}");
        assert_eq!(
            compile(&source).err().expect(&source).cause,
            Cause::InconsistentTypes
        );
    }
    let deferred = "our p(n:int)=case (:pt n): :pt (x:float)->x, :pt y->{my ignored=(case 'go 0: _->0);my wrong:int=true;y}\nsay: p 41";
    assert!(compile(deferred).is_err());
}

#[test]
fn returned_arrows_check_each_input_and_widen_only_the_terminal_result() {
    for make in [
        r"my make (n:int): int -> int -> float = \x y -> n+x+y",
        r"my make (n:int): ((int) -> ((int) -> (float))) = \x -> \y -> n+x+y",
        r"my add n x y = n+x+y
my make (n:int): int -> int -> float = add n",
        r"my make: int -> int -> int -> float = \n x y -> n+x+y",
    ] {
        let src = format!("{make}\nmy h=make 2\nmy i=h 3\n(h 4 5,i 4,i 7)");
        assert_eq!(run(&src).0, ["(11.0, 9.0, 12.0)"]);
    }
    let src = r"pub split_reader levels (xs:list float): int -> float -> float =
    if levels == 0:
        \k t -> xs[k]+t
    else:
        my lower = split_reader (levels-1) xs
        \k t -> lower k t
my read = split_reader 2 [7.0]
read 0 2.0";
    assert_eq!(run(src).0, ["9.0"]);
    for gap in ["", " "] {
        let decl = format!("split_reader{gap}(levels:int,xs:list float)");
        let recursive = format!("split_reader{gap}(levels-1,xs)");
        let call = format!("split_reader{gap}(2,[7.0])");
        let adapted = src
            .replace("split_reader levels (xs:list float)", &decl)
            .replace("split_reader (levels-1) xs", &recursive)
            .replace("split_reader 2 [7.0]", &call);
        assert_eq!(run(&adapted).0, ["9.0"]);
    }
}

#[test]
fn returned_arrow_rows_are_latent_at_their_own_stage() {
    let src = r"pub make (n:int): [out] int -> [out] int -> [] float =
    say n
    \x -> {say x; \y -> x+y}
my h=make 2
say 11
my g=h 3
say 12
say: g 4";
    let (_, types) = Prelude::standard()
        .unwrap()
        .inspect_script(src.into())
        .unwrap();
    assert!(
        types.contains(&(
            "make".into(),
            Some("int -> [out] int -> [out] int -> float".into())
        )),
        "{types:?}"
    );
    assert_eq!(run(src).1, "2\n11\n3\n12\n7.0\n");
    for source in [
        r"my make (n:int): int -> int -> int = \x y -> n
make 2 3 false",
        r"my make (n:int): int -> int -> int = \x (y:str) -> n
1",
        r"my make (n:int): [] int -> [out] int -> int = {say n; \x y -> n}
1",
        r"my make (n:int): int -> [] int -> [out] int = \x -> {say n; \y -> n}
1",
        r"my make (n:int): int -> [out] int -> [] int = \x y -> {say n; n}
1",
        r"my make (n:int): int -> int -> float = \x y -> y
my g: int -> int = make 2 3
1",
    ] {
        let e = compile(source).err().expect(source);
        assert_eq!(e.cause, Cause::InconsistentTypes, "{source}: {e:?}");
    }
    let src = r"my make (n:int): int -> (int -> missing_type) = \x y -> n
1";
    let e = compile(src).err().expect(src);
    assert_eq!(e.cause, Cause::Unknown("missing_type".into()));
    assert_eq!(src[e.range].trim(), "missing_type");

    // A deferred component still owes the result annotation a decision.
    let src = r"my make (n:int): int -> int -> int = {my ignored=(case 'go 0: _ -> 0); \x y -> true}
1";
    assert!(compile(src).is_err());
}

#[test]
fn grouped_stored_arrows_preserve_the_declared_view_and_rows() {
    let source = include_str!("fixtures/grouped-stored-arrow.yu");
    let ordinary = include_str!("fixtures/stored-arrow.yu");
    let prelude = Prelude::standard().unwrap();
    let (script, types) = prelude.inspect_script(source.into()).unwrap();
    let (oracle, expected) = prelude.inspect_script(ordinary.into()).unwrap();
    assert_eq!(types, expected);
    let mut out = Vec::new();
    let mut reference = Vec::new();
    assert_eq!(
        script.run(&mut out, 100).unwrap(),
        oracle.run(&mut reference, 100).unwrap()
    );
    assert_eq!(out, reference);
    assert_eq!(out, b"6\n41.0\n3\n42\n7\n8\n18\n9\n19\n11\n42\n9\n");

    let shadow = "type scalar=int\nmod m:\n    type scalar=bool\n    pub p()={my f:((scalar)->(scalar))=\\x->x;f true}\nsay: m::p()";
    assert_eq!(run(shadow).1, "true\n");
    let stored = r"act ask:
    our get: () -> int
our run(n:int,f)=catch f():
    ask::get(),k -> n
our g()=ask::get()
my h:((())->(int))=g
say: catch run(7,h):
    ask::get(),k -> 9";
    assert_eq!(run(stored).1, "9\n");
}

#[test]
fn grouped_stored_arrows_check_unused_values_and_concrete_rows() {
    let p = Prelude::standard().unwrap();
    for ty in [
        "(int)->int",
        "int->(int)",
        "((int))->((int))",
        "((int)->(int))",
    ] {
        for tail in ["say 3", "p()"] {
            let source = format!("our p()={{my f:{ty}=\\x->true;1}}\n{tail}");
            let issue = p
                .compile_script(source.clone().into())
                .err()
                .expect(&source);
            assert_eq!(issue.cause, Cause::InconsistentTypes, "{source}: {issue:?}");
        }
    }
    for source in [
        r"our p()={my f:(float)->(int)=\(x:int)->x;1}
say 3",
        r"our p()={my f:((int)->[](int))=\x->{say x;x};1}
say 3",
    ] {
        let issue = p.compile_script(source.into()).err().expect(source);
        assert_eq!(issue.cause, Cause::InconsistentTypes, "{source}: {issue:?}");
    }
    for (ty, site) in [
        ("(missing_type)->int", "missing_type"),
        ("((int)->(missing_type))", "missing_type"),
    ] {
        let source = format!("our p()={{my f:{ty}=\\x->1;1}}\nsay 3");
        let issue = p
            .compile_script(source.clone().into())
            .err()
            .expect(&source);
        assert_eq!(
            issue.cause,
            Cause::Unknown(site.into()),
            "{source}: {issue:?}"
        );
        assert_eq!(source[issue.range].trim(), site);
    }
}

#[test]
fn grouped_signature_names_resolve_the_written_leaf() {
    let p = Prelude::standard().unwrap();
    for source in [
        "our p(n:(missing_type))=1\nsay 3",
        "our p():(missing_type)=1\nsay 3",
        "our p(n:((list (missing_type))))=1\nsay 3",
    ] {
        let issue = p.compile_script(source.into()).err().expect(source);
        assert_eq!(
            issue.cause,
            Cause::Unknown("missing_type".into()),
            "{source}: {issue:?}"
        );
        assert_eq!(source[issue.range].trim(), "missing_type");
    }
    assert_eq!(run("our f(n:((int))):((float))=n\nf 41").0, ["41.0"]);
    assert_eq!(run("our f(xs:(list (int)))=xs[0]\nf [41,42]").0, ["41"]);
}

#[test]
fn stored_arrows_publish_the_written_values_and_preserve_latent_effects() {
    let source = include_str!("fixtures/stored-arrow.yu");
    assert_eq!(
        run(source).1,
        "6\n41.0\n3\n42\n7\n8\n18\n9\n19\n11\n42\n9\n"
    );
    let (_, types) = Prelude::standard()
        .unwrap()
        .inspect_script(source.into())
        .unwrap();
    for (name, ty) in [
        ("widened", "int -> float"),
        ("increment", "int -> int"),
        ("capture", "int -> int"),
        ("unopened", "int -> int"),
        ("called", "int -> [out] int"),
        ("explicit", "int -> [out] int"),
        ("upper", "() -> int"),
        ("pure_unit", "() -> int"),
    ] {
        assert_eq!(
            types
                .iter()
                .find(|(key, _)| key == name)
                .and_then(|(_, t)| t.as_deref()),
            Some(ty),
            "{types:?}"
        );
    }
}

#[test]
fn stored_arrow_aliases_and_row_limits_are_value_ascriptions() {
    assert_eq!(
        run(r"my f:int->[_]int=\x->{say x;x}
say: f 3")
        .1,
        "3\n3\n"
    );
    assert_eq!(
        run(r"our double(n:int):int=n*2
my f:int->float=double
say: f 21
my g:int->[]int=\x->x+1
say: g 8")
        .1,
        "42.0\n9\n"
    );
    assert_eq!(
        run(r"our apply(f)={
    my g:int->[] int=\x -> f x
    g 7
}
say: apply (\x -> {say x;x+1})")
        .1,
        "7\n8\n"
    );
}

#[test]
fn stored_arrow_scope_and_weak_aliases_preserve_the_original_view() {
    let scoped = r"type scalar=int
mod m:
    type scalar=float
    pub p()={my f:scalar->scalar=\x->{say x;x}; f 41}
say: m::p()";
    assert_eq!(run(scoped).1, "41.0\n41.0\n");
    let computed = r"our make(n:int)={say n;\x->x+n}
my raw=make 6
our f:int->float=raw
my alias=f
say: raw 1
say: f 2
say: alias 3
say: raw 4";
    assert_eq!(run(computed).1, "6\n7\n8.0\n9.0\n10\n");
    let (_, types) = Prelude::standard()
        .unwrap()
        .inspect_script(computed.into())
        .unwrap();
    assert_eq!(
        types
            .iter()
            .find(|(key, _)| key == "f")
            .unwrap()
            .1
            .as_deref(),
        Some("int -> float"),
        "{types:?}"
    );
    let nominal = r"type scalar=int
mod m:
    struct scalar {n:bool}
    pub p()={my f:scalar->scalar=\x->x;f 1}
say: m::p()";
    assert!(compile(&nominal.replace(r"{my f:scalar->scalar=\x->x;f 1}", "1")).is_ok());
    assert!(compile(nominal).is_err());
}

#[test]
fn stored_arrow_annotations_reject_bad_unused_values_and_rows() {
    for source in [
        r"our p()={my f:int->int=\x->true;1}
say 3",
        r"our p()={my f:int->int=\x->true;f 1}
say: p()",
        r"my f:bool->int=\(x:int)->x
say 3",
        r"my f:int->[]int=\x->{say x;x}
say 7",
        r"our p()={my f:int->[]int=\x->{say x;x};1}
say 7",
        r"our p()={my f:int->int=1;1}
say 7",
    ] {
        let issue = compile(source).err().expect(source);
        assert_eq!(issue.cause, Cause::InconsistentTypes, "{source}: {issue:?}");
    }
    for source in [
        r"our p()={my f:missing_type->int=\x->1;1}
say 3",
        r"our p()={my f:int->missing_type=\x->1;1}
say 3",
    ] {
        let issue = compile(source).err().expect(source);
        assert_eq!(
            issue.cause,
            Cause::Unknown("missing_type".into()),
            "{source}: {issue:?}"
        );
        assert_eq!(&source[issue.range], "missing_type");
    }
    // No source decision was made for an unsupported enclosing graph.
    let failed_graph = r"our p()={my ignored=(case 'go 0: _ -> 0);my f:int->int=\x->true;1}
say 7";
    assert!(compile(failed_graph).is_err());
    // Bodyless operation signatures do not owe a value-ascription
    // decision. A real unused initializer next to one still does.
    let operation = "act ask:\n    our get: () -> int\n";
    let source = format!("{operation}{failed_graph}");
    let issue = compile(&source).err().expect(&source);
    assert_eq!(
        issue.cause,
        Cause::Unsupported(yu_syntax::SyntaxKind::TypeExpression)
    );
    assert_eq!(source[issue.range].trim(), "int->int");
    assert_eq!(
        run("role Status 'a:\n    our number: () -> 'a\nsay 3").1,
        "3\n"
    );
    let documented = r"our p()=
    my ignored=(case 'go 0: _ -> 0)
    my f:int->int = -- documented
        \x->true
    1
say 7";
    let issue = compile(documented).err().expect(documented);
    assert_eq!(
        issue.cause,
        Cause::Unsupported(yu_syntax::SyntaxKind::TypeExpression)
    );
    assert_eq!(&documented[issue.range], "int->int");
}

#[test]
fn positional_tuple_annotation_paths_preserve_the_original_input() {
    let source = include_str!("fixtures/annotated-tuple-paths.yu");
    assert_eq!(
        run(source).1,
        "(41.0, true, 2, ((41, true), 2))\n41\n41.0\n(41, true)\n41\n(41.0, true)\n"
    );
    let prelude = Prelude::standard().unwrap();
    let (_, types) = prelude.inspect_script(source.into()).unwrap();
    assert_eq!(
        types,
        [
            (
                "nested".into(),
                Some("int -> bool -> (float, bool, int, ((int, bool), int))".into())
            ),
            (
                "tagged".into(),
                Some("int -> bool -> [out] (int, bool)".into())
            ),
            ("dormant".into(), Some("int -> bool -> [out] int".into())),
        ]
    );
    assert_eq!(
        run("type scalar=float\ncase (:pt (41,true)): :pt ((n:scalar),b) -> (n,b)").0,
        ["(41.0, true)"]
    );
    let nested =
        "say: case (({say 9;41},true),2): ((n:float,b),x) if {say n;false}->0, ((raw,b),x)->raw+x";
    assert_eq!(run(nested).1, "9\n41.0\n43\n");
}

#[test]
fn annotated_positional_paths_do_not_skip_dormant_checks() {
    let invalid = [
        "case (:pt (1,true)): :pt ((n:float),b) -> n, :pt (a,b) -> {my wrong:int=true;wrong}",
        "case (:pt (true,41)): :pt (a,b) -> b, :pt ((n:int),x) -> n",
        "case ((true,41),2): _ -> 7, ((n:int,b),x) -> n",
        "case (:pt (1,true)): :pt ((n:float),b) -> n, :pt (a,b) if 3 -> a",
    ];
    for source in invalid {
        assert_eq!(
            compile(source).err().expect(source).cause,
            Cause::InconsistentTypes
        );
    }
    use yu_syntax::SyntaxKind as K;
    for (source, kind, site) in [
        (
            "case (:pt (41,true)): :pt (x,y) -> x, :pt (z:missing_type,w) -> 0",
            K::TypeExpression,
            "missing_type",
        ),
        (
            "case (:pt (41,true)): :pt (x,y) -> x, :pt (true:int,w) -> 0",
            K::IdentifierPattern,
            "true",
        ),
        (
            "case (:pt (41,true)): :pt (x,y) -> x, :pt (_:int,w) -> 0",
            K::IdentifierPattern,
            "_",
        ),
        (
            "enum color=red|blue\nuse color::*\ncase (:pt (41,true)): :pt (x,y) -> x, :pt (red:int,w) -> 0",
            K::IdentifierPattern,
            "red",
        ),
    ] {
        let issue = compile(source).err().expect(source);
        assert_eq!(issue.cause, Cause::Unsupported(kind), "{source}");
        assert_eq!(source[issue.range].trim(), site, "{source}");
    }
    let bad = "our p()=case (:pt (1,true)): :pt ((n:float),b) -> n, :pt (a,b) -> {my wrong:int=true;wrong}";
    for tail in ["p()", "3"] {
        let source = format!("{bad}\n{tail}");
        assert_eq!(
            compile(&source).err().expect(&source).cause,
            Cause::InconsistentTypes
        );
    }
}

#[test]
fn directly_tagged_payload_binders_check_every_arm() {
    let source =
        "our p(n:int)=case (:entry n): :entry value -> value, :entry other -> {say 99;other}\np 8";
    let prelude = Prelude::standard().unwrap();
    let (script, types) = prelude.inspect_script(source.into()).unwrap();
    assert_eq!(types, [("p".into(), Some("int -> [out] int".into()))]);
    let mut stdout = Vec::new();
    assert_eq!(script.run(&mut stdout, 100).unwrap(), ["8"]);
    assert!(stdout.is_empty());

    for (arm, cause) in [
        (
            ":entry b -> {my wrong:int=true; b}",
            Cause::InconsistentTypes,
        ),
        ("_ -> {my wrong:int=true;wrong}", Cause::InconsistentTypes),
        (":entry b if 3 -> b", Cause::InconsistentTypes),
        (
            ":entry b if absent_guard -> b",
            Cause::Unknown("absent_guard".into()),
        ),
        (
            ":entry b -> absent_body",
            Cause::Unknown("absent_body".into()),
        ),
    ] {
        let declaration = format!("our p() = case (:entry 1): :entry a -> a, {arm}");
        for tail in ["p()", "3"] {
            let source = format!("{declaration}\n{tail}");
            assert_eq!(
                compile(&source).err().expect(&source).cause,
                cause,
                "{source}"
            );
        }
    }
    // A nested labelled case can leave the ordinary row graph incomplete.
    // The caller matrix must still compile dormant scalar arms before
    // accepting the source, just as in the corresponding untagged case.
    let declined = "our p()=case (:entry 1):\n    :entry a -> a\n    :entry b ->\n        my ignored = (case 'go 0: _ -> 0)\n        my wrong:int=true\n        b\np()";
    for source in [
        declined.to_string(),
        declined.replace("(:entry 1)", "1").replace(":entry ", ""),
    ] {
        assert_eq!(
            compile(&source).err().expect(&source).cause,
            Cause::InconsistentTypes
        );
    }
    let valid_declined = declined.replace("my wrong:int=true", "say 99");
    let ordinary = valid_declined
        .replace("(:entry 1)", "1")
        .replace(":entry ", "");
    assert_eq!(run(&valid_declined), run(&ordinary));
    assert_eq!(run(&valid_declined), (vec!["1".into()], String::new()));
    let standalone = "case (:entry 1): :entry a -> a, _ -> {my wrong:int=true;wrong}";
    assert_eq!(
        compile(standalone).err().unwrap().cause,
        Cause::InconsistentTypes
    );
    // A whole-subject wildcard has no binding. When its guard fails,
    // the next arm sees the original payload, not a consumed test slot.
    assert_eq!(
        run("our p(n:int)=case (:entry {say n;n}): _ if {say 0; false} -> 0, :entry x -> x\np 8"),
        (vec!["8".into()], "8\n0\n".into()),
    );
    // Binders alone add no scalar constraint to the original payload.
    for (source, root) in [
        (
            "our p n = case (:entry (n,true)): :entry pair -> pair\np 9",
            "(9, true)",
        ),
        (
            r"our p n = case (:entry (\x -> x+n)): :entry add -> add 1
p 8",
            "9",
        ),
        (
            "our p(): int = {my $cell=9; case (:entry (&cell)): :entry r -> r.get()}\np()",
            "9",
        ),
    ] {
        assert_eq!(run(source), (vec![root.into()], String::new()), "{source}");
    }
}

#[test]
fn directly_nested_tags_preserve_leaf_values_and_ordered_coverage() {
    let fixture = include_str!("fixtures/nested-tag-case.yu");
    assert_eq!(
        run(fixture).1,
        "31\n11\n31\n(1, 2)\n7\n()\n8\n41\n42\n7\n7\n[3, 4]\n5\n()\n9\n"
    );
    let (_, types) = Prelude::standard()
        .unwrap()
        .inspect_script(fixture.into())
        .unwrap();
    assert_eq!(types, [("choose".into(), Some("bool -> [out] int".into()))]);
    for src in [
        "our f(b:bool)=case (:outer (:inner b)): :outer (:inner true) -> 1\nsay: f true",
        "say: case (:ok :ready):\n    :ok (:ready) if true -> 1",
    ] {
        assert_eq!(
            compile(src).err().unwrap().cause,
            Cause::NonExhaustiveCase,
            "{src}"
        );
    }
    for src in [
        "our f()=case (:outer (:inner 7)): :outer (:inner x) -> x, _ -> {my wrong:int=true;wrong}\nsay f()",
        "our f()=case (:ok :ready): :ok (:ready) -> 7, _ -> {my wrong:int=true;wrong}\nsay f()",
    ] {
        assert_eq!(
            compile(src).err().unwrap().cause,
            Cause::InconsistentTypes,
            "{src}"
        );
    }
    let duplicate = "case (:outer (:inner 7)): :outer ((:inner x) as x) -> x, _ -> 0";
    assert!(compile(duplicate).is_err());
}

#[test]
fn directly_nested_tag_binders_retain_opaque_values_without_scalar_demands() {
    let src = r#"our pass(x:any)=case (:outer (:inner x)): :outer (:inner v) -> v
pass [1,2]
pass ()
pass [(1,true)]"#;
    let (code, types) = Prelude::standard()
        .unwrap()
        .inspect_script(src.into())
        .unwrap();
    assert_eq!(types, [("pass".into(), Some("any -> any".into()))]);
    assert_eq!(
        code.run(&mut Vec::new(), 100).unwrap(),
        ["[1, 2]", "()", "[(1, true)]"]
    );
    let bad = "our f()=case (:outer (:inner (just 7))): :outer (:inner v) -> v, _ -> {my wrong:int=true;wrong}\nf()";
    assert_eq!(compile(bad).err().unwrap().cause, Cause::InconsistentTypes);
}

#[test]
fn directly_tagged_scalar_literals_use_the_ordinary_domain() {
    let fixture = include_str!("fixtures/tagged-scalar-case.yu");
    assert_eq!(
        run(fixture).1,
        "31\n11\n31\nfalse\n(1, 2)\n0\n8\n(42, 8)\n(7, 8)\n8\n"
    );
    let prelude = Prelude::standard().unwrap();
    let (_, types) = prelude.inspect_script(fixture.into()).unwrap();
    assert_eq!(
        types,
        [
            ("choose".into(), Some("bool -> [out] int".into())),
            ("pick".into(), Some("int -> [out] int".into())),
            ("sign".into(), Some("int -> int".into())),
            ("keep".into(), Some("int -> [out] int".into())),
        ]
    );
    let boolean =
        "our p(b:bool)=case (:flag b): :flag true -> 1, :flag false -> 2\n(p true,p false)";
    assert_eq!(run(boolean).0, ["(1, 2)"]);
    assert_eq!(
        run(&boolean.replace(":flag false -> 2", ":flag x -> 2")).0,
        ["(1, 2)"]
    );
    assert_eq!(
        run(&boolean.replace(":flag false -> 2", "_ -> 2")).0,
        ["(1, 2)"]
    );
    for invalid in [
        boolean.replace(":flag false -> 2", ":flag true -> 2"),
        boolean.replace(":flag false -> 2", ":flag false if true -> 2"),
        boolean.replace(":flag true -> 1", ":flag true if true -> 1"),
        "our p(n:int)=case (:amount n): :amount (..-1) -> 1, :amount (1..) -> 2\np 0".into(),
    ] {
        assert_eq!(
            compile(&invalid).err().expect(&invalid).cause,
            Cause::NonExhaustiveCase,
            "{invalid}"
        );
    }
    let dormant = boolean.replace(
        ":flag false -> 2",
        ":flag false -> 2, :flag other -> {my wrong:int=true;wrong}",
    );
    assert_eq!(
        compile(&dormant).err().unwrap().cause,
        Cause::InconsistentTypes
    );
    let declined = "our p(b:bool)=case (:flag b):\n    :flag true -> 1\n    :flag false -> 2\n    :flag x ->\n        my ignored = (case 'go 0: _ -> 0)\n        my wrong:int=true\n        3\np true";
    assert_eq!(
        compile(declined).err().unwrap().cause,
        Cause::InconsistentTypes
    );
    let mixed = boolean.replace(":flag false -> 2", ":flag 0 -> 2, _ -> 3");
    assert_eq!(
        compile(&mixed).err().unwrap().cause,
        Cause::InconsistentTypes
    );
}

#[test]
fn directly_tagged_tuple_binders_check_dormant_rows_without_narrowing_fields() {
    let source = "our p(n:int,b:bool) = case (:pt (n,b)): :pt (a,c) -> c, :pt (x,y) -> {say 90;y}\np(1,true)";
    let (script, types) = Prelude::standard()
        .unwrap()
        .inspect_script(source.into())
        .unwrap();
    assert_eq!(
        types,
        [("p".into(), Some("int -> bool -> [out] bool".into()))]
    );
    let mut stdout = Vec::new();
    assert_eq!(script.run(&mut stdout, 100).unwrap(), ["true"]);
    assert!(stdout.is_empty());

    for (arm, cause) in [
        (
            ":pt (x,y) if absent_guard -> y",
            Cause::Unknown("absent_guard".into()),
        ),
        (
            ":pt (x,y) -> absent_body",
            Cause::Unknown("absent_body".into()),
        ),
        (
            ":pt (x,y) -> {my wrong:int=true; y}",
            Cause::InconsistentTypes,
        ),
        ("_ -> {my wrong:int=true; wrong}", Cause::InconsistentTypes),
    ] {
        let declaration = format!("our p() = case (:pt (1,true)): :pt (a,b) -> b, {arm}");
        for tail in ["p()", "3"] {
            assert_eq!(
                compile(&format!("{declaration}\n{tail}"))
                    .err()
                    .unwrap()
                    .cause,
                cause,
                "{arm}: {tail}"
            );
        }
    }

    assert_eq!(
        run("my f n=n+1\ncase (:pt (f,9)): :pt (g,x) -> g x").0,
        ["10"]
    );
    assert_eq!(
        run("{my $cell=9; case (:pt (&cell,4)): :pt (r,x) if false -> 1, :pt (r,x) -> r.get()+x}")
            .0,
        ["13"]
    );
}

#[test]
fn directly_tagged_tuple_uses_the_ordinary_pattern_matrix() {
    let source = include_str!("fixtures/tagged-tuple-case.yu");
    let ordinary = source
        .replace("(:pt (n,b))", "(n,b)")
        .replace("(:pt ({say n; n},b))", "({say n; n},b)")
        .replace(":pt ", "");
    let p = Prelude::standard().unwrap();
    assert_eq!(
        p.inspect_script(source.into()).unwrap().1,
        p.inspect_script(ordinary.clone().into()).unwrap().1
    );
    assert_eq!(run(source), run(&ordinary));
    assert_eq!(
        run(source).1,
        "true\n0\ntrue\n0\nfalse\n1\n((42, true), (0, false), (1, true))\n"
    );
    assert_eq!(run("case (:pt (1,2)): ((:pt (a,b))) -> a+b").0, ["3"]);
    assert_eq!(
        run("case (:pt (1,true)): :pt (0,b) if {say 90; b} -> 7, _ -> 3"),
        (vec!["3".into()], String::new())
    );

    let cover = "our bit(a:bool,b:bool) = case (:pt (a,b)): :pt (false,x) -> x, :pt (true,x) -> x\n(bit(false,true),bit(true,false))";
    assert_eq!(run(cover).0, ["(true, false)"]);
    let gap = cover.replace("(true,x) ->", "(true,x) if true ->");
    assert_eq!(compile(&gap).err().unwrap().cause, Cause::NonExhaustiveCase);
}

#[test]
fn literal_symbol_case_checks_dead_arms_without_running_them() {
    let src = r#"our result() = case (:ready):
    :waiting -> {say 99; 2}
    :ready -> 7
    _ -> {say 98; 5}
result()"#;
    let (code, types) = Prelude::standard()
        .unwrap()
        .inspect_script(src.into())
        .unwrap();
    assert_eq!(types, [("result".into(), Some("() -> [out] int".into()))]);
    let mut out = Vec::new();
    assert_eq!(code.run(&mut out, 100).unwrap(), ["7"]);
    assert!(out.is_empty());

    let invalid = src.replace("{say 98; 5}", "{my v: int = true; v}");
    assert_eq!(
        compile(&invalid).err().unwrap().cause,
        Cause::InconsistentTypes
    );

    let guard_only = src
        .replace(":waiting -> {say 99; 2}", ":waiting if {say 99; true} -> 2")
        .replace("{say 98; 5}", "5");
    let (code, types) = Prelude::standard()
        .unwrap()
        .inspect_script(guard_only.into())
        .unwrap();
    assert_eq!(types, [("result".into(), Some("() -> [out] int".into()))]);
    let mut out = Vec::new();
    assert_eq!(code.run(&mut out, 100).unwrap(), ["7"]);
    assert!(out.is_empty());
    assert_eq!(
        run(&src.replace(":ready -> 7", ":ready -> {say 7; 7}")),
        (vec!["7".into()], "7\n".into())
    );
}

#[test]
fn structural_symbol_cases_share_the_implicit_unit_payload() {
    let prelude = Prelude::standard().unwrap();
    for tag in [":ready", ":ready ()"] {
        for pattern in [":ready", ":ready ()", ":ready item"] {
            let src = format!(
                "our result() = case ({tag}):\n    :ready item if {{say item; false}} -> 9\n    {pattern} -> 7\n    _ -> 2\nresult()"
            );
            let (code, types) = prelude.inspect_script(src.clone().into()).unwrap();
            assert_eq!(types, [("result".into(), Some("() -> [out] int".into()))]);
            let mut out = Vec::new();
            assert_eq!(code.run(&mut out, 100).unwrap(), ["7"]);
            assert_eq!(out, b"()\n");
            let invalid = src.replace("_ -> 2", "_ -> {my bad: int = true; bad}");
            assert_eq!(
                compile(&invalid).err().unwrap().cause,
                Cause::InconsistentTypes
            );
        }
    }
    assert_eq!(
        run("my f x = case x:\n    :ready item -> item\n(f (:ready), f (:ready ()))").0,
        ["((), ())"]
    );
    assert_eq!(
        run("my f() = case (:ready {say 31; ()}):\n    :ready -> 7\nf()"),
        (vec!["7".into()], "31\n".into())
    );
    let dormant =
        "our f() = case (:ready):\n    :foreign item -> {say 99; 2}\n    :ready () -> 7\nf()";
    let (code, types) = prelude.inspect_script(dormant.into()).unwrap();
    assert_eq!(types, [("f".into(), Some("() -> [out] int".into()))]);
    let mut out = Vec::new();
    assert_eq!(code.run(&mut out, 100).unwrap(), ["7"]);
    assert!(out.is_empty());
    assert_eq!(
        compile(&dormant.replace("say 99; 2", "my bad: int = true; bad"))
            .err()
            .unwrap()
            .cause,
        Cause::InconsistentTypes
    );
    assert_eq!(
        run("my f()=case (:ready 3):\n    :ready x -> x\n    :ready () -> 7\nf()").0,
        ["3"]
    );
    for src in [
        "say: case (:ready 3):\n    :ready -> 7",
        "say: case (:ready 3):\n    :ready () -> 7",
        "say: case nil:\n    nil x -> 7",
        "say: case (:ready):\n    :ready () if true -> 7",
    ] {
        assert!(compile(src).is_err(), "{src}");
    }
}

#[test]
fn grouped_tag_patterns_keep_their_payload_and_arm_order() {
    let src = "our f() = case (:ready):\n    (:other) if {say 99; true} -> 0\n    ((:ready x)) if {say x; false} -> 1\n    (:ready ()) -> 42\nf()";
    let (code, types) = Prelude::standard()
        .unwrap()
        .inspect_script(src.into())
        .unwrap();
    assert_eq!(types, [("f".into(), Some("() -> [out] int".into()))]);
    let mut out = Vec::new();
    assert_eq!(code.run(&mut out, 100).unwrap(), ["42"]);
    assert_eq!(out, b"()\n");
    assert_eq!(run("case (:some 7): ((:some x)) -> x, _ -> 0").0, ["7"]);
    assert!(compile("case (:ready): (:ready,) -> 42, _ -> 0").is_err());
    assert_eq!(
        compile(&src.replace("say 99; true", "my bad: int = true; true"))
            .err()
            .unwrap()
            .cause,
        Cause::InconsistentTypes
    );
}

#[test]
fn a_dormant_tag_keeps_its_unit_payload_across_arms() {
    let prelude = Prelude::standard().unwrap();
    for tag in [":other", ":other ()"] {
        let observe = format!("{tag} if false -> 0");
        let use_payload = ":other x -> x+1";
        for arms in [
            format!("{observe}\n    {use_payload}"),
            format!("{use_payload}\n    {observe}"),
        ] {
            let src = format!("our f() = case (:ready):\n    {arms}\n    :ready -> 7\nf()");
            // §6.3 keeps even a literal-only Add obligation until a concrete
            // use. Its lower bound must include the other tag's Unit payload.
            let unused = src.replace("\nf()", "\nsay 7");
            let (_, types) = prelude.inspect_script(unused.clone().into()).unwrap();
            assert_eq!(
                types,
                [(
                    "f".into(),
                    Some("() -> ('a | (int | ())) where ('a | (int | ())): Add".into())
                )],
                "{unused}"
            );
            // Calling the function needs that missing dictionary. A direct
            // type annotation is incompatible even in an uncalled declaration.
            for program in [
                src.clone(),
                src.replace("x+1", "{my y: int = x; y}"),
                unused.replace("x+1", "{my y: int = x; y}"),
            ] {
                assert_eq!(
                    compile(&program).err().expect(&program).cause,
                    Cause::InconsistentTypes,
                    "{program}"
                );
            }
            for valid in [
                src.replace("x+1", "{say x; 2}"),
                src.replace(":other x ->", ":unrelated x ->"),
            ] {
                let (code, types) = prelude.inspect_script(valid.clone().into()).unwrap();
                let expected = if valid.contains("say x") {
                    "() -> [out] int"
                } else {
                    "() -> int"
                };
                assert_eq!(types, [("f".into(), Some(expected.into()))], "{valid}");
                let mut out = Vec::new();
                assert_eq!(code.run(&mut out, 100).unwrap(), ["7"]);
                assert!(out.is_empty());
            }
        }
    }
}

#[test]
fn pipe_passes_the_left_computation_to_the_last_argument() {
    assert_eq!(run("my inc x = x+1\n41 | inc").0, ["42"]);
    assert_eq!(run("my add x y = x+y\n1+1 | add 20 | add 20").0, ["42"]);
    assert_eq!(run("my f {a=0} x = a+x\n2 | f(a=40)").0, ["42"]);
    assert_eq!(run("my f x = if x: 1 else: 0\ntrue and false | f").0, ["0"]);
    assert_eq!(run("(return 42) | sub").0, ["42"]);
    assert_eq!(
        run("my f x y = x+y\n({say 2; 2}) | f ({say 1; 40})").1,
        "1\n2\n"
    );
}

#[test]
fn a_do_callback_owns_the_remaining_statements() {
    assert_eq!(run("my give k = k 41\n{my x = give do; x+1}").0, ["42"]);
    assert_eq!(
        run("my give k = k 20\nmy double x = x+x\n{my x = double(give do); x+1}").0,
        ["42"]
    );
    assert_eq!(
        run("my give k = k 3\n{my x = give do; my y = give(do); x+y}").0,
        ["6"]
    );
    assert_eq!(
        run("my give k = k (1,2)\n{my (x,y) = give do; x+y}").0,
        ["3"]
    );
    let (roots, out) = run("my twice k = (k 1)+(k 2)\n{my x = twice do; say x; x+10}");
    assert_eq!(roots, ["23"]);
    assert_eq!(out, "1\n2\n");
    let (roots, out) = run("my skip k = 42\n{my x = skip do; say 2; x}");
    assert_eq!(roots, ["42"]);
    assert_eq!(out, "");
}

#[test]
fn a_do_callback_inside_a_list_is_an_argument_of_the_inner_call() {
    let src = r#"my do n = 30
my skip k = 11
my give k = k 7
our ignored() = {my x = [skip do]; say 99; 25}
our forced() = {my x = [give(do)]; say x; x*2}
(ignored(), forced())"#;
    let (code, types) = Prelude::standard()
        .unwrap()
        .inspect_script(src.into())
        .unwrap();
    assert_eq!(
        types,
        [
            ("ignored".into(), Some("() -> array int".into())),
            ("forced".into(), Some("() -> [out] array int".into())),
        ]
    );
    let mut out = Vec::new();
    assert_eq!(code.run(&mut out, 100).unwrap(), ["([11], [14])"]);
    assert_eq!(out.as_slice(), b"7\n");
}

#[test]
fn list_continuation_lookup_respects_argument_positions_and_scopes() {
    let src = r#"my do n = n+20
my skip k = 11
my list k = [11]
{my x = [do]; say 99; 25}
{my x = [do 5]; say x[0]; 25}
{my x = [\u -> skip do]; say 98; 25}
{my x = [{my y = skip do; say y; y}]; say x[0]; 25}
{my x = [..list do]; say x[0]; 25}"#;
    let (roots, out) = run(src);
    assert_eq!(roots, ["25", "25", "25", "25", "25"]);
    assert_eq!(out, "99\n25\n98\n11\n11\n");
}

#[test]
fn range_endpoints_can_be_negative_empty_or_computed_once() {
    for (range, count) in [
        ("0..10", "11"),
        ("0..<10", "10"),
        ("-3..<0", "3"),
        ("0..<0", "0"),
        ("1..<0", "0"),
    ] {
        let src = format!("my $n=0\nfor i in {range}: &n = $n+1\n$n");
        assert_eq!(run(&src).0, ["()", count]);
    }
    let src = "my $limit = 3\nmy $n = 0\nfor i in 0..<$limit: {&n = $n+1; &limit=0}\n$n";
    assert_eq!(run(src).0, ["()", "3"]);
    let image = |n| {
        compile(&format!("for i in 0..<{n}: say i"))
            .unwrap()
            .control_words()
    };
    assert_eq!(image(1), image(1_000_000_000));
}

const PICK: &str = "my pick c &a &b = if c: &a else: &b\nmy $x = 1\nmy $y = 2\n";

#[test]
fn aliases_pass_through_functions_and_keep_the_selected_location() {
    assert_eq!(run("my $a = 1\nmy &b = &a\n&b=42\n$a").0, ["()", "42"]);
    assert_eq!(run("{my $a=1; my &b = &a; &b=42; $a}").0, ["42"]);
    assert_eq!(
        run("my $a=[1,2]\nmy &b = &a\n&b[0]=42\n$a").0,
        ["()", "[42, 2]"]
    );
    assert_eq!(
        run("my incr &r = &r = $r+1\nmy read = \\&r -> $r\nmy $a=41\nincr &a\nread &a").0,
        ["()", "42"]
    );
    let src = format!("{PICK}my $c=true\nmy &r = pick $c &x &y\n&c=false\n&r=42\n($x,$y,$r)");
    assert_eq!(run(&src).0, ["()", "()", "(42, 2, 42)"]);
    let src = format!("{PICK}my &r = pick false &x &y\n&r=42\n($x,$y,$r)");
    assert_eq!(run(&src).0, ["()", "(1, 42, 42)"]);
    let src =
        format!("{PICK}for i in 1..3:\n    my &r = pick (i < 3) &x &y\n    &r = $r+1\n($x,$y)");
    assert_eq!(run(&src).0, ["()", "(3, 3)"]);
}

#[test]
fn dormant_functions_check_reference_names_without_specializing() {
    for (source, spelling, key) in [
        ("my x = 1\nour f() = &x\n7", "&x", "$x"),
        ("my x = 1\nour f(): int = $x\n7", "$x", "$x"),
        (
            "my f() = &never_declared\n7",
            "&never_declared",
            "$never_declared",
        ),
        ("our f() = {my g() = $x; 7}\n7", "$x", "$x"),
        (
            "our f(n: int): int = if n == 0: $x else: f(n - 1)\n7",
            "$x",
            "$x",
        ),
    ] {
        let error = compile(source).err().unwrap_or_else(|| panic!("{source}"));
        assert_eq!(error.cause, Cause::Unknown(key.into()), "{source}");
        assert_eq!(&source[error.range], spelling, "{source}");
    }
}

#[test]
fn dormant_assignments_check_the_reference_before_the_rhs_or_index() {
    for source in [
        "our dormant() = &missing = {say 55; 1}\n7",
        "our dormant(): () = &missing = 1\n7",
        "our outer() = {my dormant() = &missing = 1; 7}\n7",
        "our dormant() = &missing[unknown_index] = 1\n7",
        "our dormant() = &missing.x = unknown_value\n7",
        "my missing = 1\nour dormant() = &missing = 2\n7",
    ] {
        let error = compile(source).err().unwrap_or_else(|| panic!("{source}"));
        assert_eq!(error.cause, Cause::Unknown("$missing".into()), "{source}");
        assert_eq!(&source[error.range], "&missing", "{source}");
    }
}

#[test]
fn reference_assignments_preserve_initialization_and_run_the_rhs_once() {
    let source = "our put() = &x = {say 8; 9}\nmy $x = 1\nput()\n$x";
    assert_eq!(run(source), (vec!["()".into(), "9".into()], "8\n".into()));

    let early = "our put() = &x = {say 8; 9}\nput()\nmy $x = 1";
    let error = compile(early).err().unwrap();
    assert_eq!(error.cause, Cause::BeforeInitialization("$x".into()));
    assert_eq!(&early[error.range], "&x");

    let parameter = "our put(&r) = &r = {$r.say; $r + 1}\nmy $x = 1\nput &x\n$x";
    assert_eq!(
        run(parameter),
        (vec!["()".into(), "2".into()], "1\n".into())
    );
}

#[test]
fn dormant_reference_reads_keep_capture_and_shadowing_rules() {
    for (source, expected) in [
        ("my $x = 1\nmy x = 20\nour f() = $x\nf()", "1"),
        ("our f() = $x\nmy $x = 7\nf()", "7"),
        ("my $x = 7\nour f() = $x\nmy $x = 8\nf()", "7"),
        ("my $x = 1\nour f() = &x\nmy &r = f()\n$r", "1"),
        ("our f(&r) = $r\nmy $x = 4\nf &x", "4"),
        ("our f() = {my $x = 1; my g() = $x; g()}\nf()", "1"),
        ("our f() = {my $x = 1; {my $x = 2; $x}}\nf()", "2"),
    ] {
        assert_eq!(run(source).0, [expected], "{source}");
    }
}

#[test]
fn using_an_alias_requires_a_live_owner_and_compatible_slots() {
    for source in [
        "our f() = $x\nf()\nmy $x = 7",
        "our f() = &x\nmy &r = f()\nmy $x = 7\n$r",
    ] {
        let error = compile(source).err().unwrap();
        assert_eq!(error.cause, Cause::BeforeInitialization("$x".into()));
        assert!(matches!(&source[error.range], "$x" | "&x"));
    }

    for src in [
        "my &b = {my $a=1; &a}\n$b",
        "my &b = {my $a=1; &a}\n&b=2",
        "my $a=1\nmy f = {my $a=2; \\x -> $a+x}\nf 40",
    ] {
        assert_eq!(compile(src).err().unwrap().cause, Cause::UnhandledReference);
    }
    assert!(compile("my &r = 42\n$r").is_err());
    assert!(compile("my a = 1\nmy &r = &a\n$r").is_err());
    assert!(compile(&format!("{PICK}my &r = pick true &x &y\n&r = false")).is_err());
}

#[test]
fn interpolation_uses_character_positions_and_preserves_the_prefix() {
    let src = r#"my text = "abcdef"
my side = "right"
my quoted = "text"
say "%8.3{text}"
say "%*>8{side}"
say "%#x{255}"
say "%+#08x{255}"
say "%?{quoted}"
my text = "🍓あbc"
say "%🍎^7.2{text}"
say "%-06{42}"
say "%_<5.2{text}"
say "%#X{255}"
say "%x{123456789012345678901234567890}"
say "%0>6x{255}""#;
    assert_eq!(
        run(src).1,
        concat!(
            "     abc\n***right\n0xff\n+0x000ff\n\"text\"\n",
            "🍎🍎🍓あ🍎🍎🍎\n000042\n🍓あ___\n0XFF\n18ee90ff6c373e0ee4e3f0ad2\n0000ff\n"
        )
    );
}

#[test]
fn a_suspended_field_replays_only_its_suffix() {
    let src = r#"act ask:
    our get: () -> int
my both(a:[ask] _) = catch a:
    ask::get(), k -> k 11 + k 12
my word n = {say n; n}
my work() = "%x{word 10}=%#04x{ask::get()}%X{word 13}"
both (work())"#;
    let (results, out) = run(src);
    assert_eq!(results, ["\"a=0x0bDa=0x0cD\""]);
    assert_eq!(out, "10\n13\n13\n");
}

#[test]
fn hex_requires_an_integer_and_valid_markers() {
    for bad in ["false", "1.0", "1/2", "[1]", "if true: 1 else: false"] {
        let src = format!(r#""%x{{{bad}}}""#);
        assert_eq!(
            compile(&src).err().unwrap().cause,
            Cause::InconsistentTypes,
            "{src}"
        );
    }
    for bad in ["q", "8x#", ".", "Xx", "##x", "184467440737095516160x"] {
        let src = format!(r#""%{bad}{{2}}""#);
        assert!(compile(&src).is_err(), "{src}");
    }
}

#[test]
fn reference_callbacks_leave_the_return_shape_to_the_caller() {
    let do_case =
        include_str!("../../../tests/yulang/regressions/runtime/do_binding_state_protocol.yu");
    let lambda_case = include_str!(
        "../../../tests/yulang/regressions/runtime/lambda_my_binder_state_protocol.yu"
    );
    assert_eq!(
        run(do_case).0,
        [r#"((20, 2), ((("A!", "BA"), "BA"), "A!"))"#]
    );
    assert_eq!(
        run(lambda_case).0,
        [r#"((20, 2), (("A!", "BA"), "A!", "BA"))"#]
    );
    assert_eq!(
        run("my apply f={my $x=1; f &x}\n{my &x=apply do; &x=42; $x}").0,
        ["42"]
    );
    assert!(compile("my apply f=f 1\n{my &x=apply do; $x}").is_err());
}

#[test]
fn do_in_an_open_function_infers_the_suffix_as_a_callback() {
    let src = r#"act ask:
    our get: () -> int
my apply x k = k x
my ignore x k = x
our nested x =
    my n = apply(x, do)
    my m = apply(n, do)
    m
our drop() =
    my n = ignore(4, do)
    ask::get()
our force() =
    my n = apply(4, do)
    ask::get()
(nested 8, drop())"#;
    let (code, types) = Prelude::standard()
        .unwrap()
        .inspect_script(src.into())
        .unwrap();
    assert_eq!(
        types,
        [
            ("nested".into(), Some("'a -> 'a".into())),
            ("drop".into(), Some("() -> int".into())),
            ("force".into(), Some("() -> [ask] int".into())),
        ]
    );
    assert_eq!(code.run(&mut Vec::new(), 100).unwrap(), ["(8, 4)"]);
    let demand = "my apply x k = k x\nour bad() = {my n = apply(false,do); n+1}";
    assert!(compile(demand).is_ok());
    assert!(compile(&format!("{demand}\nbad()")).is_err());
}

#[test]
fn explicit_buffer_references_commit_only_after_the_callback_returns() {
    let direct = include_str!(
        "../../../tests/yulang/regressions/runtime/file_mock_public_ref_view_commit.yu"
    );
    let wrapped = include_str!(
        "../../../tests/yulang/regressions/runtime/file_mock_text_with_function_commit.yu"
    );
    for src in [direct, wrapped] {
        assert_eq!(run(src).0, [r#"(("start", "start!"), "start!")"#]);
    }
    let branches = include_str!(
        "../../../tests/yulang/regressions/runtime/file_mock_text_with_nondet_branch_buffers.yu"
    );
    assert_eq!(
        run(branches).0,
        [r#"[((" A", "start A"), "start A"), ((" B", "start B"), "start B")]"#]
    );
    let rollback = include_str!(
        "../../../tests/yulang/regressions/runtime/file_mock_text_with_rollback_on_error.yu"
    );
    assert_eq!(
        run(rollback).0,
        [r#"(result::err edit_err::abort, "start")"#]
    );
    let update =
        include_str!("../../../tests/yulang/regressions/runtime/ref_update_local_buffer_public.yu");
    assert_eq!(run(update).0, [r#""start!""#]);
    let edits =
        include_str!("../../../tests/yulang/regressions/runtime/ref_str_mutating_methods_local.yu");
    assert_eq!(run(edits).0, [r#"("done: one", "keep done tail")"#]);
}

#[test]
fn repeated_syntax_rebinds_do_operands_and_interpolation() {
    let (_, output) = run(r#"my give n k = k n
my report n = {
    my x = give n do
    my y = x + 2 * 3
    say "input %{x} gives %{y}"
}
report 5
report 8"#);
    assert_eq!(output, "input 5 gives 11\ninput 8 gives 14\n");
}

#[test]
fn reference_annotation_holes_preserve_the_reference_contents() {
    for ty in ["ref _ _", "std::prelude::ref _ _"] {
        let src = format!(r#"{{my $buffer = ("start",); my r: {ty} = &buffer; r.get()}}"#);
        assert_eq!(run(&src).0, ["(\"start\",)"]);
        let update = |value| {
            format!(r#"{{my $cell = 7; my r: {ty} = &cell; r.update(\v -> {value}); $cell}}"#)
        };
        assert_eq!(run(&update("8")).0, ["8"]);
        assert_eq!(
            compile(&update("true")).err().unwrap().cause,
            Cause::InconsistentTypes
        );
        let src = format!("{{my r: {ty} = 7; r}}");
        assert_eq!(compile(&src).err().unwrap().cause, Cause::InconsistentTypes);
    }

    let src = r#"{my $cell = 7; my r: absent::ref _ _ = &cell; r.get()}"#;
    assert_eq!(
        compile(src).err().unwrap().cause,
        Cause::Unknown("absent".into())
    );
}

#[test]
fn local_tuple_reference_annotations_keep_the_exact_contents() {
    let pair = r#"{my $cell=(7,"s"); my r: ref _ (int,str) = &cell; my alias = r; alias.update(\v -> (v.0+1,"t")); (r.get(),$cell)}"#;
    assert_eq!(run(pair).0, [r#"((8, "t"), (8, "t"))"#]);
    let singleton = r#"{my $cell = ("s",); my r: std::prelude::ref _ (str,) = &cell; r.update(\_ -> ("t",)); r.get()}"#;
    assert_eq!(run(singleton).0, [r#"("t",)"#]);

    for bad in [
        pair.replace(r#"(7,"s")"#, r#"(7,"s",true)"#),
        pair.replace("(int,str)", "(str,int)"),
        pair.replace("v.0+1", "false"),
        pair.replace(r#"(v.0+1,"t")"#, r#"(v.0+1,"t",true)"#),
        singleton.replace(r#"= ("s",)"#, r#"= "s""#),
        r#"{my $c=(7,"s"); my r: ref _ (str,int) = &c; 0}"#.to_owned(),
        r#"{my r: ref _ (int,str)=ref {run: \f -> {my next = f (7,"s"); my name: int = next.1; ()}}; 0}"#.to_owned(),
    ] {
        assert!(
            matches!(
                compile(&bad).err().unwrap().cause,
                Cause::Arity | Cause::InconsistentTypes
            ),
            "{bad}"
        );
    }
}

#[test]
fn local_tuple_reference_representation_matches_its_center() {
    let direct = r#"pub observed() = {my $c=(7.0,"s"); my r: ref _ (float,str) = &c; r.get()}
observed()"#;
    let custom = r#"pub observed() = {my r: ref _ (float,str) = ref {run: \f -> {f (7,"s"); ()}}; r.get()}
observed()"#;
    for source in [direct, custom] {
        assert_eq!(run(source).0, [r#"(7.0, "s")"#]);
    }
    for bad in [
        direct.replace("7.0", "7"),
        custom.replace("r.get()", r#"r.update(\_ -> ("bad","s"))"#),
    ] {
        assert_eq!(
            compile(&bad).err().unwrap().cause,
            Cause::InconsistentTypes,
            "{bad}"
        );
    }
}

#[test]
fn tuple_reference_error_names_the_annotation_and_the_stored_initializer() {
    use yu_core::effect::nominal::syntax::OriginKind;

    for (source, stored) in [
        (
            r#"pub observed() = {my $c=(7,"s"); my r: ref _ (float,str) = &c; r.get()}
observed()"#,
            r#"(7,"s")"#,
        ),
        (
            r#"my pair()=(7,"s")
pub observed() = {my $c=pair(); my r: ref _ (float,str) = &c; r.get()}
observed()"#,
            "pair()",
        ),
        (
            r#"pub observed(flag: bool) = {my $a=(1.0,"a"); my $b=(2,"b"); my r: ref _ (float,str) = if flag: &b else: &a; r.get()}
observed true"#,
            r#"(2,"b")"#,
        ),
    ] {
        let err = compile(source).err().unwrap();
        assert_eq!(err.cause, Cause::InconsistentTypes, "{source}");
        let origins = err
            .origins
            .unwrap_or_else(|| panic!("no witnesses: {source}"));
        let expected = &origins.expected;
        let actual = &origins.actual;
        assert_eq!(expected.kind, OriginKind::TypeAnnotation);
        assert_eq!(actual.kind, OriginKind::Expression);
        assert_eq!(&source[expected.range.clone()], "(float,str)");
        assert_eq!(&source[actual.range.clone()], stored);
        assert_eq!(expected.ty, "(float, str)");
        assert_eq!(actual.ty, "(int, str)");
        // The computed initializer is the call, not the function declaration.
        assert_eq!(actual.range.start, source.rfind(stored).unwrap());
    }
}

#[test]
fn returned_annotated_tuple_reference_has_closed_contents() {
    let src = r#"pub make() = {my r: ref _ (float,str) = ref {run: \f -> {f (7,"s"); ()}}; r}
make().get()"#;
    let (code, types) = Prelude::standard()
        .unwrap()
        .inspect_script(src.into())
        .unwrap();
    assert_eq!(
        types,
        [("make".into(), Some("() -> ref '[] (float, str)".into()))]
    );
    assert_eq!(code.run(&mut Vec::new(), 100).unwrap(), [r#"(7.0, "s")"#]);
    assert_eq!(
        compile(&src.replace("make().get()", r#"make().update(\_ -> (false,"s"))"#))
            .err()
            .unwrap()
            .cause,
        Cause::InconsistentTypes
    );
}

#[test]
fn selected_custom_reference_runs_only_when_read() {
    let src = r#"pub observe(flag: bool) = {
    my $flag = flag
    my a: ref _ int = ref {run: \f -> {say 1; f 7; say 90; ()}}
    my b: ref _ int = ref {run: \f -> {say 2; f 8; say 91; ()}}
    my chosen = if $flag: ({say 11; a}) else: ({say 22; b})
    say 100
    &flag = if flag: false else: true
    chosen.get()
}
(observe true, observe false)"#;
    let (script, types) = Prelude::standard()
        .unwrap()
        .inspect_script(src.into())
        .unwrap();
    assert_eq!(
        types,
        [("observe".into(), Some("bool -> [out] int".into()))]
    );
    let mut output = Vec::new();
    assert_eq!(script.run(&mut output, 100).unwrap(), ["(7, 8)"]);
    assert_eq!(output, b"11\n100\n1\n22\n100\n2\n");
}

#[test]
fn mixed_reference_choice_uses_only_the_selected_run_and_live_cell() {
    let source = r#"pub observe(flag: bool) = {
    my $cell = 7
    my a: ref _ int = &cell
    my b: ref _ int = ref {run: \f -> {say 20; f 8; say 21; ()}}
    my r = if flag: a else: b
    say 10
    my before = r.get()
    say 11
    r.update(\v -> {say v; v+1})
    (before,$cell)
}
(observe true, observe false)"#;
    let case = source
        .replace("flag: bool", "flag: int")
        .replace("if flag: a else: b", "(case flag: 1 -> a, _ -> b)")
        .replace("observe true, observe false", "observe 1, observe 2");
    for source in [source, &case] {
        assert_eq!(
            run(source),
            (
                vec!["((7, 8), (8, 7))".into()],
                "10\n11\n7\n10\n20\n11\n20\n8\n21\n".into()
            )
        );
        assert!(compile(&source.replace("say v; v+1", "say v; false")).is_err());
    }
}

#[test]
fn mixed_reference_choice_preserves_replacement_ranges_and_callback_permissions() {
    let replaced = r#"pub observe(flag: bool) = {
    my $cell = 7
    my a: ref _ int = &cell
    my b: ref _ int = ref {run: \f -> {say: f 8; ()}}
    my $flag = flag
    my &r = if $flag: a else: b
    &flag = if flag: false else: true
    &r=42
    $cell
}
(observe true, observe false)"#;
    assert_eq!(run(replaced), (vec!["(42, 7)".into()], "42\n".into()));
    let range = r#"pub observe(flag: bool) = {
    my $cell = "hello!"
    my a: ref _ str = &cell
    my b: ref _ str = ref {run: \f -> {say: f "world?"; ()}}
    my &chosen = if flag: a else: b
    &chosen[1..<3] = "X"
    $cell
}
(observe true, observe false)"#;
    assert_eq!(
        run(range),
        (vec![r#"("hXlo!", "hello!")"#.into()], "wXld?\n".into())
    );
    let handled = r#"act ask:
    our get: () -> int
our with(n: int, action: [ask] _) = catch action:
    ask::get(), k -> with(n, k n)
    v -> v
pub observe(flag: bool) = {
    my $cell = 7
    my a: ref _ int = &cell
    my b: ref _ int = ref {run: \f -> with(1, say: f (ask::get()))}
    my updater x = x * 10 + ask::get()
    my chosen = if flag: a else: b
    my method = chosen.run
    method updater
    $cell
}
with(9, observe true)
with(9, observe false)"#;
    assert_eq!(run(handled), (vec!["79".into(), "7".into()], "19\n".into()));
}

#[test]
fn mixed_reference_choices_keep_the_initializer_and_reject_a_dead_location() {
    let source = r#"pub observe(flag: bool) = {
    my $cell = (7,"hello")
    my b = ref {run: \f -> {f (8,"world"); ()}}
    my chosen = if flag: &cell else: b
    my nested = if flag: b else: chosen
    my marked: ref _ (float,str) = nested
    marked.get()
}
observe true"#;
    let error = compile(source).err().unwrap();
    assert_eq!(error.cause, Cause::InconsistentTypes);
    let origins = error.origins.unwrap();
    assert_eq!(&source[origins.expected.range], "(float,str)");
    assert_eq!(&source[origins.actual.range], r#"(7,"hello")"#);
    assert_eq!(origins.expected.ty, "(float, str)");
    assert_eq!(origins.actual.ty, "(int, str)");

    let escaped = r#"pub observe(flag: bool) = {
    my a = {my $cell = 7; &cell}
    my b: ref _ int = ref {run: \f -> {f 8; ()}}
    my chosen = if flag: a else: b
    chosen.get()
}
observe true"#;
    assert_eq!(
        compile(escaped).err().unwrap().cause,
        Cause::UnhandledReference
    );
}

#[test]
fn a_flat_mixed_reference_chain_updates_the_saved_location() {
    for size in [4, 16, 64] {
        let mut source = String::from(
            r#"pub observe(flag: int) = {
    my $left = 7
    my $right = 8
    my a: ref _ int = &left
    my b: ref _ int = &right
    my c: ref _ int = ref {run: \f -> {say: f 9; ()}}
    my $flag = flag
    my &r = if $flag == 0: a"#,
        );
        for i in 1..size {
            let arm = if i % 2 == 0 { "a" } else { "c" };
            source.push_str(&format!(" elsif $flag == {i}: {arm}"));
        }
        source.push_str(
            " else: b\n    &flag = 0\n    &r=42\n    ($left,$right)\n}\n(observe 0, observe 3, observe 65)",
        );
        assert_eq!(
            run(&source),
            (vec!["((42, 8), (7, 8), (7, 42))".into()], "42\n".into())
        );
    }
}

#[test]
fn selected_custom_references_keep_their_shape_in_products() {
    for src in [
        r#"pub observe(flag: bool) = {
    my a: ref _ int = ref {run: \f -> {say 1; f 7; say 90; ()}}
    my b: ref _ int = ref {run: \f -> {say 2; f 8; say 91; ()}}
    my x = {x:a,}; my y = {x:b,}; my chosen = if flag: x else: y; chosen.x.get()
}
(observe true, observe false)"#,
        r#"struct holder 't { x: 't }
pub observe(flag: bool) = {
    my a: ref _ int = ref {run: \f -> {say 1; f 7; say 90; ()}}
    my b: ref _ int = ref {run: \f -> {say 2; f 8; say 91; ()}}
    my x = holder {x:a}; my y = holder {x:b}; my chosen = if flag: x else: y; chosen.x.get()
}
(observe true, observe false)"#,
    ] {
        let (roots, output) = run(src);
        assert_eq!(roots, ["(7, 8)"]);
        assert_eq!(output, "1\n2\n");
    }
    let (roots, output) = run(r#"pub observe(flag: int) = {
    my a: ref _ int = ref {run: \f -> {say 1; f 7; say 90; ()}}
    my b: ref _ int = ref {run: \f -> {say 2; f 8; say 91; ()}}
    my chosen = (case flag: 1 -> a, _ -> b)
    chosen.get()
}
(observe 1, observe 2)"#);
    assert_eq!(roots, ["(7, 8)"]);
    assert_eq!(output, "1\n2\n");
    let (roots, output) = run(r#"pub observe(flag: bool) = {
    my a: ref _ (int,str) = ref {run: \f -> {say 1; f (7,"a"); say 90; ()}}
    my b: ref _ (int,str) = ref {run: \f -> {say 2; f (8,"b"); say 91; ()}}
    my chosen = if flag: a else: b; chosen.get()
}
(observe true, observe false)"#);
    assert_eq!(roots, [r#"((7, "a"), (8, "b"))"#]);
    assert_eq!(output, "1\n2\n");
}

#[test]
fn selected_custom_reference_keeps_checked_content_type() {
    let src = r#"pub observe(flag: bool) = {
    my a: ref _ (int,str) = ref {run: \f -> {f (7,"a"); ()}}
    my b: ref _ (int,str) = ref {run: \f -> {f (8,"b"); ()}}
    my chosen = if flag: a else: b
    my same: ref _ (int,str) = chosen
    42
}
observe true"#;
    assert_eq!(run(src).0, ["42"]);
    for value in ["chosen", "a"] {
        let bad = src.replace(
            "my same: ref _ (int,str) = chosen",
            &format!("my same: ref _ (float,str) = {value}"),
        );
        assert_eq!(compile(&bad).err().unwrap().cause, Cause::InconsistentTypes);
    }
    let unannotated = src
        .replace(": ref _ (int,str) = ref", " = ref")
        .replace("same: ref _ (int,str)", "same: ref _ (float,str)")
        .replace("    42", "    same.get()");
    assert_eq!(run(&unannotated).0, [r#"(7.0, "a")"#]);
}

#[test]
fn selected_custom_reference_retains_each_arms_casts_until_ascribed() {
    let source = r#"pub go(flag: bool) = {
    my a: ref _ float = ref {run: \f -> {say: f 7; ()}}
    my b = ref {run: \f -> {say: f 8; ()}}
    my chosen = if flag: a else: b
    chosen.update(\x -> x)
}
(go true, go false)"#;
    assert_eq!(run(source).1, "7.0\n8\n");
    let annotated = source.replace(
        "chosen.update",
        "my normalized: ref _ float = chosen; normalized.update",
    );
    assert_eq!(run(&annotated).1, "7.0\n8.0\n");
}

#[test]
fn selected_custom_reference_preserves_callback_permissions_and_reentry() {
    let oracle = r#"act ask:
    our get: () -> int
our with(n: int, action: [ask] _) = catch action:
    ask::get(), k -> with(n, k n)
    v -> v
pub observe(flag: bool) = {
    my a: ref _ int = ref {run: \f -> with(1, say: f (ask::get()))}
    my b: ref _ int = ref {run: \f -> with(2, say: f (ask::get()))}
    my f x = x * 10 + ask::get()
    my chosen = if flag: a else: b
    my method = chosen.run
    method f
}
with(9, observe true)
with(9, observe false)"#;
    assert_eq!(
        run(oracle),
        (vec!["()".into(), "()".into()], "19\n29\n".into())
    );
    let oracle = r#"act flip:
    our coin: () -> bool
our all_paths(action: [flip] _) = catch action:
    flip::coin(), k -> all_paths(k true) + all_paths(k false)
    v -> [v]
our read(): int = {
    my a: ref _ int = ref {run: \f -> {say 1; f 7; ()}}
    my b: ref _ int = ref {run: \f -> {say 2; f 8; ()}}
    my chosen = if flip::coin(): a else: b
    chosen.get()
}
all_paths(read())"#;
    assert_eq!(run(oracle), (vec!["[7, 8]".into()], "1\n2\n".into()));
}

#[test]
fn selected_custom_reference_runs_all_updates_but_requires_a_first_read() {
    let each = r#"pub observe(flag: bool) = {
    my a: ref _ int = ref {run: \f -> {say 1; f 7; say 90; say: f 9; ()}}
    my b: ref _ int = ref {run: \f -> {say 2; f 8; say 91; say: f 10; ()}}
    my chosen = if flag: a else: b; chosen.update(\x -> x+1)
}
(observe true, observe false)"#;
    assert_eq!(
        run(each),
        (vec!["((), ())".into()], "1\n90\n10\n2\n91\n11\n".into())
    );
    let absent = compile(
        r#"pub observe(flag: bool) = {
    my a: ref _ int = ref {run: \f -> {say 1; f 7; say 90; ()}}
    my b: ref _ int = ref {run: \f -> {say 2; ()}}
    my chosen = if flag: a else: b; chosen.get()
}
(observe true, observe false)"#,
    )
    .unwrap();
    let mut output = Vec::new();
    let Err(yu_core::effect::nominal::syntax::script::RunError::Abort(message)) =
        absent.run(&mut output, 100)
    else {
        panic!("get must abort when the selected run does not call back");
    };
    assert_eq!(
        &*message,
        "ref.get: run returned without calling the callback"
    );
    assert_eq!(output, b"1\n2\n");
}

#[test]
fn selected_custom_reference_leaves_unreached_arms_unpacked() {
    let src = r#"pub observe(n: int) = {
    my chosen = if n == 1: ({my captured = n+10; say 1; ref {run: \f -> {f captured; ()}}})
    elsif n == 2: ({my captured = n+20; say 2; ref {run: \f -> {f captured; ()}}})
    else: ({my captured = n+30; say 3; ref {run: \f -> {f captured; ()}}})
    (chosen.get(), chosen.get())
}
(observe 1, observe 2, observe 3)"#;
    let (roots, output) = run(src);
    assert_eq!(roots, ["((11, 11), (22, 22), (33, 33))"]);
    assert_eq!(output, "1\n2\n3\n");
}

#[test]
fn repeated_arm_reference_keeps_its_identity_and_branch_effects() {
    let src = r#"pub observe(n: int) = {
    my r: ref _ int = ref {run: \f -> {say 10; f 7; say 90; ()}}
    my chosen = if n == 1: ({say 1; r})
    elsif n == 2: ({say 2; r})
    else: ({say 3; r})
    chosen.get()
}
(observe 1, observe 2, observe 3)"#;
    assert_eq!(
        run(src),
        (vec!["(7, 7, 7)".into()], "1\n10\n2\n10\n3\n10\n".into())
    );
}

#[test]
fn labeled_sub_consumes_only_the_first_receiver_parameter() {
    let fixture = include_str!("fixtures/curried-sub-receiver.yu");
    let prelude = Prelude::standard().unwrap();
    for receiver in [
        r"sub \'done (x:int) (y:int) ->",
        r"sub 'done: \(x:int) (y:int) ->",
        r"sub::sub \'done (x:int) (y:int) ->",
    ] {
        let source = fixture.replace(r"sub \'done (x:int) (y:int) ->", receiver);
        let (script, types) = prelude.inspect_script(source.into()).unwrap();
        assert!(types.contains(&("make".into(), Some("() -> int -> int -> [out] int".into()))));
        let mut stdout = Vec::new();
        script.run(&mut stdout, 500).unwrap();
        assert_eq!(stdout, b"10\n20\n30\n19\n7\n19\n8\n");
    }
    let escaped = r"my f = sub \'old x -> 'old.return x
say: sub 'old: f 42";
    assert!(matches!(
        compile(escaped).err().unwrap().cause,
        Cause::Unhandled(_)
    ));
    assert_eq!(
        run(r"my f = sub \x 'later -> {say 81; x}
say 1")
        .1,
        "1\n"
    );
    assert_eq!(
        run(r"my f = sub \'d x x -> x
say: f 1 42")
        .1,
        "42\n"
    );
}
