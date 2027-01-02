#![cfg(feature = "syntax")]
//! The reference script and both dispatch modes of the independent
//! machine share a checked source tree, never state or output.
use std::{fs, path::Path};
use yu_core::effect::nominal::syntax::{
    Prelude,
    script::{
        Host,
        cps::{Report, RuntimeError},
    },
};

fn diff(lib: &Prelude, src: &str, file: Option<&Path>, expected: Option<&str>) -> Report {
    let (script, p) = lib
        .compile_cps_at(src.into(), file)
        .unwrap_or_else(|e| panic!("{file:?} {src}: {e:?}"));
    let mut bytes = Vec::new();
    script
        .run_with_host(&mut bytes, 65536, Host::Preview)
        .unwrap();
    if let Some(expected) = expected {
        assert_eq!(bytes, expected.as_bytes(), "{src}");
    }
    assert_eq!(p.run(65536).unwrap(), bytes, "{src}");
    let standalone = lib.compile_cps_program_at(src.into(), file).unwrap();
    assert_eq!(standalone.instructions(), p.instructions(), "{src}");
    assert_eq!(standalone.run(65536).unwrap(), bytes, "{src}");
    let (observed, stats) = p.observe(65536).unwrap();
    assert_eq!(observed, bytes, "{src}");
    stats
}

fn check(src: &str, expected: &str) -> Report {
    diff(&Prelude::standard().unwrap(), src, None, Some(expected))
}

#[test]
fn string_range_reads_use_grapheme_offsets() {
    check(
        r#"say "yuami"[1..]
say "yuami"[1..3]
say "yuami"[1..<3]
my text = "é👩‍🚀湯浴み"
my span = 1..<3
say text[span]
say text[0..0]
say text[1..][1..]
say text[2..].len
say text[5..].len"#,
        "uami\nuam\nua\n👩‍🚀湯\né\n湯浴み\n3\n0\n",
    );
}

#[test]
fn string_indices_on_elements_of_computed_lists() {
    check(
        r#"say: ["@a"].filter(\_ -> true).map(\s -> s[1..])
my texts = ["@👩‍🚀b"].map(\x -> x)
say: texts.map(\s -> s[1..1])
say: texts.map(\s -> s[1].to_string)
say: [[1,2]].filter(\_ -> true).map(\xs -> xs[1..])"#,
        "[a]\n[👩‍🚀]\n[👩‍🚀]\n[[2]]\n",
    );
}

#[test]
fn string_indices_follow_the_selected_dictionary_through_a_shared_call() {
    check(
        r#"use std::list::*
my at xs i = xs[i]
say: ["@a"].filter(\_ -> true).map(\s -> at s (1..))
say: at [1,2] (1..)
say: at "yu" (1..)"#,
        "[a]\n[2]\nu\n",
    );
}

#[test]
fn string_range_reads_clip_both_ends_before_narrowing() {
    check(
        r#"my s = "é\r\n猫"
say s[-2..0]
say s[2..99]
say s[2..1].len
say s[0..<(-1)].len
say s[1..<1].len
say s[99..].len
say ""[0..].len
say s[99999999999999999999999999999..].len
say s[-99999999999999999999999999999..99999999999999999999999999999].len
my part b = if b: 1.. else: 0..<1
say s[part true].len
say s[part false]"#,
        "é\n猫\n0\n0\n0\n0\n0\n0\n3\n2\né\n",
    );
}

#[test]
fn string_range_reads_through_a_shared_index_function() {
    check(
        r#"use std::list::*
my at xs i = xs[i]
my start() = {say "start"; 1}
my stop() = {say "stop"; 3}
say: at "yuami" (start()..<stop())
say: at [1, 2, 3] (1..)
say: at "初雪" (1..)
say: at [1, 2, 3] 0"#,
        "start\nstop\nua\n[2, 3]\n雪\n1\n",
    );
}

#[test]
fn list_range_reads_through_a_shared_index_function() {
    check(
        "use std::list::*
my at xs i = xs[i]
my xs = [1,2,3]
say: at xs (1..)
say: at xs 1
say: xs.index(0..<2)
say: at [true,false] (0..0)",
        "[2, 3]\n2\n[1, 2]\n[true]\n",
    );
}

#[test]
fn list_range_reads_clip_before_narrowing_and_retain_nested_rows() {
    check(
        "my xs = [10,20,30,40]
my from i = {say i; i}
say: xs[(from 1)..(from 2)]
say xs[1..]
say xs[1..<3]
say xs[2..1]
say xs[2..<2]
say xs[-2..1]
say xs[0..<(-1)]
say xs[9..]
say xs[1..99999999999999999999999999999]
say xs[99999999999999999999999999999..]
my empty: list int = []
say empty[0..]
my r = 1..2
say [[1,2],[],[3],[4,5]][r]
say [(1,2),(3,4),(5,6)][1..][1].0
say xs[1..][1..]
say xs[1]",
        "1\n2\n[20, 30]\n[20, 30, 40]\n[20, 30]\n[]\n[]\n[10, 20]\n[]\n[]\n[20, 30, 40]\n[]\n[]\n[[], [3]]\n5\n[30, 40]\n20\n",
    );
}

#[test]
fn list_rest_annotations_keep_the_same_trim_on_both_machines() {
    check(
        include_str!("fixtures/list-rest-annotations.yu"),
        "[3, 4, 5]\n[]\n[4, 5]\n(3, [4], 5)\n(3, [], 5)\n(0, [], 0)\n(0, [], 0)\n(3, [4, 5], [3, 4, 5])\n[4, 5]\n7\n7\n",
    );
    use yu_core::effect::nominal::syntax::{Cause, script::cps::Error};
    let prelude = Prelude::standard().unwrap();
    for source in [
        "pub f(xs:list int)=case xs: [..rs:list float]->rs\nsay 3",
        "pub f(xs:list int)=case xs: _->0,[x,..rs:list str]->1\nsay 3",
    ] {
        let Err(Error::Script(issue)) = prelude.compile_cps_program_at(source.into(), None) else {
            panic!("expected an invariant rest type error: {source}");
        };
        assert_eq!(issue.cause, Cause::InconsistentTypes);
    }
}

#[test]
fn ordinary_list_alternative_bindings_skip_all_failed_projections_on_both_machines() {
    check(
        include_str!("fixtures/ordinary-list-alternative-bindings.yu"),
        "[3]\n[3]\n[]\n[]\n[4, 5]\n7\n7\n(3, [4])\n(3, [4])\n(3, [4])\n(9, [])\n(9, [])\n",
    );
}

#[test]
fn directly_tagged_nested_positional_payloads() {
    check(
        include_str!("fixtures/tagged-nested-tuple.yu"),
        "41\n41.0\n41\n41\n43\n43.0\n",
    );
}

#[test]
fn compound_arrow_names_are_checked_by_both_machines() {
    use yu_core::effect::nominal::syntax::{Cause, script::cps::Error};
    let library = Prelude::standard().unwrap();
    for source in [
        "our f(g:(missing,int)->int):int=1\nsay 3",
        "our f(g:int->{x:missing}):int=1\nsay 3",
        "our f(g:int->list (int,missing)):int=1\nsay 3",
    ] {
        let issue = library.compile_script(source.into()).err().expect(source);
        assert_eq!(issue.cause, Cause::Unknown("missing".into()), "{source}");
        assert_eq!(&source[issue.range.clone()], "missing", "{source}");
        let Err(Error::Script(cps)) = library.compile_cps_program_at(source.into(), None) else {
            panic!("expected a source diagnostic for {source}");
        };
        assert_eq!(cps.cause, issue.cause, "{source}");
        assert_eq!(cps.range, issue.range, "{source}");
    }
}

#[test]
fn a_missing_operation_is_rejected_before_translation() {
    use yu_core::effect::nominal::syntax::{Cause, script::cps::Error};
    let library = Prelude::standard().unwrap();
    let prefix = "act ask:\n    our get: () -> int\n";
    for (header, tail) in [
        ("our f()=ask::missing()", "say 1"),
        ("our f(): [ask] int=ask::missing()", "say 1"),
        ("our f()=ask::missing()", "say: f()"),
    ] {
        let source = format!("{prefix}{header}\n{tail}");
        let issue = library
            .compile_script(source.clone().into())
            .err()
            .expect(&source);
        let start = source.find("ask::missing").unwrap();
        assert_eq!(issue.cause, Cause::Unknown("missing".into()), "{source}");
        assert_eq!(issue.range, start..start + 3, "{source}");
        let Err(Error::Script(cps)) = library.compile_cps_program_at(source.clone().into(), None)
        else {
            panic!("expected a source diagnostic for {source}");
        };
        assert_eq!(cps.cause, issue.cause, "{source}");
        assert_eq!(cps.range, issue.range, "{source}");
        let Err(Error::Script(combined)) = library.compile_cps_at(source.clone().into(), None)
        else {
            panic!("expected a source diagnostic for {source}");
        };
        assert_eq!(combined.cause, issue.cause, "{source}");
        assert_eq!(combined.range, issue.range, "{source}");
    }
    let good = format!(
        "{prefix}our f()=ask::get()\nsay: catch f():\n    ask::get(), k -> k 7\n    v -> v"
    );
    check(&good, "7\n");
}

#[test]
fn missing_enum_constructors_precede_cps_translation() {
    use yu_core::effect::nominal::syntax::{Cause, script::cps::Error};
    let library = Prelude::standard().unwrap();
    for (header, name, first_tail) in [
        ("enum e:\n    c\n", "e", "::missing"),
        ("mod o:\n    our enum e:\n        c\n", "o::e", "::e"),
        (
            "mod o:\n    our enum e:\n        c\nuse o::e as k\n",
            "k",
            "::missing",
        ),
    ] {
        for tail in ["say 1", "say: f()"] {
            let source = format!("{header}our f()={name}::missing()\n{tail}");
            let issue = library
                .compile_script(source.clone().into())
                .err()
                .expect(&source);
            let start = source.rfind(&format!("{name}::missing")).unwrap()
                + name.find("::").unwrap_or(name.len());
            assert_eq!(issue.cause, Cause::Unknown("missing".into()), "{source}");
            assert_eq!(issue.range, start..start + first_tail.len(), "{source}");
            let Err(Error::Script(cps)) =
                library.compile_cps_program_at(source.clone().into(), None)
            else {
                panic!("expected a source diagnostic for {source}");
            };
            assert_eq!(cps.cause, issue.cause, "{source}");
            assert_eq!(cps.range, issue.range, "{source}");
        }
    }
    check(
        "enum e:\n    c\nour f()=case e::c: e::c -> 7\nsay: f()",
        "7\n",
    );
}

#[test]
fn closed_structure_field_names_precede_cps_translation() {
    use yu_core::effect::nominal::syntax::{Cause, script::cps::Error};
    let library = Prelude::standard().unwrap();
    for source in [
        "struct s {x:missing}\nsay 1",
        "struct s (missing)\nsay 1",
        "struct s {x:list missing}\nsay 1",
        "struct s {f: () -> missing}\nsay 1",
        "struct s {f: missing -> int}\nsay 1",
        "type s with:\n    struct self {x:missing}\nsay 1",
    ] {
        let issue = library.compile_script(source.into()).err().expect(source);
        let start = source.rfind("missing").unwrap();
        assert_eq!(issue.cause, Cause::Unknown("missing".into()), "{source}");
        assert_eq!(issue.range, start..start + 7, "{source}");
        let Err(Error::Script(cps)) = library.compile_cps_program_at(source.into(), None) else {
            panic!("expected a source diagnostic for {source}");
        };
        assert_eq!(cps.cause, issue.cause, "{source}");
        assert_eq!(cps.range, issue.range, "{source}");
    }
    check("struct s {x:int}\nsay: (s {x:7}).x", "7\n");
}

#[test]
fn a_type_alias_is_not_a_value_namespace_before_cps_translation() {
    use yu_core::effect::nominal::syntax::{Cause, script::cps::Error};
    let library = Prelude::standard().unwrap();
    for tail in ["say 1", "say: f()"] {
        let source = format!("enum e:\n    c\ntype te=e\nour f()=te::c\n{tail}");
        let start = source.rfind("te::c").unwrap();
        let issue = library
            .compile_script(source.clone().into())
            .err()
            .expect(&source);
        assert_eq!(issue.cause, Cause::Unknown("te".into()));
        assert_eq!(issue.range, start..start + 2);
        let Err(Error::Script(cps)) = library.compile_cps_program_at(source.into(), None) else {
            panic!("expected a type-alias namespace error");
        };
        assert_eq!(cps.cause, issue.cause);
        assert_eq!(cps.range, issue.range);
    }
}

#[test]
fn enum_payload_type_names_precede_cps_translation() {
    use yu_core::effect::nominal::syntax::{Cause, script::cps::Error};
    let library = Prelude::standard().unwrap();
    for source in [
        "enum e:\n    c missing\nsay 1",
        "enum e:\n    c list missing\nsay 1",
        "enum e:\n    c {x:missing}\nsay 1",
        "enum e:\n    c int missing\nsay 1",
        "mod o:\n    my missing=7\n    our enum e:\n        c missing\nsay 1",
    ] {
        let issue = library.compile_script(source.into()).err().expect(source);
        let start = source.rfind("missing").unwrap();
        assert_eq!(issue.cause, Cause::Unknown("missing".into()), "{source}");
        assert_eq!(issue.range, start..start + 7, "{source}");
        let Err(Error::Script(cps)) = library.compile_cps_program_at(source.into(), None) else {
            panic!("expected a source diagnostic for {source}");
        };
        assert_eq!(cps.cause, issue.cause, "{source}");
        assert_eq!(cps.range, issue.range, "{source}");
    }
    check(
        "type t=int\nenum e:\n    c t\nsay: case e::c 7:\n    e::c n -> n",
        "7\n",
    );
}

#[test]
fn positional_pattern_type_names_are_checked_by_both_machines() {
    check(
        include_str!("fixtures/positional-type-names.yu"),
        "42\n42\n41\n2\n2\n",
    );
    use yu_core::effect::nominal::syntax::{Cause, script::cps::Error};
    let library = Prelude::standard().unwrap();
    for source in [
        "our p()={my (_:missing_type,x)=(1,2);x}\nsay 3",
        r"our p=\((_:missing_type,x))->x
say 3",
    ] {
        let Err(Error::Script(issue)) = library.compile_cps_program_at(source.into(), None) else {
            panic!("expected written type-name error: {source}");
        };
        assert_eq!(issue.cause, Cause::Unknown("missing_type".into()));
        assert_eq!(&source[issue.range], "missing_type");
    }
}

#[test]
fn local_named_function_signatures_are_checked_by_both_machines() {
    check(
        include_str!("fixtures/local-function-type-names.yu"),
        "42\n42\n41\n2\n",
    );
    use yu_core::effect::nominal::syntax::{Cause, script::cps::Error};
    let library = Prelude::standard().unwrap();
    for source in [
        "our p()={my g(_:missing_type)=1;2}\nsay 3",
        "our p()={my g():((missing_type))=1;2}\nsay 3",
    ] {
        let Err(Error::Script(issue)) = library.compile_cps_program_at(source.into(), None) else {
            panic!("expected written type-name error: {source}");
        };
        assert_eq!(issue.cause, Cause::Unknown("missing_type".into()));
        assert_eq!(&source[issue.range], "missing_type");
    }
}

#[test]
fn discarded_and_grouped_annotations_are_checked_by_both_machines() {
    check(
        include_str!("fixtures/discarded-local-type-names.yu"),
        "41\n2\n1\n2\n2\n2\n",
    );
    use yu_core::effect::nominal::syntax::{Cause, script::cps::Error};
    let library = Prelude::standard().unwrap();
    for source in [
        "our p()={my (_:missing_type)=1;2}\nsay 3",
        r"our p()={my f=\(_:missing_type)->1;2}
say 3",
    ] {
        let Err(Error::Script(issue)) = library.compile_cps_program_at(source.into(), None) else {
            panic!("expected written type-name error: {source}");
        };
        assert_eq!(issue.cause, Cause::Unknown("missing_type".into()));
        assert_eq!(&source[issue.range], "missing_type");
    }
}

#[test]
fn direct_named_lambda_checks_local_type_in_the_shared_front_end() {
    use yu_core::effect::nominal::syntax::{Cause, script::cps::Error};
    let source = r"our f=\()->{my g=\(x:missing_type)->1;2}
say 3";
    let Err(Error::Script(issue)) = Prelude::standard()
        .unwrap()
        .compile_cps_program_at(source.into(), None)
    else {
        panic!("expected a source diagnostic for {source}");
    };
    assert_eq!(issue.cause, Cause::Unknown("missing_type".into()));
    assert_eq!(&source[issue.range], "missing_type");
}

#[test]
fn unused_local_lambda_annotation_names_are_checked() {
    check(
        r"our p()={my f=\(x:((int)))->x+1;f 41}
say: p()",
        "42\n",
    );
    let prelude = Prelude::standard().unwrap();
    let source = r"our p()={my f=\(x:((missing_type)))->1;2}
say 3";
    assert!(prelude.compile_cps_program_at(source.into(), None).is_err());
}

#[test]
fn unused_inline_ascriptions_are_checked_by_the_shared_front_end() {
    use yu_core::effect::nominal::syntax::{Cause, script::cps::Error};
    for source in [
        "our p()={my unused=(1 as ((missing_type)));2}\nsay 3",
        "our p()=(1 as missing_type int)\nsay 3",
        "our p()=([] as list (missing_type int))\nsay 3",
        "our f(x:missing_type int)=7\nsay 3",
        "our f(x):missing_type int=x\nsay 3",
    ] {
        let Err(Error::Script(issue)) = Prelude::standard()
            .unwrap()
            .compile_cps_program_at(source.into(), None)
        else {
            panic!("expected a source diagnostic for {source}");
        };
        assert_eq!(issue.cause, Cause::Unknown("missing_type".into()));
        assert_eq!(&source[issue.range], "missing_type");
    }
    check("our p()=(41 as int)+1\nsay: p()", "42\n");
}

#[test]
fn unused_local_annotation_names_are_checked() {
    check("our p()={my x:((int))=41;x+1}\nsay: p()", "42\n");
    let prelude = Prelude::standard().unwrap();
    let source = "our p()={my x:((missing_type))=1;2}\nsay 3";
    assert!(prelude.compile_cps_program_at(source.into(), None).is_err());
}

#[test]
fn tagged_record_cases_preserve_required_field_views_on_both_machines() {
    check(
        include_str!("fixtures/tagged-record-case.yu"),
        "41.0\n41\n41.0\n41\n41\n42\n41\n43\n44\n",
    );
    let bad = "our p(n:int)=case (:pt {a:n,b:true}): :pt {a:x,b:y}->x, :pt {a:x,b:y}->{my wrong:int=true;wrong}\nsay 3";
    assert!(
        Prelude::standard()
            .unwrap()
            .compile_cps_program_at(bad.into(), None)
            .is_err()
    );
}

#[test]
fn grouped_nominal_cases_preserve_payloads_on_both_machines() {
    check(
        include_str!("fixtures/grouped-nominal-case.yu"),
        "20.5\n20.5\n20.5\n9\n(0.0, 20.5, 0.0)\n0\n",
    );
    use yu_core::effect::nominal::syntax::{Cause, script::cps::Error};
    let prelude = Prelude::standard().unwrap();
    let source =
        "pub f()=case opt::just 41: ((opt::just n))->0, ((opt::just (n:bool)))->1, _->2\nsay 3";
    let Err(Error::Script(issue)) = prelude.compile_cps_program_at(source.into(), None) else {
        panic!("expected the dormant nominal case type error");
    };
    assert_eq!(issue.cause, Cause::InconsistentTypes);
}

#[test]
fn grouped_scalar_case_annotations_use_the_same_views_on_both_machines() {
    check(
        include_str!("fixtures/grouped-scalar-case-annotation.yu"),
        "41.0\n1\n41.0\n42\n(41.0, (41, true))\n(41.0, 41, true)\n41.0\n(41.0, true, 2)\n(41.0, true)\n",
    );
    use yu_core::effect::nominal::syntax::{Cause, script::cps::Error};
    let prelude = Prelude::standard().unwrap();
    let source = "our f(n:int)=case (:pt n): :pt raw->raw, :pt (x:((bool)))->0\nsay 3";
    let Err(Error::Script(issue)) = prelude.compile_cps_program_at(source.into(), None) else {
        panic!("expected the dormant case annotation's type error");
    };
    assert_eq!(issue.cause, Cause::InconsistentTypes);
}

#[test]
fn tagged_scalar_annotations_preserve_the_payload_view_on_both_machines() {
    check(
        include_str!("fixtures/tagged-scalar-annotation.yu"),
        "41.0\n41\n41.0\n41\n41.0\n8\n42.0\n",
    );
    let bad =
        "our p(n:int)=case (:pt n): :pt (x:float)->x, :pt y->{my wrong:int=true;y}\nsay: p 41";
    assert!(
        Prelude::standard()
            .unwrap()
            .compile_cps_program_at(bad.into(), None)
            .is_err()
    );
}

#[test]
fn grouped_stored_arrows_use_the_same_value_views_and_effect_order() {
    check(
        include_str!("fixtures/grouped-stored-arrow.yu"),
        "6\n41.0\n3\n42\n7\n8\n18\n9\n19\n11\n42\n9\n",
    );
    let bad = r"our p()={my f:((int)->(int))=\x->true;1}
say 3";
    assert!(
        Prelude::standard()
            .unwrap()
            .compile_cps_program_at(bad.into(), None)
            .is_err()
    );
}

#[test]
fn stored_arrows_use_the_same_value_views_and_effect_order() {
    check(
        include_str!("fixtures/stored-arrow.yu"),
        "6\n41.0\n3\n42\n7\n8\n18\n9\n19\n11\n42\n9\n",
    );
}

#[test]
fn stored_arrows_do_not_add_a_handler_grant() {
    check(
        r"act ask:
    our get: () -> int
my local h = catch h():
    ask::get(), k -> 2
my read:() -> [ask] int = \() -> ask::get()
say: catch read():
    ask::get(), k -> 3
say: catch (local read):
    ask::get(), k -> 1",
        "3\n1\n",
    );
}

#[test]
fn stored_arrows_preserve_protection_and_weak_aliases() {
    check(
        r"act ask:
    our get: () -> int
our g()=ask::get()
my h:()->int=g
our invoke f=catch f():
    ask::get(), k -> 7
say: catch (invoke g):
    ask::get(), k -> 9
say: catch (invoke h):
    ask::get(), k -> 9",
        "9\n9\n",
    );

    check(
        r"act ask:
    our get: () -> int
our run(n:int, action:[ask] _) = catch action:
    ask::get(), k -> run(n,k n)
    v -> v
our layer(n:int,f)=run(n,f(\()->ask::get()))
our outer()=layer(1,\x->{my h:()->int=x;layer(2,\z->h()*10+z())})
say: run(9,outer())",
        "12\n",
    );
    check(
        r"our make(n:int)={say n;\x->x+n}
my raw=make 6
our f:int->float=raw
my alias=f
say: raw 1
say: f 2
say: alias 3
say: raw 4",
        "6\n7\n8.0\n9.0\n10\n",
    );
    check(
        r"type scalar=float
my f:scalar->scalar=\x->{say x;x}
say: f 41",
        "41.0\n41.0\n",
    );
}

#[test]
fn explicit_display_reaches_the_two_console_calls_and_interpolation() {
    let source = r#"struct counter {n:int} with:
    impl Display:
        pub c.show = "n=%{c.n}"
struct label {k:int}
impl Display label:
    pub x.show = "k=%{x.k}"
my x = counter {n:5,}
my y = label {k:9,}
say x
y.say
say: x.show
say: "%{y}!"
say 7"#;
    check(source, "n=5\nk=9\nn=5\nk=9!\n7\n");
}

#[test]
fn every_graph_example_also_runs_on_the_register_machine() {
    let lib = Prelude::standard().unwrap();
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tools/continuations/cps/examples");
    let mut files = fs::read_dir(dir)
        .unwrap()
        .map(|e| e.unwrap().path())
        .filter(|p| p.extension().is_some_and(|x| x == "yu"))
        .collect::<Vec<_>>();
    files.sort();
    assert!(!files.is_empty());
    for path in files {
        let t = diff(&lib, &fs::read_to_string(&path).unwrap(), Some(&path), None);
        assert_eq!(t.indexed + t.scanned, t.requests);
    }
}

#[test]
fn tail_depth_is_logical_and_is_restored_between_calls() {
    let src = "my even n = if n == 0: true else: odd(n-1)\nmy odd n = if n == 0: false else: even(n-1)\nsay (even 4096)\nsay (odd 4096)";
    let (_, p) = Prelude::standard()
        .unwrap()
        .compile_cps_at(src.into(), None)
        .unwrap();
    assert_eq!(p.run(4097), Err(RuntimeError::Depth));
    let (out, t) = p.observe(4098).unwrap();
    assert_eq!(out, b"true\nfalse\n");
    assert_eq!(t.max_returns, 1);
    assert_eq!(t.tails, 8192);
    assert_eq!(t.calls, t.direct);
    assert_eq!(p.run(4097), Err(RuntimeError::Depth));
}

#[test]
fn widening_preserves_return_addresses_and_never_repeats_output() {
    let t = check(
        "print \"once \"\nmy f n = if n < 1: 1 else: f(n-1) * 2\nsay (f 65)",
        "once 36893488147419103232\n",
    );
    assert!(t.expansions > 0 && t.direct > 0);
    check(
        "say (1/2+1/3)\nsay (3.25+1)\nsay (\"a\"+\"b\")\nsay \"%{2 * 21}\"",
        "5/6\n4.25\nab\n42\n",
    );
}

#[test]
fn captures_are_lexical_and_partial_calls_keep_earlier_arguments() {
    check(
        "my wrap x = \\y -> \\z -> x+y+z\nmy g = wrap 1 2\nsay (g 3)\nsay (g 20)",
        "6\n23\n",
    );
    check(
        "my plus x y = x+y\nmy one = plus 1\nmy x = 10\nmy x = x + 1\nsay (one x)",
        "12\n",
    );
}

#[test]
fn sibling_operations_and_reinstallation() {
    let stats = check(
        include_str!("../../../tools/continuations/cps/workloads/state.yu"),
        "7\n",
    );
    assert_eq!(stats.indexed, 2);
    assert_eq!(stats.resumes, 2);
    assert_ne!(stats.chosen[0].0, stats.chosen[1].0);
    assert_ne!(stats.chosen[0].2, stats.chosen[1].2);
}

#[test]
fn recaptured_siblings_resume_independently() {
    let stats = check(
        include_str!("../../../tools/continuations/cps/workloads/branch.yu"),
        "3328\n",
    );
    assert_eq!(stats.requests, 255);
    assert_eq!(stats.resumes, 510);
    assert_eq!(stats.forced_resumes, stats.resumes);
    assert_eq!(stats.closures, 0);
    assert_eq!(stats.indexed, stats.requests);
}

fn examples(paths: &[&str]) {
    let lib = Prelude::standard().unwrap();
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples");
    for name in paths {
        let file = root.join(format!("{name}.yu"));
        diff(lib, &fs::read_to_string(&file).unwrap(), Some(&file), None);
    }
}

#[test]
fn control_operations_use_dynamic_installations() {
    examples(&[
        "02_refs",
        "03_for_last",
        "04_sub_return",
        "playground/callback-hygiene",
        "playground/all-paths",
        "playground/local-change",
        "playground/list-update",
    ]);
    check(
        r#"my $x=0
for i in 0..5:
    &x = $x+1
    if $x == 1: redo
    if i == 2: next
    if i == 4: last
    say i
say $x"#,
        "0\n1\n3\n6\n",
    );
    check(
        r#"my incr &r = &r = $r + 1
my $n = 3
incr &n
my &m = &n
&m = 7
say $n"#,
        "7\n",
    );
}

#[test]
fn writes_select_the_live_side_of_the_cut() {
    check(
        r#"act get:
    our v: () -> int
say: catch ({my $s = 10; my a = get::v(); &s = $s + a; $s}):
    get::v(), k -> k 1 + k 2"#,
        "23\n",
    );
    check(
        r#"act get:
    our v: () -> int
my $s = 10
say: catch ({my a = get::v(); &s = $s + a; $s}):
    get::v(), k -> k 1 + k 2
say $s"#,
        "24\n13\n",
    );
    check(
        r#"my $x = {a: 1, b:2}
my before = $x
&x.a = {&x.b = 3; 10}
say before
say $x"#,
        "{a: 1, b: 2}\n{a: 10, b: 3}\n",
    );
}

#[test]
fn sequence_views_and_structural_bindings() {
    examples(&[
        "08_types",
        "09_optional_record_args",
        "10_effect_handler",
        "13_console",
        "playground/types",
        "playground/polymorphic-depth",
    ]);
    check(
        r#"say: [..(1..5)]
say: [0,..(3..<7),7][2]
say (builtin::length [..(1..1000000)])
say: [..(1..1000000)][1234]"#,
        "[1, 2, 3, 4, 5]\n4\n1000000\n1235\n",
    );
    check(
        r#"my area({width=2,height=width+1}) = width*height
say:area(width = 3)
say: area(height = 4)"#,
        "12\n8\n",
    );
    check(
        r#"my x = 2
my r={x, y:3}
my {x: value, ..q}=r
say {..r, a:1}
say (value+q.y)"#,
        "{a: 1, x: 2, y: 3}\n5\n",
    );
    check(
        r#"my f (n:float) = n
my g n: float = n
my x:float = 3
say (f 4)
say (g 5)
say x"#,
        "4.0\n5.0\n3.0\n",
    );
    check(
        "my f x = case x:\n    [a,..xs,b] if a>0 -> (a,xs,b)\n    _ -> (0,[],0)\nsay: f [2,3,4,5]",
        "(2, [3, 4], 5)\n",
    );
}

#[test]
fn out_of_range_is_fatal_even_inside_a_pending_print() {
    let lib = Prelude::standard().unwrap();
    for index in ["-1", "2", "123456789012345678901234567890"] {
        let (_, p) = lib
            .compile_cps_at(format!("say [4,5][{index}]").into(), None)
            .unwrap();
        assert_eq!(
            p.run(65_536),
            Err(RuntimeError::Abort(
                format!("index {index} out of bounds for length 2").into()
            ))
        );
    }
}

#[test]
fn recursive_construction_and_first_class_resumptions() {
    examples(&[
        "playground/recursive-lists",
        "playground/list-ports",
        "playground/interval-choice",
        "playground/local-echo",
        "playground/nondet-list",
        "playground/nondet-once",
        "playground/msplit",
        "playground/step-search",
        "playground/interleave",
        "playground/fair-bind",
    ]);
}

#[test]
fn map_and_fold_save_the_partial_accumulator() {
    examples(&[
        "15_grouped_moments",
        "17_filtered_columns",
        "18_row_expressions",
    ]);
    check(
        r#"act bit:
    our coin: () -> bool
my both(action: [bit] _) = catch action:
    bit::coin(), k -> both(k true) + both(k false)
my choose x = if x==2: (if bit::coin(): x else: 10) else: x
say: both: [1,2,3].map choose"#,
        "[1, 2, 3, 1, 10, 3]\n",
    );
    check(
        r#"act coin:
    our toss: () -> bool
my both(x: [coin] _) = catch x:
    coin::toss(), k -> both(k true) + both(k false)
my step a x = if x==2: (if coin::toss(): a+x else: a-x) else: a+x
say:both:[1,2,3].fold 0 step"#,
        "8\n",
    );
    check(
        r#"my add x = \y -> x+y
say: [1,2,3].fold 0 add"#,
        "6\n",
    );
}

#[test]
fn each_boundary_checks_its_own_permission() {
    let lib = Prelude::standard().unwrap();
    for (param, expected) in [
        ("h", "1\n"),
        ("(h: () -> [] int)", "1\n"),
        ("(h: () -> ['e] int)", "1\n"),
        ("(h: () -> [other] int)", "1\n"),
        ("(h: () -> [_] int)", "2\n"),
        ("(h: () -> [ask] int)", "2\n"),
    ] {
        let src = format!(
            r#"act ask:
    our get: () -> int
act other:
    our get: () -> int
my local {param} = catch h():
    ask::get(), k -> 2
my read() = ask::get()
say: catch (local read):
    ask::get(), k -> 1"#
        );
        diff(lib, &src, None, Some(expected));
    }
    check(
        r#"act ask:
    our get: () -> int
my through g h = g h
my release (h: () -> [_] int) = catch h():
    ask::get(), k -> 2
my read() = ask::get()
say: catch (through release read):
    ask::get(), k -> 1"#,
        "1\n",
    );
}

#[test]
fn callbacks_are_guarded_inside_compounds() {
    check(
        r#"act ask:
    our get: () -> int
my local p = catch (p.0 ()):
    ask::get(), k -> 2
my read() = ask::get()
say: catch (local (read, 0)):
    ask::get(), k -> 1"#,
        "1\n",
    );
    check(
        r#"act ask:
    our get: () -> int
my local p = catch (p.run ()):
    ask::get(), k -> 2
my read() = ask::get()
say: catch (local {run:read,}):
    ask::get(), k -> 1"#,
        "1\n",
    );
    check(
        r#"act ask:
    our get: () -> int
enum task = defer (() -> [ask] int)
my local p = case p:
    task::defer f -> catch f():
        ask::get(), k -> 2
my read() = ask::get()
say: catch (local (task::defer read)):
    ask::get(), k -> 1"#,
        "2\n",
    );
}

#[test]
fn a_declined_arm_remains_in_the_outer_continuation() {
    examples(&["playground/record-choice"]);
    let t = check(
        r#"act ask:
    our choose: bool -> int
my work() = ask::choose false * 10 + ask::choose true
my outer (x: [ask] int) = catch x:
    ask::choose b, k -> outer(k 4) + outer(k 5)
say: outer: catch work():
    ask::choose true, k -> k 3"#,
        "96\n",
    );
    assert_eq!(t.forwarded, 1);
    check(
        r#"act ask:
    our get: int -> int
my outer (x: [ask] int) = catch x:
    ask::get n, k -> outer(k 10) + outer(k 20)
say: outer: catch (ask::get 1 + ask::get 2):
    ask::get x, k if x == 2 -> k 4
    ask::get x, k if x == 3 -> k 5"#,
        "38\n",
    );
    check(
        r#"act ask:
    our get: int -> int
say: catch (ask::get 4):
    ask::get x, k if x < 3 -> k 1
    ask::get x, k -> k 10
    v -> v*100"#,
        "10\n",
    );
}

#[test]
fn library_definitions_use_the_same_control_instructions() {
    examples(&[
        "05_undet_all",
        "06_undet_once",
        "07_junction",
        "playground/nondet-queue",
        "playground/junction",
        "effect-hygiene/02_local_sub_handler",
    ]);
    check(
        r#"say:once: {my a=each [1,2]; my b=each [3,4]; say (a,b); guard (a+b > 4); (a,b)}"#,
        "(1, 3)\n(2, 3)\njust (2, 3)\n",
    );
    check(
        r#"act decide:
    our fork: () -> bool
    our fail: () -> never
my first(x: [decide] _) = explore(x, []) with:
    our explore(job: [decide] _, pending) = catch job:
        decide::fork(), step -> explore(step false, pending + [step])
        decide::fail(), _ -> case pending:
            [] -> opt::nil
            [go, ..others] -> explore(go true, others)
        v -> opt::just v
say:first: if decide::fork() { 12 } else {say 3; decide::fail()}"#,
        "3\njust 12\n",
    );
}

#[test]
fn a_suspended_frontier_belongs_to_each_foreign_shot() {
    let src = r#"act ask:
    our send: () -> int
my total(x: [ask] _) = catch x:
    ask::send(), k -> total(k 10)*100 + total(k 20)
    v -> case v: nil -> 0, just a -> a
say:total: once:
    if nondet::branch() {my x=ask::send(); guard (x > 10); x} else {2}"#;
    check(src, "220\n");
    check(&src.replace("x > 10", "x > 30"), "202\n");
}

#[test]
fn repeated_delimiters_do_not_retain_the_previous_action() {
    let lib = Prelude::standard().unwrap();
    let measure = |src: &str, expected: &[u8]| {
        let (script, program) = lib.compile_cps_at(src.into(), None).unwrap();
        let mut out = Vec::new();
        script.run_with_host(&mut out, 8, Host::Preview).unwrap();
        assert_eq!(out, expected);
        let (actual, t) = program.observe(8).unwrap();
        assert_eq!(actual, out);
        assert_eq!(program.run(8).unwrap(), actual);
        assert!(t.resumes >= 10_000 && t.tail_resumes == t.resumes);
        // Bounds independent of the number of requests.
        assert!(t.max_returns < 16 && t.max_registers < 64 && t.max_marks < 32);
        assert!(t.saved_registers <= 16 * t.captures);
        t
    };
    measure(
        include_str!("../../../tools/continuations/cps/workloads/reenter.yu"),
        b"10000\n",
    );
    let search = measure(
        include_str!("../../../tools/continuations/cps/workloads/search.yu"),
        b"just 10001\n",
    );
    assert_eq!((search.captures, search.resumes), (10_001, 20_001));
    assert_eq!((search.consumed, search.recycled), (10_000, 10_000));
    assert_eq!(search.forked, search.captures);
    assert_eq!(search.forced_resumes, 10_000);
    assert!(search.restored_registers < search.saved_registers);
    let t = measure(
        include_str!("../../../tools/continuations/cps/workloads/pending.yu"),
        b"just 7\n",
    );
    assert_eq!(t.forked, t.resumes);
    assert_eq!((t.restored_registers, t.forced_resumes), (0, 0));
    assert_eq!((t.consumed, t.recycled), (0, 0));
    assert_eq!(t.copied_items, 0);
    assert!(t.reused_lists > 0);
}

#[test]
fn escaped_shot_and_recursive_list_workloads() {
    let t = check(
        include_str!("../../../tools/continuations/cps/workloads/mshot.yu"),
        "50105000\n",
    );
    assert_eq!((t.captures, t.resumes), (1, 10_000));
    assert_eq!((t.consumed, t.recycled), (0, 0));
    check(
        include_str!("../../../tools/continuations/cps/workloads/lists.yu"),
        "500500\n",
    );
}

#[test]
fn list_tails_release_dead_elements_and_preserve_live_readers() {
    let t = check(
        r#"act ask:
    our get: () -> int
my relay xs = case xs:
    [k, .._] -> k 10 + k 20
    [] -> 0
my collect (x: [ask] _) = catch x:
    ask::get(), k -> relay [k]
    v -> v
say: collect (ask::get()+1)"#,
        "32\n",
    );
    assert_eq!((t.captures, t.resumes), (1, 2));
    check(
        r#"my tail xs = case xs:
    [_, ..rest] -> rest
    [] -> xs
my zs = tail [10]
say: (zs, zs == [], zs + [2], [3] + zs, zs.map (\x -> x+1), tail zs)"#,
        "([], true, [2], [3], [], [])\n",
    );
    check(
        r#"say: once:
    my x = each 1..10
    my y = each 20..30
    guard: x + y > 24
    (x,y)"#,
        "just (5, 20)\n",
    );
}

#[test]
fn columns_respect_sequential_dependencies_and_effects() {
    for (src, out) in [
        (
            include_str!("../../../tools/continuations/cps/workloads/fmap.yu"),
            "333383335000\n",
        ),
        (
            include_str!("../../../tools/continuations/cps/workloads/loop.yu"),
            "50005000\n",
        ),
        (
            r#"my mul x = 2*x - 3
my add a x = a + mul x
say: [..1..1000].fold 0 add"#,
            "998000\n",
        ),
        (
            r#"my step a x = x-a
say: [..0..512].fold 10 step"#,
            "246\n",
        ),
    ] {
        assert!(check(src, out).batch_elements > 0);
    }
    check(
        r#"my f x = x*2
my $xs = [..1..5].map f
my saved = $xs
&xs[1] = 17
say saved
say $xs"#,
        "[2, 4, 6, 8, 10]\n[2, 17, 6, 8, 10]\n",
    );
    assert_eq!(
        check(
            r#"my $s = 0
for i in 1..3:
    say i
    &s = $s+i
say $s"#,
            "1\n2\n3\n6\n"
        )
        .batch_elements,
        0
    );
    check(
        r#"my $a=0
my $b=1
for i in 1..9:
    &a = $a+$b
    &b = $b + 1
say ($a,$b)"#,
        "(45, 10)\n",
    );
    check(
        r#"my plus x y = x+y
say: [1.0,2.0,3.0].fold 0.5 plus"#,
        "6.5\n",
    );
}

#[test]
fn overflow_continues_after_the_completed_prefix() {
    let lib = Prelude::standard().unwrap();
    for src in [
        r#"my sq x = x*x
my ys = [..3037000199..3037000507].map sq
say ys[0]
say ys[256]
say ys[300]
say ys[301]
say ys[308]"#,
        r#"my add a b = a+b
say: [..1..321].fold 9223372036854742300 add"#,
        r#"my $s = 9223372036854742300
for i in 1..321:
    &s = $s+i
say $s"#,
    ] {
        let t = diff(lib, src, None, None);
        assert!(t.batch_elements > 0 && t.batch_fallbacks > 0);
    }
}

#[test]
fn linear_transfer_commits_arguments_together_and_refreshes_evidence() {
    let t = check(
        r#"act step:
    our next: () -> int
my run (action: [step] _) a b = catch action:
    step::next(), k -> run (k (a-b)) b (a+1)
    v -> v+a*b
say: run (step::next()+step::next()+step::next()) 2 10"#,
        "35\n",
    );
    assert_eq!(t.in_place, 3);
    assert_eq!(t.captures, 0);
    assert!(t.chosen.windows(2).all(|pair| pair[0].2 != pair[1].2));
    let t = check(
        r#"act step:
    our next: () -> int
act ask:
    our load: () -> int
my run (action: [step] _) s = catch action:
    step::next(), k -> run (k s) (s+1)
    v -> v+s
say: catch (run (step::next()+ask::load()+step::next()) 1):
    ask::load(), k -> k 10 + k 20"#,
        "42\n",
    );
    assert!(t.in_place > 0 && t.captures > 0);
}

#[test]
fn a_retained_branch_can_rebind_the_same_request_twice() {
    let t = check(
        r#"act flip:
    our coin: () -> bool
    our ask: () -> int
    our back: () -> never
our jobs (x:[flip] _) = loop(x, []) with:
    our loop(action: [flip] _, queue) = catch action:
        flip::coin(), k -> loop(k true, queue + [k])
        flip::ask(), _ -> case queue:
            [] -> 7
            [_, ..rest] -> 9
        flip::back(), _ -> case queue:
            [] -> 0
            [next_shot, ..rest] -> loop(next_shot false, rest) + loop(next_shot false, queue)
        n -> n
say: jobs:
    if flip::coin(): flip::back()
    else: flip::ask()"#,
        "16\n",
    );
    assert_eq!((t.forked, t.captures, t.resumes), (1, 1, 3));
    // Both ask requests use fresh installations. Neither sees the
    // handler that performed the original fork.
    assert_eq!(t.chosen[2].0, t.chosen[3].0);
    assert_ne!(t.chosen[2].2, t.chosen[3].2);
    assert_ne!(t.chosen[0].2, t.chosen[2].2);
}

#[test]
fn a_retained_branch_has_its_own_local_cell() {
    let t = check(
        r#"say: once:
    my $x = 3
    if nondet::branch():
        &x = 11
        nondet::reject()
    else: $x"#,
        "just 3\n",
    );
    assert_eq!((t.forked, t.resumes), (1, 2));
}

#[test]
fn intervening_effects_still_run_at_their_source_position() {
    let t = check(
        r#"act step:
    our next: () -> int
my run (action: [step] _) s = catch action:
    step::next(), k -> {say s; run (k s) (s+1)}
    v -> v
say: run (step::next() + step::next()) 2"#,
        "2\n3\n5\n",
    );
    assert_eq!(t.in_place, 0);
    let t = check(
        r#"act step:
    our next: () -> int
act ask:
    our load: () -> int
my run (action: [step] _) s = catch action:
    step::next(), k -> run (k (ask::load())) (s+1)
    v -> v+s
say: catch (run (step::next()) 1):
    ask::load(), k -> k 10 + k 20"#,
        "34\n",
    );
    assert_eq!(t.in_place, 0);
}

#[path = "cps_runtime/surface.rs"]
mod surface;

#[test]
fn a_repeated_action_still_owns_its_resumption() {
    let t = check(
        r#"act ask:
    our get: () -> int
my twice (a: [ask] _) = a + a
my wrap (x:[ask] _) = catch x:
    ask::get(), k -> twice (k 9)
say: wrap (ask::get() + 1)"#,
        "20\n",
    );
    assert_eq!((t.captures, t.resumes), (1, 2));
    assert_eq!((t.delayed_resumes, t.forced_resumes), (1, 0));
}

#[test]
fn only_effect_free_replies_can_bypass_the_forcing_frame() {
    let t = check(
        r#"act ask:
    our get: () -> int
my both (a: [ask] _) = catch a:
    ask::get(), k -> both (k ({say "later"; 2})) + both (k 3)
say: both (ask::get() + 1)"#,
        "later\n7\n",
    );
    assert_eq!((t.resumes, t.forced_resumes), (2, 1));
    let t = check(
        r#"act ask:
    our get: () -> int
my $v = 1
my rec (a:[ask] _) = catch a:
    ask::get(), k -> {&v = $v+1; rec (k $v) + rec (k 3)}
say: rec (ask::get()+10)"#,
        "25\n",
    );
    assert_eq!((t.resumes, t.forced_resumes), (2, 1));
}

#[path = "cps_runtime/members.rs"]
mod members;

#[path = "cps_runtime/dense.rs"]
mod dense;

#[path = "cps_runtime/standard.rs"]
mod standard;

#[path = "cps_runtime/regular.rs"]
mod regular;

#[path = "cps_runtime/patterns.rs"]
mod patterns;

#[path = "cps_runtime/constructors.rs"]
mod constructors;

#[path = "cps_runtime/callbacks.rs"]
mod callbacks;

#[path = "cps_runtime/errors.rs"]
mod errors;

#[path = "cps_runtime/control.rs"]
mod control;

#[path = "cps_runtime/numeric_callbacks.rs"]
mod numeric_callbacks;

#[path = "cps_runtime/columns.rs"]
mod columns;
#[path = "cps_runtime/exact_columns.rs"]
mod exact_columns;
#[path = "cps_runtime/grouped.rs"]
mod grouped;

#[path = "cps_runtime/rectangular.rs"]
mod rectangular;

#[path = "cps_runtime/bounds.rs"]
mod bounds;

#[path = "cps_runtime/local_loops.rs"]
mod local_loops;

#[path = "cps_runtime/ordinary_predicates.rs"]
mod ordinary_predicates;

#[path = "cps_runtime/range_updates.rs"]
mod range_updates;

#[path = "cps_runtime/direct.rs"]
mod direct;

#[path = "cps_runtime/depth.rs"]
mod depth;

#[path = "cps_runtime/references.rs"]
mod references;

#[path = "cps_runtime/fields.rs"]
mod fields;

#[path = "cps_runtime/literal_rows.rs"]
mod literal_rows;
#[path = "cps_runtime/ssa.rs"]
mod ssa;
#[test]
fn self_role_arguments_keep_the_same_binding_on_both_machines() {
    let fixture = include_str!("fixtures/self-role-argument.yu");
    check(fixture, "10\n12\n");
    use yu_core::effect::nominal::syntax::{Cause, script::cps::Error};
    let prelude = Prelude::standard().unwrap();
    for formal in ["true", "(false)", "nil"] {
        let bad = fixture.replace("((u))", formal).replace("x+u", "42");
        let Err(Error::Script(issue)) = prelude.compile_cps_program_at(bad.clone().into(), None)
        else {
            panic!("accepted {bad}");
        };
        assert_eq!(
            issue.cause,
            Cause::Unsupported(yu_syntax::SyntaxKind::IdentifierPattern),
            "{bad}"
        );
    }
}

#[test]
fn record_formal_presence_is_checked_before_cps_translation() {
    use yu_core::effect::nominal::syntax::{Cause, script::cps::Error};
    let library = Prelude::standard().unwrap();
    check(
        include_str!("fixtures/optional-record-formals.yu"),
        "0\n7\n1\n2\n3\n8\n4\n9\n",
    );
    check(
        include_str!("fixtures/nested-record-formals.yu"),
        "80\n7\n83\n9\n82\n83\n(6, 84)\n",
    );
    for source in [
        "pub f ({a=0}: {a:int})=a",
        "pub f ({a=0}: {a:int})=a\nsay: f {a:3,}",
        r"pub f = \({a=0}: {a:int}) -> a",
        "pub f ({parent:{a=0}}: {parent:{a:int}})=a",
        r"pub f = \(({a=0}, n): ({a:int},int)) -> a",
        "pub f (({a=0}: {a:int}), n)=a\nsay: f ({a:3,},1)",
    ] {
        let issue = library.compile_script(source.into()).err().expect(source);
        assert_eq!(issue.cause, Cause::InconsistentTypes, "{source}");
        assert_eq!(&source[issue.range.clone()], "a=0", "{source}");
        let Err(Error::Script(cps)) = library.compile_cps_program_at(source.into(), None) else {
            panic!("expected a source diagnostic for {source}");
        };
        assert_eq!(cps.cause, issue.cause, "{source}");
        assert_eq!(cps.range, issue.range, "{source}");
    }
}

#[test]
fn nominal_payload_name_errors_precede_cps_dispatch() {
    use yu_core::effect::nominal::syntax::{Cause, script::cps::Error};
    check(
        include_str!("fixtures/nominal-payload-binding-paths.yu"),
        "7\n8\n7\n8\n0\n9\n",
    );
    let lib = Prelude::standard().unwrap();
    for src in [
        "pub f (x:opt int) = case x: _ -> 0, opt::just (a | b) -> 1",
        "say: case (just 2): _ -> 0, opt::just (a as a) -> 1",
    ] {
        let ordinary = lib.compile_script(src.into()).err().expect(src);
        let Err(Error::Script(cps)) = lib.compile_cps_program_at(src.into(), None) else {
            panic!("expected source error for {src}");
        };
        assert!(
            matches!(
                ordinary.cause,
                Cause::AlternativeBindings | Cause::Duplicate(_)
            ),
            "{src}"
        );
        assert_eq!(ordinary.cause, cps.cause, "{src}");
        assert_eq!(ordinary.range, cps.range, "{src}");
    }
}

#[test]
fn recipe_sequence_methods() {
    check(
        r#"my xs = [3, 1, 3, 4]
say xs.len
say xs.reverse
say xs.enumerate
say: xs.zip ["a", "b"]
say: [1].zip [true, false]
say: xs.filter: \x -> x > 2
say: (2..<6).filter: \x -> x < 4
say: [].len"#,
        "4\n[4, 3, 1, 3]\n[(0, 3), (1, 1), (2, 3), (3, 4)]\n[(3, a), (1, b)]\n[(1, true)]\n[3, 3, 4]\n[2, 3]\n0\n",
    );
}

#[test]
fn list_search_stops_at_the_first_match() {
    check(
        r#"my xs = [3, 6, 4, 6]
my $seen = []
my keep x =
    &seen = $seen + [x]
    x > 3
say: xs.find keep
say $seen
&seen = []
say: xs.find_index keep
say $seen
say: xs.find_index: \x -> x == 3
say: xs.find: \x -> x > 6
my empty: list int = []
say: empty.find keep
say: empty.find_index keep
say $seen
say: case "aab".find "b":
    just _ -> true
    nil -> false"#,
        "just 6\n[3, 6]\njust 1\n[3, 6]\njust 0\nnil\nnil\nnil\n[3, 6]\ntrue\n",
    );
}

#[test]
fn fold_search_stops_on_unbounded_ranges_and_returns_records() {
    check(
        r#"say: (4..).find: \n -> n > 10
say: (4..).find_index: \n -> n > 10
my items = [{id:2, name:"a"}, {id:3, name:"b"}]
say: case items.find(\item -> item.id == 3):
    just item -> item.name
    nil -> "none""#,
        "just 11\njust 7\nb\n",
    );
}

#[test]
fn fold_search_and_sum_follow_repeated_custom_projections() {
    check(
        r#"struct duo 'a {left:'a, right:'a} with:
    impl Fold:
        type item = 'a
        our p.fold z f = f(f(f z p.right) p.left) p.right
my values = duo {left:5, right:8}
say: values.find: \x -> x > 0
say: values.find_index: \x -> x == 5
my rows = duo {left:[5,6], right:[8]}
say rows.sum"#,
        "just 8\njust 1\n[8, 5, 6, 8]\n",
    );
}

#[test]
fn fold_list_sum_concatenates_one_level_in_order() {
    check(
        r#"use std::control::nondet::*
my xs = [2, 0, 1, 2]
my f n = if n == 0: [] else: [n, n * 10]
say: xs.map(f).sum
say: f(each xs).each.list
say: [[[1]], [], [[2], [3]]].sum
say: [[], []].sum
say: [].sum"#,
        "[2, 20, 1, 10, 2, 20]\n[2, 20, 1, 10, 2, 20]\n[[1], [2], [3]]\n[]\n[]\n",
    );
}

#[test]
fn recipe_prefix_and_char() {
    check(
        r#"my xs = [1,2,3,4]
my n = 1
say xs[..<n + 1]
say xs[..2]
say xs[..99]
say xs[..<(-1)]
my s = "が👩‍🚀湯"
say s[..1]
say s[..<1]
say s[..<0].len
say s[0]
say s[1].to_string
my at s i = s[i]
say: (at "yuami" 1).to_string"#,
        "[1, 2]\n[1, 2, 3]\n[1, 2, 3, 4]\n[]\nが👩‍🚀\nが\n0\nが\n👩‍🚀\nu\n",
    );
}

#[test]
fn recipe_positions_and_masks() {
    check(
        r#"my xs = [2, 4, 7]
say xs[[2,0,2]]
say xs[[]]
say xs[[true,false,true]]
my mask = xs.map: \x -> x > 2
say xs[mask]
say [[1,2],[3,4]][[1,0]]
say xs[[[2,1],[0,1]][0]]
say ["a","b"][[false,false]]"#,
        "[7, 2, 7]\n[]\n[2, 7]\n[4, 7]\n[[3, 4], [1, 2]]\n[7, 4]\n[]\n",
    );
}

#[test]
fn recipe_index_errors() {
    let lib = Prelude::standard().unwrap();
    for (src, message) in [
        (r#"say "a"[1].to_string"#, "string range out of bounds"),
        (r#"say "a"[-1].to_string"#, "string range out of bounds"),
        ("say [4,5][[1,-1]]", "stats: row index out of bounds"),
        ("say [4,5][[2]]", "stats: row index out of bounds"),
        ("say [4,5][[true]]", "stats: unequal column lengths"),
        (
            "my keep: list bool = []\nsay [4,5][keep]",
            "stats: unequal column lengths",
        ),
        (
            "my at xs i = xs[i]\nmy keep: list bool = []\nsay: at [4,5] []\nsay: at [4,5] keep",
            "stats: unequal column lengths",
        ),
    ] {
        let (script, p) = lib.compile_cps_at(src.into(), None).unwrap();
        assert!(
            script
                .run_with_host(&mut Vec::new(), 65536, Host::Preview)
                .is_err(),
            "{src}"
        );
        assert_eq!(
            p.run(65_536),
            Err(RuntimeError::Abort(message.into())),
            "{src}"
        );
    }
}

#[test]
fn recipe_multiple_uses_of_index() {
    check(
        "my at xs i = xs[i]\nsay: at [1,2,3] [true,false,true]\nsay: at [1,2,3] [1,0]\nsay: at [7,8] 0\nsay: at \"yuami\" 1",
        "[1, 3]\n[2, 1]\n7\nu\n",
    );
}

#[test]
fn recipe_reading_the_index_list_before_the_outer_read() {
    check(
        r#"my p = [1,0,2]
say p[p[..1]]
say p[p[..<0]]
say p[p[p[[1,0]]]]
say p[p[0]]"#,
        "[0, 1]\n[]\n[0, 1]\n0\n",
    );
}
