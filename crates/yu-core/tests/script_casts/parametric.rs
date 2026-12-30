//! ParametricCasts. Each rule is checked before any query.
use super::*;

const BOX: &str = "struct box 'a {value:'a}";
const UNBOX: &str = "cast(x: box 'a): 'a = x.value";
const PAIR: &str = "struct pair 'a 'b {first:'a, second:'b}";
const SAME: &str = "cast(x: pair 'a 'a): 'a = x.first";

fn reject(src: &str, cause: Cause) {
    let err = Prelude::standard()
        .unwrap()
        .inspect_script(src.into())
        .err()
        .unwrap_or_else(|| panic!("accepted {src}"));
    assert_eq!(err.cause, cause, "{src}");
}

#[test]
fn abstract_bodies_are_pure_and_uniform_and_target_occurrences_are_bounded() {
    check(&format!("{UNBOX}\n{BOX}"), &[], &[]);
    for rule in [
        "cast(x: 'a): box 'a = box {value:x}",
        "cast(x: pair 'a 'b): pair 'a 'a = pair {first:x.first, second:x.first}",
        "cast(x: pair 'a 'b): 'z = x.first",
        "cast(x: pair 'a 'b): 'a = x.second",
        "cast(x: box 'a): 'a = 1",
        "cast(x: box 'a): 'a = x",
        "cast(x: box 'a): 'a = {say 1; x.value}",
    ] {
        reject(&format!("{BOX}\n{PAIR}\n{rule}"), Cause::InconsistentTypes);
    }
}

#[test]
fn simultaneous_direct_overlap_is_rejected_even_without_a_use() {
    let inner = "cast(x: box int): int = x.value";
    for rule in [
        inner.to_owned(),
        UNBOX.replace("'a", "'b"),
        "type packed 't = box 't\ncast(x: packed int): int = x.value".into(),
    ] {
        for pair in [format!("{rule}\n{UNBOX}"), format!("{UNBOX}\n{rule}")] {
            reject(&format!("{BOX}\n{pair}"), Cause::InvalidConstruction);
        }
    }
    reject(
        &format!("{PAIR}\n{SAME}\ncast(x: pair int 'a): int = x.first"),
        Cause::InvalidConstruction,
    );
    // Repeated variables must agree. The last case would need t = list t.
    for rules in [
        format!("{BOX}\n{UNBOX}\ncast(x: box int): str = \"x\""),
        format!("{PAIR}\n{SAME}\ncast(x: pair int str): int = x.first"),
        format!("{PAIR}\n{SAME}\ncast(x: pair 'a (list 'a)): 'a = x.first"),
    ] {
        check(&rules, &[], &[]);
    }
}

const CYCLE: &str = "struct packet 'a {inner:'a}
cast(x: box 'a): packet 'a = packet {inner:x.value}
cast(x: packet 'a): box 'a = box {value:x.inner}";

#[test]
fn use_ground_instances_on_both_sides_of_an_application() {
    let src = format!(
        r#"{BOX}
{UNBOX}
our identity (x:box str): str = x
my inc (x:int) = x+1
my f v = box {{value:v}}
my once:int = f 1
my twice:int = box {{value:box {{value:2}}}}
my still_box:box int = box {{value:box {{value:3}}}}
(once,twice,still_box.value,inc (f 3),identity (f "ok"))"#
    );
    check(
        &src,
        &[("identity", "box str -> str")],
        &[r#"(1, 2, 3, 4, "ok")"#],
    );
    reject(
        &format!("{BOX}\n{UNBOX}\nmy bad:int = box {{value:false}}"),
        Cause::InconsistentTypes,
    );
}

#[test]
fn direct_instances_win_and_cycles_do_not_hide_success_or_failure() {
    let src = format!("{BOX}\n{CYCLE}");
    check(
        &format!("{src}\nmy y:packet int = box {{value:3}}\ny.inner"),
        &[],
        &["3"],
    );
    reject(
        &format!("{src}\nmy y:str = box {{value:3}}"),
        Cause::InconsistentTypes,
    );
    let chain = format!("{src}\ncast(x: packet 'a): 'a = x.inner");
    let query = "my y:int = box {value:44}\ny";
    check(&format!("{chain}\n{query}"), &[], &["44"]);
    for direct in [
        format!("{chain}\ncast(x: box int): int = 57"),
        format!("{BOX}\ncast(x: box int): int = 57\n{CYCLE}\ncast(x: packet 'a): 'a = x.inner"),
    ] {
        check(&format!("{direct}\n{query}"), &[], &["57"]);
    }
}

#[test]
fn fixed_rules_can_grow_and_have_no_arbitrary_chain_cutoff() {
    let mut src = String::new();
    for i in 0..=40 {
        src += &format!("struct item{i} {{value:int}}\n");
    }
    for i in 0..40 {
        let j = i + 1;
        src += &format!("cast(x: item{i}): item{j} = item{j} {{value:x.value+1}}\n");
    }
    src += "my n:item40 = item0 {value:2}\nn.value";
    check(&src, &[], &["42"]);
    check(
        &format!("{BOX}\ncast(x:int): box int = box {{value:x+1}}\nmy y:box int = 2\ny.value"),
        &[],
        &["3"],
    );
}

#[test]
fn check_the_entire_closed_source_even_in_an_unused_function() {
    let declarations = format!("{BOX}\n{UNBOX}\nmy take (n:int) = n");
    for arg in ["box bool", "box (box bool)"] {
        for body in ["x", "take x"] {
            reject(
                &format!("{declarations}\nour bad (x:{arg}): int = {body}"),
                Cause::InconsistentTypes,
            );
        }
    }
    check(
        &format!(
            "{declarations}\nmy good (x:box (box int)): int = x\ngood (box {{value:box {{value:3}}}})"
        ),
        &[],
        &["3"],
    );
}

#[test]
fn a_parameter_target_preserves_structural_and_union_boundaries() {
    let declarations = format!("{BOX}\n{UNBOX}\n{RULES}\nmy u = user_id {{raw:8}}");
    let pair = "my f b = if b: (u,0) else: (u,1)\nmy p:(int,int) = f false\np";
    check(&format!("{declarations}\n{pair}"), &[], &["(8, 1)"]);
    let branches =
        "my f b = if b: u else: box {value:7}\nmy a:int = f true\nmy b:int = f false\n(a,b)";
    check(&format!("{declarations}\n{branches}"), &[], &["(8, 7)"]);
    reject(
        &format!(
            "{declarations}\n{}",
            branches.replace("value:7", "value:false")
        ),
        Cause::InconsistentTypes,
    );
    for (target, value, expected) in [
        ("list int", "[1,2]", "[1, 2]"),
        ("(int,int)", "(3,4)", "(3, 4)"),
    ] {
        check(
            &format!("{declarations}\nmy x:{target} = box {{value:{value}}}\nx"),
            &[],
            &[expected],
        );
    }
}

#[test]
fn imported_instances_use_the_writers_scope() {
    let ids = "mod ids:
    our struct box 'a {value:'a}
    our cast(x:box 'a): 'a = x.value
    our f (x:box int): int = x";
    let body = "my v = box {value:7}\nmy q:int = v\n(q,f v)";
    let types = &[("ids::f", "ids::box int -> int")];
    check(
        &format!("{ids}\nuse ids::*\nuse ids::*\n{body}"),
        types,
        &["(7, 7)"],
    );
    let own = "cast(x:box int): int = 5";
    check(
        &format!("{ids}\nuse ids::{{box,f}}\n{own}\n{body}"),
        types,
        &["(5, 7)"],
    );
    reject(
        &format!("{ids}\nuse ids::{{box,f}}\n{body}"),
        Cause::InconsistentTypes,
    );
    let duplicate = format!("{ids}\nuse ids::*\n{own}");
    let err = Prelude::standard()
        .unwrap()
        .inspect_script(duplicate.into())
        .err()
        .unwrap();
    assert!(matches!(err.cause, Cause::Ambiguous(_)));
}

#[test]
fn inferred_record_field_casts_belong_to_the_caller() {
    let ids = "mod ids:
    our struct uid {raw:int}
    our cast(x:uid): int = x.raw
    my use_int(n:int) = n + 1
    our read p = (use_int p.x, p.x + 1)";
    let call = "my r = {x:uid {raw:7}, y:2}\n(read r, r.x.raw)";
    let prelude = Prelude::standard().unwrap();
    for (imports, expected) in [
        ("use ids::*", Some("((8, 8), 7)")),
        ("use ids::{uid,read}", None),
        (
            "use ids::{uid,read}\ncast(x:uid): int = 5",
            Some("((6, 6), 7)"),
        ),
    ] {
        let source = format!("{ids}\n{imports}\n{call}");
        let script = prelude.compile_script(source.clone().into());
        if let Some(expected) = expected {
            let script = script.unwrap_or_else(|e| panic!("{source}\n{e:?}"));
            assert_eq!(
                script.run(&mut Vec::new(), 200).unwrap(),
                [expected],
                "{source}"
            );
        } else {
            assert_eq!(
                script.err().expect(&source).cause,
                Cause::InconsistentTypes,
                "{source}"
            );
        }
    }
}

#[test]
fn a_returned_inferred_argument_uses_the_converted_field_type() {
    let declarations = "struct uid {raw:int}
struct R {x:int}
cast(x:uid): int=x.raw
my use_int(n:int)=n+1
my hold p=(use_int p.x,p.x+1,p)
my original={x:uid {raw:7},y:2}";
    let prelude = Prelude::standard().unwrap();
    for (body, expected) in [
        ("my q=hold original\n(q.2.x+2,original.x.raw)", "(9, 7)"),
        ("my q=hold {x:2,y:3}\nq.2.x+2", "4"),
        ("my q=hold {x:2,y:3}\nq.2.y", "3"),
        ("my q=hold original\n(q.2.x+2,q.2.y)", "(9, 2)"),
        (
            "my read p=(use_int p.a.x,p)\nmy q=read {a:original,z:3}\n(q.1.a.y,q.1.z)",
            "(2, 3)",
        ),
        (
            "my use_r(p:R)=p.x\nmy q=hold (R {x:7})\n(use_r q.2,q.2.x)",
            "(7, 7)",
        ),
        ("my q=hold (R {x:7})\nq.2", "R { x: 7 }"),
    ] {
        let source = format!("{declarations}\n{body}");
        let script = prelude
            .compile_script(source.clone().into())
            .unwrap_or_else(|e| panic!("{source}\n{e:?}"));
        assert_eq!(
            script.run(&mut Vec::new(), 200).unwrap(),
            [expected],
            "{source}"
        );
    }
    for body in [
        "my q=hold original\nmy use_r(p:R)=p.x\nuse_r q.2",
        "my q=hold original\nq.2.absent",
    ] {
        let source = format!("{declarations}\n{body}");
        assert_eq!(
            prelude.compile_script(source.into()).err().unwrap().cause,
            Cause::InconsistentTypes
        );
    }
}

#[test]
fn direct_conditional_records_enter_the_same_inferred_field_boundary() {
    let declarations = "struct uid {raw:int}
struct R {x:int,y:int}
cast(x:uid): int=x.raw
my use_int(n:int)=n+1
my u=uid {raw:7}
my g p=(use_int p.x,p.x+1)
my r={x:u,y:3}
my s={x:2,y:3}";
    let prelude = Prelude::standard().unwrap();
    for (body, expected) in [
        (
            "(g (if true: r else: s),g (if false: r else: s),r.x.raw)",
            Some("((8, 8), (3, 3), 7)"),
        ),
        ("g(if true: r else: s)", Some("(8, 8)")),
        ("g (if true: {x:u,y:3} else: {x:2,y:3})", Some("(8, 8)")),
        ("g (if true: r else: {x:2,z:3})", Some("(8, 8)")),
        (
            "my hold p=(use_int p.x,p.x+1,p)\nmy q=hold (if true: r else: s)\n(q.2.x+2,r.x.raw)",
            Some("(9, 7)"),
        ),
        (
            "my hold p=(use_int p.x,p.x+1,p)\nmy q=hold (if false: r else: s)\n(q.2.x+2,q.2.y)",
            Some("(4, 3)"),
        ),
        (
            "my hold p=(use_int p.x,p.x+1,p)\nmy q=hold (if true: r else: {x:2,z:3})\nq.2.y",
            None,
        ),
        ("g (if true: R {x:7,y:3} else: R {x:2,y:3})", Some("(8, 8)")),
        ("g (if true: r else: R {x:2,y:3})", None),
        ("g (if true: r else: {x:\"bad\",y:3})", None),
        ("g (if true: r else: {z:2,y:3})", None),
        ("{my $q=u; g (if true: r else: {x:&q,y:3})}", None),
    ] {
        let source = format!("{declarations}\n{body}");
        let script = prelude.compile_script(source.clone().into());
        if let Some(expected) = expected {
            let script = script.unwrap_or_else(|e| panic!("{source}\n{e:?}"));
            assert_eq!(
                script.run(&mut Vec::new(), 200).unwrap(),
                [expected],
                "{source}"
            );
        } else {
            assert_eq!(
                script.err().expect(&source).cause,
                Cause::InconsistentTypes,
                "{source}"
            );
        }
    }
}

#[test]
fn nested_record_reads_reopen_their_own_argument_boundaries() {
    let declarations = "struct uid {raw:int}
cast(x:uid): int = x.raw
my use_int(n:int)=n+1
my g p=(use_int p.a.x,p.a.x+1)
my r={a:{x:uid {raw:7},y:3},z:2}";
    let prelude = Prelude::standard().unwrap();
    for (body, expected) in [
        ("(g r,r.a.x.raw)", Some("((8, 8), 7)")),
        (
            "my h p=(use_int p.a.x,use_int p.b.y)\nh {a:r.a,b:{y:uid {raw:3},}}",
            Some("(8, 4)"),
        ),
        (
            "my h p=(use_int p.a.b.x,p.a.b.x+1)\nh {a:{b:r.a,},}",
            Some("(8, 8)"),
        ),
        ("struct P {x:uid}\ng {a:P {x:r.a.x},}", None),
        ("struct P {a:{x:uid}}\ng (P {a:{x:r.a.x,}})", None),
        (
            "struct P {x:int}\nmy h p=(use_int p.a.x,use_int p.b)\nh {a:P {x:7},b:uid {raw:3}}",
            Some("(8, 4)"),
        ),
        (
            "my f (x:list int)=x\nmy h p=f p.a.x\nmy xs:list uid=[r.a.x]\nh {a:{x:xs,},}",
            None,
        ),
        (
            "my f (x:ref _ int)=x.get()\nmy h p=f p.a.x\n{my $c=r.a.x; h {a:{x:&c,},}}",
            None,
        ),
    ] {
        let source = format!("{declarations}\n{body}");
        let script = prelude.compile_script(source.clone().into());
        if let Some(expected) = expected {
            let script = script.unwrap_or_else(|e| panic!("{source}\n{e:?}"));
            assert_eq!(
                script.run(&mut Vec::new(), 200).unwrap(),
                [expected],
                "{source}"
            );
        } else {
            assert_eq!(
                script.err().expect(&source).cause,
                Cause::InconsistentTypes,
                "{source}"
            );
        }
    }
}
