//! §§4.2 and 6.1. A variable head denotes the same constructor at
//! different arguments; each fresh opening may choose another one.
use super::*;
#[path = "type_constructors/alternatives.rs"]
mod alternatives;

fn output(source: &str) -> String {
    let mut bytes = Vec::new();
    compile(source).run(&mut bytes, 512).unwrap();
    String::from_utf8(bytes).unwrap()
}

fn reject(source: &str) -> yu_core::effect::nominal::syntax::Diagnostic {
    Prelude::standard()
        .unwrap()
        .compile_script(source.into())
        .err()
        .unwrap_or_else(|| panic!("accepted {source}"))
}

#[test]
fn higher_parameters_remain_visible_in_the_checked_interface() {
    check(
        "pub keep (x:'f 'a): 'f 'a = x",
        &[("keep", "'f 'a -> 'f 'a")],
    );
}

#[test]
fn identity_can_use_a_list_an_option_a_result_and_a_partially_applied_pair() {
    let source = r#"my keep (x:'f 'a): 'f 'a = x
struct pair 'a 'b {left:'a,right:'b}
say: keep [1]
say: keep (just true)
my a:result int str = ok 42
say: keep a
my p = keep (pair {left:"tag",right:42})
say p.left
say p.right"#;
    assert_eq!(output(source), "[1]\njust true\nok 42\ntag\n42\n");
}

#[test]
fn two_arguments_follow_the_order_in_each_application() {
    let source = r#"my pairwise (x:'p 'a 'b) (y:'p 'b 'a) = (x,y)
struct pair 'a 'b {left:'a,right:'b}
my (p,q) = pairwise (pair {left:1,right:"a"}) (pair {left:"b",right:2})
say p.left
say q.left"#;
    assert_eq!(output(source), "1\nb\n");
    reject(&source.replace("left:\"b\"", "left:true"));
    reject("my f (x:'p 'a 'b) = x\nsay: f [1]");
}

#[test]
fn constructor_fields_specialize_at_each_argument_in_declaration_order() {
    let source = r#"struct wrap 'f 'a {value:'f 'a}
struct pair 'a 'b {left:'a,right:'b}
my one:wrap list int = wrap {value:[1]}
my two:wrap (pair str) int = wrap {value:pair {left:"tag",right:1}}
say one.value
say two.value.left
struct both 'f 'a 'b {x:'f 'a, y:'f 'b}
my b:both list int str = both {x:[1],y:["hey"]}
say b.x
say b.y"#;
    assert_eq!(output(source), "[1]\ntag\n[1]\n[hey]\n");
    for bad in [
        source.replace("pair str", "pair int"),
        source.replace("wrap list int", "wrap list str"),
        source.replace("wrap list int", "wrap list"),
        source.replace("wrap list int", "wrap int int"),
        source.replace("y:[\"hey\"]", "y:just \"hey\""),
    ] {
        reject(&bad);
    }
}

#[test]
fn reject_inconsistent_prefixes_and_rigid_results_even_in_unused_bodies() {
    let src = r#"my match_heads (x:'f 'a) (y:'f 'b) = (x,y)
struct pair 'a 'b {left:'a,right:'b}
pub wrong () = match_heads (pair {left:1,right:2}) (pair {left:"tag",right:true})
say 7"#;
    reject(src);
    for source in [
        "my two (x:'f 'a) (y:'f 'b) = (x,y)\npub wrong () = two [1] (just true)\nsay 7",
        "my bad (x:'f 'a): 'f 'a = [1]\nsay 7",
        "my bad (x:'f 'a): 'f 'b = x\nsay 7",
        "my bad (x:'f 'a): 'a = x\nsay 7",
        "my two (x:'f 'a) (y:'f 'a) = (x,y)\nsay: two [1] [true]",
        "my two (x:'f int) (y:'f int) = (x,y)\nmy one = two [1]\nsay: one (just 1)",
        "struct wrap 'f 'a {value:'f 'a}\npub wrong () =\n    my w:wrap list int = wrap {value:[true]}\n    w\nsay 1",
    ] {
        reject(source);
    }
}

#[test]
fn finite_kinds_and_first_sites_are_checked_without_a_call() {
    for source in [
        "my bad (x:'f 'f) = 7\nsay 1",
        "my bad (x:'f) (y:'f int) = 7\nsay 1",
        "my bad (x:'f 'a) (y:['f] 'a) = x\nsay 1",
        "my bad (x:'f 'a) (y:'f int str) = x\nsay 1",
    ] {
        let diag = reject(source);
        let Cause::InconsistentKinds { first, .. } = diag.cause else {
            panic!("{diag:?}")
        };
        assert!(source[first].contains("'f"), "{source}");
        assert!(!source[diag.range].is_empty());
    }
}

#[test]
fn structure_field_kind_scopes_distinguish_formals_and_local_quantifiers() {
    for source in [
        "struct bad 'e {v:'e,run:()->['e] int}",
        "struct bad 'e {run:()->['e] int,v:'e}",
        "struct bad {v:('e -> ['e] int)}",
        "struct bad 'e ('e, ()->['e] int)",
        "struct bad 'e {v:list 'e,run:()->['e] int}",
        "struct bad 'e {v:result 'e int,run:()->['e] int}",
        "struct bad 'e {v:ref 'e int,w:'e}",
        "struct bad 'e {call:ref 'e int -> 'e}",
        "struct bad 'f 'e {v:'f int,w:'e,run:()->['e] int}",
    ] {
        let source = format!("{source}\nsay 3");
        let diag = reject(&source);
        let Cause::InconsistentKinds { first, .. } = diag.cause else {
            panic!("{source}: {diag:?}")
        };
        assert!(source[first].contains("'e"), "{source}");
        assert!(!source[diag.range].is_empty(), "{source}");
    }
    for source in [
        "struct good {v:'e -> 'e,run:()->['e] int}",
        "struct good 'f {v:'f int,a:'e -> 'e,run:()->['e] int}",
        "struct good 'f {v:'f int,a:'r -> 'r,b:'r int -> 'r int}",
        "struct good 'e {a:'e,b:'e}",
        "struct good 'e {a:()->['e] int,b:()->['e] int}",
        "struct good 'e {r:ref 'e int,run:()->['e] int}",
        "struct good 'e {call:ref 'e int -> ['e] int}",
        "struct ref 'a 'b {first:'a,second:'b}\nstruct good 'e {r:ref 'e int,v:'e}",
        "struct list 'e {run:()->['e] int}\nstruct good 'e {v:list 'e,run:()->['e] int}",
    ] {
        assert_eq!(output(&format!("{source}\nsay 3")), "3\n", "{source}");
    }
}

#[test]
fn aliases_and_wrappers_preserve_constraints_before_specialization() {
    let src = r#"my two (x:'f 'a) (y:'f 'a) = x
my f x y = two x y
my skip () = f [1] [2]
say: skip ()"#;
    assert_eq!(output(src), "[1]\n");
    let unused = src.replace("say: skip ()", "say 7");
    for invalid in [
        unused.replace("[2]", "(just 1)"),
        unused.replace("[2]", "[true]"),
        unused.replace("f [1] [2]", "two [1] (just 2)"),
        unused
            .replace("my f x y = two x y", "my f = two")
            .replace("[2]", "(just 2)"),
        "my f (x:'f 'a) = x\nmy export x = f x\nmy skip () = export 1\nsay 7".into(),
        "my f (x:'f 'a): 'f 'a = x\nmy alias = f\nmy skip () = alias 1\nsay 7".into(),
        "my f (x:'f 'a): int = x\nsay 1".into(),
        "my f (x:'f 'a) = x.left\nsay 1".into(),
        "my f (x:'f 'a) (y:'a) = y\nmy skip () = f [1] true\nsay 7".into(),
    ] {
        reject(&invalid);
    }
    assert_eq!(
        output("my keep (x:'f 'a) = x\nmy nested y = keep y\nsay: nested [1]"),
        "[1]\n"
    );
    assert_eq!(
        output("my keep (x:'f 'a) = x\nenum other 'x = alone 'x\nsay: keep (other::alone 1)"),
        "alone 1\n"
    );
}

#[test]
fn type_aliases_expand_at_saturation_with_the_written_argument_order() {
    let source = r#"type nested 'x = seq (seq 'x)
type seq 'v = list 'v
type swapped 'e 'v = result 'v 'e
type tagged 'v = pair str 'v
type on 'f 'a = 'f 'a
struct pair 'x 'y {x:'x,y:'y}
my keep (x:seq 'a):seq 'a = x
my f (x:on 'f 'a): 'f 'a = x
my a:nested int = [[1],[2]]
my b:swapped str int = err "x"
my c:tagged int = pair {x:"s",y:42}
say: keep [true]
say: keep [1]
say a
say b
say c.y
say: f (just 3)
say: f [1]"#;
    assert_eq!(
        output(source),
        "[true]\n[1]\n[[1], [2]]\nerr \"x\"\n42\njust 3\n[1]\n"
    );
    for bad in [
        source.replace("= x\nmy f", "= [true]\nmy f"),
        source.replace("seq (seq 'x)", "seq (seq bool)"),
        source.replace("swapped str int", "swapped int str"),
        source.replace("tagged int", "tagged bool"),
        source.replace("on 'f 'a): 'f 'a", "on 'f 'a): 'f 'b"),
    ] {
        reject(&bad);
    }
}

#[test]
fn unused_aliases_have_checked_kinds_and_bounded_expansion() {
    for source in [
        "type seq 'a = list 'a\nmy bad:seq = [1]",
        "type seq 'a = list 'a\ntype missing = seq",
        "type seq 'a = list 'a\nstruct wrap 'f 'a {value:'f 'a}\nmy x:wrap seq int = wrap {value:[1]}",
        "type seq 'a = list 'a\nmy wrong (x:seq int) = x\npub dead () = wrong [true]",
        "type seq 'a = list 'a\nmy keep (x:seq 'a):seq 'a = [true]",
        "my keep (x:list 'a):list 'a = [true]",
        "my keep (x:opt 'a):opt 'a = just 1",
        "type nested 'f 'a = 'f 'a\nmy x:nested int int = 7",
        "type a 'x = b 'x\ntype b 'y = a 'y",
        "type a 'x = list 'y",
        "type a 'x = no_such 'x",
        "type a 'x = list",
        "type a 'x = list 'x 'x",
        "type a 'x = 'x 'x",
        "type a 'x 'x = int",
        "type first 'a 'b = 'a\nmy bad:first int list = 5",
    ] {
        reject(&format!("{source}\nsay 7"));
    }
    let mut growing = String::from("type a0 'x = ('x,'x)\n");
    for i in 0..20 {
        growing.push_str(&format!("type a{} 'x = (a{i} 'x,a{i} 'x)\n", i + 1));
    }
    growing.push_str("say 7");
    reject(&growing);
}

#[test]
fn applied_alias_in_an_impl_has_the_same_key_as_its_expansion() {
    let src = r#"type tag 'v = pair str 'v
struct pair 'a 'b {left:'a,right:'b}
role New 'r:
    our make: int -> 'r
impl New (tag int):
    our make x = pair {left:"yes",right:x}
my x:pair str int = New::make 42
say x.right"#;
    assert_eq!(output(src), "42\n");
    assert_eq!(output(&src.replace("x:pair str int", "x:tag int")), "42\n");
    reject(&src.replace("x:pair str int", "x:tag str"));
}

#[test]
fn aliases_share_the_leaf_with_data_fields_and_other_constructor_arguments() {
    let src = r#"type seq 'a = list 'a
struct bag 'b {data:seq 'b}
my got:bag int = bag {data:[1]}
say got.data"#;
    assert_eq!(output(src), "[1]\n");
    reject(&src.replace("[1]", "[true]"));

    let src = r#"type foo 'a = list 'a
my g (x:'f 'a) (y:foo 'a): 'f 'a = x
my skip () = g (just 1) [2]
say 1"#;
    assert_eq!(output(src), "1\n");
    reject(&src.replace("[2]", "[false]"));
}

#[test]
fn written_ordinary_signatures_cannot_share_a_type_and_row_variable() {
    for (header, earlier, later) in [
        ("our f(x:'e,y:()->['e] int)=7", "Type", "Row"),
        ("our f(y:()->['e] int,x:'e)=7", "Row", "Type"),
        ("our f(x:('e,()->['e] int))=7", "Type", "Row"),
        ("our f((x:'e,y:()->['e] int))=7", "Type", "Row"),
        ("our f(x:{a:'e,b:()->['e] int})=7", "Type", "Row"),
        ("our f(x:['e] 'e)=7", "Row", "Type"),
        ("our f(x:'e):['e] int=7", "Type", "Row"),
        ("our f(x:'e) y: ['e] int=7", "Type", "Row"),
        ("our f(r:ref 'e int,v:'e)=3", "Row", "Type"),
        ("our f(v:'e,r:ref 'e int)=3", "Type", "Row"),
        ("our f(r:ref _ 'e,v:()->['e] int)=3", "Type", "Row"),
        ("our f(r:ref 'e 'e)=3", "Row", "Type"),
        ("our f(r:ref 'e int -> 'e)=3", "Row", "Type"),
        ("our f(r:std::prelude::ref 'e int,v:'e)=3", "Row", "Type"),
        ("our f(x:list 'e,y:()->['e] int)=7", "Type", "Row"),
        ("our f(x:array 'e,y:()->['e] int)=7", "Type", "Row"),
        ("our f()={my g(x:'e,y:()->['e] int)=7;2}", "Type", "Row"),
        (r"our f=\(x:'e,y:()->['e] int)->7", "Type", "Row"),
        (r"our f()={my g=\(x:'e,y:()->['e] int)->7;2}", "Type", "Row"),
        (r"our f()={my g:'e -> ['e] int=\x -> 7;2}", "Type", "Row"),
        ("our f(x:'e,y: :{ready,go (()->['e] int)})=7", "Type", "Row"),
        (
            "act ask:\n    our get: () -> int\nour f(x:'e,y:()->[ask,'e] int)=7",
            "Type",
            "Row",
        ),
    ] {
        let source = format!("{header}\nsay 3");
        let diag = reject(&source);
        let Cause::InconsistentKinds {
            expected,
            actual,
            first,
        } = diag.cause
        else {
            panic!("{header}: {diag:?}")
        };
        let a = source.find("'e").unwrap();
        let b = source.rfind("'e").unwrap();
        assert_eq!(
            (actual.as_ref(), expected.as_ref()),
            (earlier, later),
            "{header}"
        );
        assert_eq!(first, a..a + 2, "{header}");
        assert_eq!(diag.range, b..b + 2, "{header}");
    }
}

#[test]
fn row_slots_and_independent_signature_variables_remain_distinct() {
    for header in [
        "our f(x:'a,y:()->['e] int)=7",
        "our f(x:{a:int,a:'e},y:()->['e] int)=7",
        "our f(x:{a:int,a:()->['e] int},y:'e)=7",
        "our f(x:'e,y:'e)=x",
        "our f(x:()->['e] int):['e] int=x()",
        "our f(r:ref _ 'e,v:'e)=3",
        "struct ref 'a 'b {left:'a,right:'b}\nour f(r:ref 'e int,v:'e)=3",
        "our f(x:ref 'e int,y:()->['e] int)=7",
        "our f(x:std::prelude::ref 'e int,y:()->['e] int)=7",
        "act ask 'a:\n    our get: () -> 'a\nour f(x:'e,y:()->[ask 'e] int)=7",
        "our f(x:'e)=7\nour g(y:()->['e] int)=7",
        "our f(x:'e)={my g(y:()->['e] int)=7;2}",
        "struct pack {f:'e -> 'e,g:()->['e] int}",
        "struct wrap 'h 'a {v:'h 'a}\nour f(x:wrap list int,y:()->['e] int)=7",
        "type seq 'a=list 'a\nour f(x:seq 'a,y:()->['e] int)=7",
        "our f(x:'a,y: :{ready,go (()->['e] int)})=7",
        r"our f()={my g:'a -> ['e] int=\x -> 7;2}",
        "struct list 'e {f:()->['e] int}\nour f(x:list 'e,y:()->['e] int)=7",
    ] {
        assert_eq!(output(&format!("{header}\nsay 3")), "3\n", "{header}");
    }
}

#[test]
fn ordinary_value_annotations_require_a_saturated_constructor_without_a_call() {
    for (source, site) in [
        ("our f(x:int int)=7", "int int"),
        ("our f(x:list int bool)=7", "list int bool"),
        ("our f(x:list)=7", "list"),
        ("our f(x:list (bool int))=7", "bool int"),
        ("our f(x:(int int,bool))=7", "int int"),
        ("our f(x:{a:int int,b:bool})=7", "int int"),
        ("our f():int int=7", "int int"),
        ("our f=\\(x:int int)->7", "int int"),
        ("struct record {v:int int}", "int int"),
        ("enum choice {tag {v:int int}, wait}", "int int"),
        (
            "struct pair 'a 'b {l:'a,r:'b}\nour f(x:pair int)=7",
            "pair int",
        ),
    ] {
        let diagnostic = reject(&format!("{source}\nsay 3"));
        assert!(
            matches!(diagnostic.cause, Cause::Arity),
            "{source}: {diagnostic:?}"
        );
        assert_eq!(source[diagnostic.range].trim(), site, "{source}");
    }
}

#[test]
fn prefix_arguments_and_separate_variant_payloads_are_not_value_sites() {
    let source = r#"struct pair 'a 'b {l:'a,r:'b}
struct wrap 'f 'a {v:'f 'a}
our a(x:wrap list int)=7
mod owner:
    pub struct int 'a {v:'a}
our local(x:owner::int str)=7
enum choice {tag int int,wait}
say: choice::tag(2,3)"#;
    assert_eq!(output(source), "tag 2 3\n");
    assert_eq!(
        output("my type t=int\nour enum e:\n    c list t\nsay 3"),
        "3\n"
    );
}

#[test]
fn existing_missing_type_names_precede_value_arity_diagnostics() {
    for source in [
        "enum e:\n    c list missing",
        "our f(x:(list,missing))=7",
        "our f(x:{x:list,y:missing})=7",
        "our f(x:list -> missing)=7",
    ] {
        let diagnostic = reject(&format!("{source}\nsay 3"));
        assert!(
            matches!(diagnostic.cause, Cause::Unknown(ref name) if name == "missing"),
            "{source}: {diagnostic:?}"
        );
        assert_eq!(&source[diagnostic.range], "missing", "{source}");
    }
}

#[test]
fn nominal_kinds_belong_to_the_declaring_module() {
    let higher = "mod owner:\n    pub struct box 'f 'a {v:'f 'a}";
    let ordinary = "struct box 'a {v:'a}";
    for source in [
        format!("{higher}\n{ordinary}\nour f(x:box int)=7\nsay 3"),
        format!("{higher}\nour f(x:owner::box list int)=7\nsay 3"),
        format!("{higher}\nuse owner::box\nour f(x:box list int)=7\nsay 3"),
        format!("{higher}\n{ordinary}\nour f(x:box int)=7\nour g(x:owner::box list int)=8\nsay 3"),
        "mod owner:\n    pub type box 'f 'a='f 'a\nstruct box 'a {v:'a}\nour f(x:box int)=7\nsay 3"
            .into(),
    ] {
        assert_eq!(output(&source), "3\n", "{source}");
    }
    assert_eq!(
        output(&format!(
            "{higher}\n{ordinary}\nour f(x:box int)=x.v\nsay: f (box {{v:7}})"
        )),
        "7\n"
    );
    for source in [
        format!("{higher}\nour f(x:owner::box int int)=7\nsay 3"),
        format!("{higher}\n    our f(x:box int int)=7\nsay 3"),
        format!("{higher}\nuse owner::box\nour f(x:box int int)=7\nsay 3"),
        format!("{higher}\n{ordinary}\nour f(x:owner::box int int)=7\nsay 3"),
    ] {
        let diagnostic = reject(&source);
        assert!(
            matches!(diagnostic.cause, Cause::InconsistentKinds { .. }),
            "{source}: {diagnostic:?}"
        );
        let start = source.find("int int").unwrap();
        assert_eq!(diagnostic.range, start..start + 3, "{source}");
    }
}

#[test]
fn mixed_nominal_columns_share_the_header_binder_and_convert_fixed_fields() {
    let pair = "struct pair 'a 'b {right:'b,left:'a}";
    let projection = format!("{pair}\nour proj(r:pair 'a int):'a=r.left");
    let packing = format!("{pair}\nour pack(x:'a):pair 'a int=pair {{right:2,left:x}}");
    check(&projection, &[("proj", "pair('a, int) -> 'a")]);
    check(&packing, &[("pack", "'a -> pair('a, int)")]);
    assert_eq!(
        output(&format!(
            "{projection}\nsay: proj (pair {{right:2,left:\"hi\"}})"
        )),
        "hi\n"
    );
    assert_eq!(
        output(&format!("{packing}\nmy p=pack \"hi\"\nsay p.left")),
        "hi\n"
    );
    let widen = format!(
        "{pair}\nour widen(r:pair 'a float):float=r.right\nsay: widen (pair {{left:true,right:3}})"
    );
    let closed = widen.replace("pair 'a float", "pair bool float");
    assert_eq!(output(&widen), output(&closed));
    assert_eq!(output(&widen), "3.0\n");
    for body in ["3", "r.right"] {
        reject(&format!("{pair}\nour bad(r:pair 'a int):'a={body}"));
        reject(&format!(
            "{pair}\nour bad(r:pair 'a int,y:pair int int):'a={body}"
        ));
    }
    reject(&format!(
        "{projection}\nsay: proj (pair {{right:false,left:3}})"
    ));
    reject(&format!(
        "{projection}\nstruct other 'a 'b {{left:'a,right:'b}}\nsay: proj (other {{left:7,right:3}})"
    ));
}

#[test]
fn mixed_nominal_ascriptions_keep_holes_but_do_not_introduce_names() {
    let pair = "struct pair 'a 'b {left:'a,right:'b}";
    reject(&format!(
        "{pair}\nmy value:pair 'free int=pair {{left:true,right:3}}"
    ));
    reject(&format!(
        "{pair}\nmy value=pair {{left:true,right:3}}\nsay (value as pair 'free int).right"
    ));
    assert_eq!(
        output(&format!(
            "{pair}\nmy value:pair _ int=pair {{left:true,right:3}}\nsay value.right"
        )),
        "3\n"
    );
}

#[test]
fn enum_payloads_witness_value_kinds_before_specialization() {
    for header in [
        "our f(x:opt 'e,y:()->['e] int)=1",
        "our f(y:()->['e] int,x:result str 'e)=1",
        "our f(x:opt (list ('e)),y:()->['e] int)=1",
        "enum ticket 't = carry('t) | empty\nour f(x:ticket 'e,y:()->['e] int)=1",
        "mod m:\n    pub enum list 'v = item 'v | none\n    pub f(x:list 'e,y:()->['e] int)=1",
        "mod m:\n    pub enum array 'v = item 'v | none\n    pub f(x:array 'e,y:()->['e] int)=1",
    ] {
        let s = format!("// 型 🦋\n{header}\nsay 3");
        let diag = reject(&s);
        let Cause::InconsistentKinds { first, .. } = diag.cause else {
            panic!("{header}: {diag:?}");
        };
        let a = s.find("'e").unwrap();
        let b = s.rfind("'e").unwrap();
        assert_eq!((first, diag.range), (a..a + 2, b..b + 2), "{header}");
    }
    assert_eq!(
        output("our f(x:opt 'v,y:()->['e] int)=1\nsay f(just 77,\\()->2)"),
        "1\n"
    );
    assert_eq!(
        output("enum token 'v = none\nour f(x:token 'e,y:()->['e] int)=1\nsay 3"),
        "3\n"
    );
}

#[test]
fn compound_enum_fields_constrain_written_kinds_before_any_call() {
    let packet = "enum packet 'p = payload (list 'p) | empty";
    for entry in ["say 3", "say useit(packet::payload [1],\\()->42)"] {
        let src = format!("// 型 🦋\n{packet}\nour useit(x:packet 'e,f:()->['e] int)=f()\n{entry}");
        let diag = reject(&src);
        let Cause::InconsistentKinds {
            first,
            expected,
            actual,
        } = diag.cause
        else {
            panic!("{diag:?}");
        };
        assert_eq!((&*expected, &*actual), ("Row", "Type"));
        let a = src.find("'e").unwrap();
        let b = src.rfind("'e").unwrap();
        assert_eq!((first, diag.range), (a..a + 2, b..b + 2));
    }
    assert_eq!(
        output(&format!(
            "{packet}\nour useit(x:packet 'a,f:()->['e] int)=f()\nsay useit(packet::payload [1],\\()->42)"
        )),
        "42\n"
    );
}
