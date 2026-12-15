//! §6.3. Named requirements survive generalization, including unused ones.
use super::*;

const ROLE: &str = "role Read 'a 'k:
    type item
    our a.read: 'k -> item
struct leaf { value:int }
";
const IMPL: &str = "impl leaf: Read int:
    type item=int
    our x.read i = x.value+i
";
const HELPER: &str = "our helper(doc:'doc): int =
    where 'doc: Read int
    doc.read 1
";

fn reject(src: String) -> Cause {
    let p = Prelude::standard().unwrap();
    let e = p.compile_script(src.clone().into()).err().expect(&src);
    assert!(p.inspect_script(src.into()).is_err());
    e.cause
}

#[test]
fn one_slot_for_the_written_requirement_and_the_method() {
    let s = format!("{ROLE}{HELPER}");
    let ty = [("helper", "'a -> int where 'a: Read(int, item = ('b & int))")];
    check(&s, &ty);
    let s = format!("{s}{IMPL}helper (leaf {{value:10}})");
    for form in [
        "'doc: Read int",
        "Read('doc, int)",
        "Read 'doc int",
        "'doc: Read int, Read('doc,int)",
    ] {
        let src = s.replace("'doc: Read int", form);
        check(&src, &ty);
        assert_eq!(compile(&src).run(&mut Vec::new(), 128).unwrap(), ["11"]);
    }
}

#[test]
fn an_unused_requirement_still_selects_a_dictionary_and_checks_its_bound() {
    let helper = HELPER
        .replace("doc.read 1", "2")
        .replace("Read int", "Read(int,item=float)");
    let s = format!("{ROLE}{helper}{IMPL}helper (leaf {{value:10}})");
    check(
        &s,
        &[(
            "helper",
            "'a -> int where 'a: Read(int, item = ('b & float))",
        )],
    );
    assert_eq!(compile(&s).run(&mut Vec::new(), 128).unwrap(), ["2"]);
    assert_eq!(
        reject(s.replace("item=float", "item=bool")),
        Cause::InconsistentTypes
    );
    for value in ["(leaf {value:10})", "[1]", "\"str\""] {
        assert_eq!(
            reject(format!("{ROLE}{helper}helper {value}")),
            Cause::Unknown("Read".into())
        );
    }
    assert_eq!(
        reject(format!(
            "{ROLE}{}",
            helper.replace("where 'doc", "where 'unbound")
        )),
        Cause::Unknown("'unbound".into())
    );
}

#[test]
fn key_parameters_and_nullary_nominal_keys() {
    let source = format!(
        "{ROLE}our helper(doc:'doc,k:'k) =
    where Read('doc,'k)
    doc.read k
{IMPL}helper (leaf {{value:10}}) 1"
    );
    check(
        &source,
        &[("helper", "'a -> 'b -> 'c where 'a: Read('b, item = 'c)")],
    );
    assert_eq!(compile(&source).run(&mut Vec::new(), 128).unwrap(), ["11"]);
    let source = format!(
        "{ROLE}struct key {{n:int}}
our helper(doc:'doc): int =
    where 'doc: Read key
    doc.read (key {{n:1}})
impl leaf: Read key:
    type item=int
    our x.read i = x.value
helper (leaf {{value:10}})"
    );
    check(
        &source,
        &[("helper", "'a -> int where 'a: Read(key, item = ('b & int))")],
    );
    assert_eq!(compile(&source).run(&mut Vec::new(), 128).unwrap(), ["10"]);
}

#[test]
fn an_impl_can_call_a_qualified_helper_on_both_children() {
    let source = format!(
        "{ROLE}struct pair 'h 't {{ head:'h, tail:'t }}
{HELPER}{IMPL}impl (pair 'h 't): Read int:
    where 'h: Read int
    where 't: Read int
    type item=int
    our x.read i =
        my left = helper x.head
        my right = helper x.tail
        left + right
my a=leaf {{value:10}}
my b=pair {{head:a,tail:a}}
b.read 1"
    );
    assert_eq!(compile(&source).run(&mut Vec::new(), 128).unwrap(), ["22"]);
}

#[test]
fn a_local_function_and_its_alias_open_only_at_the_call() {
    let s = format!(
        "{ROLE}our outer x =
    my local(t:'a) =
        where 'a: Read int
        1
    my alias=local
    alias x
{IMPL}outer (leaf {{value:10}})"
    );
    check(&s, &[("outer", "'a -> int where 'a: Read(int, item = 'b)")]);
    assert_eq!(compile(&s).run(&mut Vec::new(), 128).unwrap(), ["1"]);
    assert_eq!(reject(s.replace(IMPL, "")), Cause::Unknown("Read".into()));
}

#[test]
fn standard_operator_requirements_share_the_inferred_carrier() {
    let source = "our twice(x: 'a) =
    where 'a: Add
    x.add x
";
    for form in ["'a: Add", "Add 'a", "Add('a)"] {
        let s = source.replace("'a: Add", form);
        check(&s, &[("twice", "'a -> 'a where 'a: Add")]);
        let calls = format!("{s}twice 3\ntwice \"hi\"");
        assert_eq!(
            compile(&calls).run(&mut Vec::new(), 128).unwrap(),
            ["6", "\"hihi\""]
        );
    }
    let unused = source.replace("x.add x", "1");
    check(&unused, &[("twice", "'a -> int where 'a: Add")]);
    assert_eq!(
        reject(format!("{unused}twice true")),
        Cause::InconsistentTypes
    );
}
