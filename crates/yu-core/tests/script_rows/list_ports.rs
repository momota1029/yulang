//! §5.2–5.5. Independently type the operation input, the reply
//! demanded by k, and the result of the entire computation.
use super::*;

const BATCH: &str = "act batch:
    our change: list int -> list int
";

fn reject(src: &str) {
    let prelude = Prelude::standard().unwrap();
    for error in [
        prelude.inspect_script(src.into()).err(),
        prelude.compile_script(src.into()).err(),
    ] {
        assert_eq!(
            error.unwrap_or_else(|| panic!("{src}")).cause,
            Cause::InconsistentTypes,
            "{src}"
        );
    }
}

#[test]
fn a_shallow_shot_forwards_the_suffix_even_next_to_a_reinstall() {
    for (body, row, use_type) in [
        (
            "h (k xs)",
            "list int [batch, 'r] -> ['r] list int",
            "int -> list int",
        ),
        (
            "h (k xs) + k xs",
            "list int ['r[batch]] -> ['r] list int",
            "int -> [batch] list int",
        ),
        (
            "{other::pass xs; h (k xs)}",
            "list int [batch, 'r] -> ['r, other] list int",
            "int -> [other] list int",
        ),
        (
            "{batch::change xs; h (k xs)}",
            "list int [batch, 'r] -> ['r, batch] list int",
            "int -> [batch] list int",
        ),
    ] {
        let src = format!(
            "{BATCH}act other:
    our pass: list int -> list int
our h (a:[batch] list int)=catch a: batch::change xs,k -> {body}
our work n=batch::change (batch::change [n])
our use_it n=h (work n)"
        );
        check(
            &src,
            &[
                ("h", row),
                ("work", "int -> [batch] list int"),
                ("use_it", use_type),
            ],
        );
    }
    check(
        &format!(
            "{BATCH}our h(x:[batch] _)=catch x: batch::change xs,k if xs[0]==0 -> h(k xs)
our go n=h(batch::change [n])"
        ),
        &[
            ("h", "'a ['r[batch]] -> ['r] 'a"),
            ("go", "int -> [batch] list int"),
        ],
    );
}

#[test]
fn list_reply_does_not_relax_the_payload_or_its_source() {
    let op = "act batch:
    our change: list int -> list float
";
    let src = format!(
        "{op}our branch(action: [batch] _) = catch action:
    batch::change xs, k -> k [..xs]
our work n = [0] + batch::change [n]"
    );
    check(
        &src,
        &[
            ("branch", "'a ['r[batch]] -> ['r] 'a"),
            ("work", "int -> [batch] list float"),
        ],
    );
    assert_eq!(
        compile(&format!("{src}\nbranch (work 7)"))
            .run(&mut Vec::new(), 32)
            .unwrap(),
        ["[0.0, 7.0]"]
    );
    for invalid in ["k xs", "k [true]", "k [..xs,true]", "k 1", "xs[false]"] {
        reject(&src.replace("k [..xs]", invalid));
    }
    for bad in [
        "our f (x:list float) = batch::change x",
        "our f (x:list int -> [batch] list float) = x [true]",
        "our f (x:list int -> [batch] list float) = x [1]\nour go ()=f (\\xs -> [false])",
    ] {
        reject(&format!("{op}{bad}"));
    }
    check(
        &format!("{op}our f (x:list int -> [batch] list float) = x [1]"),
        &[(
            "f",
            "(list int -> ['e[batch]] list float) -> ['e] list float",
        )],
    );
}

#[test]
fn list_columns_keep_their_types_through_nested_packets() {
    let src = "act batch:
    our change: {data:{items:list int},flag:bool} -> list int
our go n = batch::change {data:{items:[n],},flag:true}
our h(x:[batch] _)=catch x: batch::change {data,flag},k -> h(k data.items)";
    check(
        src,
        &[
            ("go", "int -> [batch] list int"),
            ("h", "'a [batch, 'r] -> ['r] 'a"),
        ],
    );
    assert_eq!(
        compile(&format!("{src}\nh(go 7)"))
            .run(&mut Vec::new(), 32)
            .unwrap(),
        ["[7]"]
    );
    reject(&src.replace("items:[n]", "items:[false]"));
    reject(&src.replace("k data.items", "k [flag]"));
}

#[test]
fn callback_permission_decides_who_receives_the_original_list() {
    for (f, row, result) in [
        ("f", "(() -> ['e] 'a) -> ['e] 'a", "[7, 9]"),
        (
            "(f: () -> [batch] _)",
            "(() -> ['e[batch]] 'a) -> ['e] 'a",
            "[7, 3]",
        ),
    ] {
        let src = format!(
            "{BATCH}our h {f}=catch f(): batch::change xs,k -> k (xs+[3])
our go n=h (\\_ -> batch::change [n])
my outer(x:[batch] _) = catch x: batch::change xs,k -> k (xs+[9])
outer (go 7)"
        );
        check(&src, &[("h", row), ("go", "int -> [batch] list int")]);
        assert_eq!(compile(&src).run(&mut Vec::new(), 64).unwrap(), [result]);
    }
}

#[test]
fn a_later_selector_changes_the_handler_but_not_the_public_bound() {
    for (arms, result) in [("ha else: id", "[4, 10]"), ("id else: ha", "[10, 4]")] {
        let src = format!(
            "act a:
    our get: () -> list int
my ha (x:[a] _) = catch x: a::get(),k -> ha (k [4])
my id x=x
act sel:
    our pick: () -> bool
our h {{on=true}}=if on: {arms}
our g ()=h(a::get(),on=sel::pick())
my outside(x:[a] _)=catch x: a::get(),k -> k [10]
my both(x:[sel] _)=catch x: sel::pick(),k -> k true + k false
both (outside (g ()))"
        );
        check(
            &src,
            &[
                ("h", "{on?: bool} -> 'a ['e[a, 'e]] -> ['e] 'a"),
                ("g", "() -> [a, sel] list int"),
            ],
        );
        assert_eq!(compile(&src).run(&mut Vec::new(), 128).unwrap(), [result]);
    }
}

#[test]
fn spread_uses_fold_and_gives_the_copy_a_fresh_center() {
    let src = "our copy xs = [0,..xs,1]
our work (xs:list int):list float = [..xs]
work (copy (1..3))
work (copy [3])";
    check(
        src,
        &[
            ("copy", "'a -> array ('b | int) where 'a: Fold(item = 'b)"),
            ("work", "list int -> list float"),
        ],
    );
    assert_eq!(
        compile(src).run(&mut Vec::new(), 64).unwrap(),
        ["[0.0, 1.0, 2.0, 3.0, 1.0]", "[0.0, 3.0, 1.0]"]
    );
    reject("our copy (xs:list float):list int = [..xs]");
    reject("our copy xs = [..xs]\nour go () = copy true");
}

#[test]
fn sole_rest_parameter_retains_its_list_port() {
    check(
        "our keep ([..items]:list int) = items",
        &[("keep", "list int -> list int")],
    );
}

#[test]
fn sole_rest_parameter_preserves_open_annotation_centers() {
    for pat in ["xs", "[..xs]"] {
        let src = format!("our keep ({pat}:list 'a) (x:'a)=(xs,x)");
        check(&src, &[("keep", "list 'a -> 'a -> (list 'a, 'a)")]);
        let src = format!("our keep ({pat}:list _)=xs");
        check(&src, &[("keep", "list 'a -> list 'a")]);
    }
    reject("our bad ([.._]:int)=0");
}

#[test]
fn nested_rest_binding_demands_a_list_before_the_first_call() {
    check(
        "our keep (([..xs], y))=(xs,y)",
        &[("keep", "(list 'a, 'b) -> (list 'a, 'b)")],
    );
    check(
        "our get (([..xs]:list int,)) = xs",
        &[("get", "(list int,) -> list int")],
    );
    let lib = Prelude::standard().unwrap();
    for (top, nested) in [
        ("[x]", "(([x],y))"),
        ("[x]", "((z:(_ -> _),[x]))"),
        ("[]", "(([],y))"),
        ("[..true]", "(([..true],y))"),
        ("[..xs]: int", "(([..xs]: int,y))"),
        ("[..xs]: int", "((z:(_ -> _),([..xs]):int))"),
        ("[first,..xs]", "({items:[first,..xs]})"),
    ] {
        let plain = format!("our invalid ({top})=1\nsay 7");
        let source = format!("our invalid {nested}=1\nsay 7");
        let expected = lib.inspect_script(plain.into()).err().unwrap().cause;
        for error in [
            lib.inspect_script(source.clone().into()).err(),
            lib.compile_script(source.clone().into()).err(),
        ] {
            assert_eq!(
                error.unwrap_or_else(|| panic!("{source}")).cause,
                expected,
                "{source}"
            );
        }
    }
}
