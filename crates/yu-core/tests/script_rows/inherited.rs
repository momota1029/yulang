//! §6.3. Inherited requirements have the receiver's identity and their
//! own output slots. An edge by itself never calls a method.
use super::*;

const CHILD: &str = "role Render 'a:
    where 'a: Handle
    our a.render: str -> str
role Handle 'a:
    our a.handle: int -> int
struct box {v:int}
impl box: Render:
    our b.render s = s
";
const PARENT: &str = "impl box: Handle:
    our b.handle n = n+b.v
";

#[test]
fn inherited_where_meets_a_direct_request_on_the_same_receiver() {
    let src = format!(
        "{CHILD}{PARENT}our render x = x.render \"hello\"
our both x = (x.render \"test\", x.handle 4)
our use_it (x:'a) =
    where 'a: Render
    x.handle 10
my b = box {{v:2}}
(render b, both b, use_it b)"
    );
    check(
        &src,
        &[
            ("render", "'a -> str where 'a: Handle, 'a: Render"),
            ("both", "'a -> (str, int) where 'a: Handle, 'a: Render"),
            ("use_it", "'a -> int where 'a: Render, 'a: Handle"),
        ],
    );
    assert_eq!(
        compile(&src).run(&mut Vec::new(), 64).unwrap(),
        ["(\"hello\", (\"test\", 6), 12)"]
    );
}

fn reject(src: &str, expected: &Cause) {
    let lib = Prelude::standard().unwrap();
    for result in [
        lib.compile_script(src.into()).err(),
        lib.inspect_script(src.into()).err(),
    ] {
        assert_eq!(&result.expect(src).cause, expected, "{src}");
    }
}

#[test]
fn inherited_where_is_directional_and_checked_at_instantiation() {
    for (parents, cause) in [
        (String::new(), Cause::Unknown("Handle".into())),
        (PARENT.repeat(2), Cause::Ambiguous("Handle".into())),
    ] {
        for use_site in [
            "(box {v:1}).render \"ok\"",
            "our render x = x.render \"ok\"\nrender (box {v:1})",
            "our f (x:'a) =\n    where 'a: Render\n    1\nf (box {v:1})",
        ] {
            reject(&format!("{CHILD}{parents}{use_site}"), &cause);
        }
        compile(&format!("{CHILD}{parents}1"));
    }
    let only_parent = CHILD.split("impl box:").next().unwrap();
    let src = format!("{only_parent}{PARENT}our read x = x.handle 3\nread (box {{v:2}})");
    check(&src, &[("read", "'a -> int where 'a: Handle")]);
    assert_eq!(compile(&src).run(&mut Vec::new(), 64).unwrap(), ["5"]);
}

#[test]
fn a_cycle_needs_both_dictionaries_once() {
    let cycle = CHILD.replace("role Handle 'a:", "role Handle 'a:\n    where Render 'a");
    let call = "our render x = x.render \"ok\"\nrender (box {v:1})";
    let src = format!("{cycle}{PARENT}{call}");
    check(
        &src,
        &[("render", "'a -> str where 'a: Handle, 'a: Render")],
    );
    assert_eq!(compile(&src).run(&mut Vec::new(), 64).unwrap(), ["\"ok\""]);
    reject(&format!("{cycle}{call}"), &Cause::Unknown("Handle".into()));
}

#[test]
fn a_diamond_does_not_equate_associated_types_or_execute_the_parent() {
    let defs = "act ask:
    our get: () -> int
role R 'a:
    where 'a: L, 'a: M
    type value
    our a.render: value
role L 'a:
    where 'a: H
    our a.left: int
role M 'a:
    where 'a: H
    our a.right: int
role H 'a:
    type value
    our a.handle: [ask] value
impl R int:
    type value = bool
    our x.render = true
impl L int:
    our x.left = 1
impl M int:
    our x.right = 2
";
    let parent = "impl H int:
    type value = int
    our x.handle = ask::get()
";
    let call = "our read x = x.render\nread 2";
    reject(&format!("{defs}{call}"), &Cause::Unknown("H".into()));
    let src = format!("{defs}{parent}{call}");
    check(
        &src,
        &[(
            "read",
            "'a -> 'b where 'a: L, 'a: M, 'a: H(value = 'c), 'a: R(value = 'b)",
        )],
    );
    assert_eq!(compile(&src).run(&mut Vec::new(), 64).unwrap(), ["true"]);
    let both = format!(
        "{defs}{parent}our read x = (x.render, x.handle)\ncatch read 2: ask::get(), k -> k 5"
    );
    check(
        &both,
        &[(
            "read",
            "'a -> [ask] ('b, 'c) where 'a: L, 'a: M, 'a: H(value = 'c), 'a: R(value = 'b)",
        )],
    );
    assert_eq!(
        compile(&both).run(&mut Vec::new(), 64).unwrap(),
        ["(true, 5)"]
    );
}
