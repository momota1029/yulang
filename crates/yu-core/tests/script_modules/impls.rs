//! §6.2. Loading a module makes its impls candidates. An impl reads the
//! names of its head and its body where it is written.
use super::effects::{both, compile, prints, refused};
use yu_core::effect::nominal::syntax::{Cause, Diagnostic};

const P: &str = "our struct p {x: int}\n";
const GO: &str = "role R 'a:\n    our a.go: int\n";
const INDEX: &str = "role Index 'table 'key:
    type item
    our table.lookup: 'key -> item
";

fn show(ty: &str, body: &str) -> String {
    format!("impl Display {ty}:\n    our a.show = {body}\n")
}

fn error(main: &str, files: super::effects::Files) -> Diagnostic {
    compile(main, files)
        .err()
        .unwrap_or_else(|| panic!("accepted: {main}"))
}

/// The same child under a head, as an indented module and as a file.
fn under(head: &str, child: &str, main: &str, expected: &str) {
    let body = child.trim_end().replace('\n', "\n    ");
    prints(&format!("{head}mod o:\n    {body}\n{main}"), &[], expected);
    prints(&format!("{head}mod o;\n{main}"), &[("o", child)], expected);
}

#[test]
fn a_loaded_impl_needs_no_import() {
    let child = P.to_owned() + &show("p", "\"P\"");
    both(&child, "say: o::p {x: 1}", "P\n");
    both(&child, "use o::p\nsay: p {x: 1}", "P\n");
    both(&child, "say 1", "1\n");
    let other = P.to_owned() + "impl p: Display:\n    our a.show = \"P\"\n";
    both(&other, "say: o::p {x: 1}", "P\n");
}

#[test]
fn every_kind_of_impl_can_be_in_a_module() {
    both(
        &(P.to_owned() + "impl Eq p:\n    our a.eq b = a.x == b.x\n"),
        "say: o::p {x: 1} == o::p {x: 1}\nsay: [o::p {x: 1}] == [o::p {x: 2}]",
        "true\nfalse\n",
    );
    under(GO, "impl R int:\n    our a.go = a + 1\n", "say 3.go", "4\n");
    under(
        GO,
        &(P.to_owned() + "impl R (list p):\n    our a.go = 9\n"),
        "say [o::p {x: 1}].go",
        "9\n",
    );
    under(
        GO,
        "our struct b 'a {v: 'a}\nimpl R (b 'a):\n    our a.go = 6\n",
        "say (o::b {v: 1}).go",
        "6\n",
    );
    under(
        INDEX,
        "our struct q {y: int}
our struct p {x: int}
impl Index p int:
    type item = q
    our a.lookup i = q {y: a.x + i}
impl Index q p:
    type item = int
    our a.lookup i = i.x + a.y
",
        "say ((o::p {x: 1}).lookup 4).y\nsay: (o::q {y: 4}).lookup (o::p {x: 2})",
        "5\n6\n",
    );
    both(
        "our struct duo 'a { left: 'a, right: 'a }
impl Fold (duo 'a):
    type item = 'a
    our p.fold z f = f (f z p.right) p.left
",
        "say: (o::duo {left: 1, right: 2}).fold 0 (\\s x -> s * 10 + x)",
        "21\n",
    );
    under(
        "role D 'a:\n    our d: int -> 'a\n",
        "my h(n: int) = n + 1\nour struct p {x: int}\nimpl D p:\n    our d n = p {x: h n}\n",
        "my h(n: int) = n + 100\nmy q: o::p = D::d 1\nsay q.x",
        "2\n",
    );
}

#[test]
fn a_body_reads_the_names_of_its_own_module() {
    let helper = "my h(n: int) = n + 1\n";
    let hidden = "my h(n: int) = n + 100\nsay: o::p {x: 1}";
    let alone = show("p", "(h (a.x)).show");
    both(&[helper, P, &alone].concat(), hidden, "2\n");
    both(&[P, &alone, helper].concat(), hidden, "2\n");
    let attached = "our struct p {x: int} with:
    impl Display:
        our a.show = (h (a.x)).show
";
    both(&[helper, attached].concat(), hidden, "2\n");

    // A name of the module around it is visible, and a nearer one hides it.
    let outer = "my h(n: int) = n + 3\n";
    let child = P.to_owned() + &alone;
    under(outer, &child, "say: o::p {x: 1}", "4\n");
    under(
        outer,
        &(helper.to_owned() + &child),
        "say: o::p {x: 1}",
        "2\n",
    );

    let value = P.to_owned() + &show("p", "k.show") + "my k = 5\n";
    both(&value, "my k = 7\nsay: o::p {x: 1}", "5\n");
}

#[test]
fn a_constructor_in_a_body_is_that_of_its_module() {
    let main = "struct p {x: int, y: int}\nsay: o::p {x: 1}";
    let child = P.to_owned() + &show("p", "(p {x: 7}).x.show");
    both(&child, main, "7\n");
    let attached = "our struct p {x: int} with:
    impl Display:
        our a.show = (p {x: 7}).x.show
";
    both(attached, main, "7\n");
}

#[test]
fn a_head_names_a_type_of_its_module() {
    let own = P.to_owned() + &show("p", "\"P\"");
    let main =
        "struct p {x: int}\n".to_owned() + &show("p", "\"M\"") + "say: p {x: 1}\nsay: o::p {x: 1}";
    both(&own, &main, "M\nP\n");

    // An imported name and a path denote the same declaration.
    let imported = "use o::p\n".to_owned() + &show("p", "(p {x: 5}).x.show") + "say: p {x: 1}";
    both(P, &imported, "5\n");
    let path = show("o::p", "\"P\"") + "say: o::p {x: 1}";
    both(P, &path, "P\n");
    let alias = P.to_owned() + "our type t = p\n";
    let imported = "use o::t\n".to_owned() + &show("t", "\"T\"") + "say: o::p {x: 1}";
    both(&alias, &imported, "T\n");
}

#[test]
fn two_impls_for_one_type_are_ambiguous() {
    let one = show("p", "\"P\"");
    let child = P.to_owned() + &one;
    let main = "use o::p\n".to_owned() + &show("p", "\"Q\"");
    let used = main.clone() + "say: p {x: 1}";
    assert!(matches!(
        refused(&format!("mod o;\n{used}"), &[("o", &child)]),
        Cause::AmbiguousImpl { .. }
    ));
    // It is the use that has no answer.
    both(&child, &(main + "say 1"), "1\n");
}

#[test]
fn an_impl_that_its_module_keeps_is_not_supported() {
    let child = P.to_owned() + "my " + &show("p", "\"P\"");
    assert!(matches!(
        refused("mod o;\nsay 1", &[("o", &child)]),
        Cause::Unsupported(_)
    ));
}

#[test]
fn an_error_in_an_impl_names_its_file() {
    for (ty, body) in [("p", "a.x"), ("p", "nope 1"), ("zz", "\"T\"")] {
        let child = P.to_owned() + &show(ty, body);
        for main in ["mod o;\nsay 1", "mod o;\nsay: o::p {x: 1}"] {
            let e = error(main, &[("o", &child)]);
            let file = e.source.as_deref().and_then(|p| p.file_name());
            assert_eq!(file.unwrap(), "o.yu", "{ty} {body}");
        }
    }
    // A private name of the child does not reach an impl outside it.
    let child = P.to_owned() + "my h = 3\n";
    let main = "mod o;\nuse o::p\n".to_owned() + &show("p", "h.show") + "say: p {x: 1}";
    assert!(matches!(
        refused(&main, &[("o", &child)]),
        Cause::Unknown(name) if name == "h"
    ));
}
