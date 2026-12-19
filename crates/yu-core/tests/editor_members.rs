#![cfg(feature = "syntax")]

use std::{collections::HashMap, path::Path};
use yu_core::effect::nominal::syntax::{Prelude, script::editor::Member};

fn choices(lib: &Prelude, text: &str, prefix: &str) -> Vec<Member> {
    let path = Path::new("paper.yu");
    lib.editor_methods(
        path,
        path,
        text,
        Some(&HashMap::new()),
        text.len() - prefix.len(),
        prefix,
    )
}

#[test]
fn drawing_points_have_fields_without_the_author_importing_a_renderer() {
    std::thread::Builder::new()
        .stack_size(32 * 1024 * 1024)
        .spawn(|| {
            let lib = Prelude::standard().unwrap();
            let text = "use std::mark::drawing::*\nmy p = pt(1000/3,400.5)\np.";
            let members = choices(&lib, text, "");
            for key in ["x", "y"] {
                assert!(members.iter().any(|m| m.field && m.name == key && m.ty == "float"), "{members:?}");
            }
            assert!(!members.iter().any(|m| m.name.starts_with("render")));
            let index = lib.analyze(Path::new("paper.yu"), format!("{text}x").into(), Some(&HashMap::new()));
            let file = &index.files[0];
            assert!(file.problems.is_empty());
            assert_eq!(file.selections[&text.len()], "float\nReceiver: point");

            let paper = "use std::mark::typeset::*\nuse std::mark::format::*\nmy f = paper {site:\"\",}\nf.re";
            assert!(choices(&lib, paper, "re").iter().any(|m| m.name == "render_inline"));
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
fn receiver_specialization_is_per_occurrence_and_respects_visibility() {
    let lib = Prelude::standard().unwrap();
    let source = "struct box 'a {value: 'a} with:
    my b.hidden = b.value
    our b.unbox = b.value
my x = box {value: 42}
my y = box {value: \"hello\"}
say x.unbox
say y.unbox";
    let analysis = lib.analyze(Path::new("paper.yu"), source.into(), Some(&HashMap::new()));
    let file = &analysis.files[0];
    assert!(file.problems.is_empty());
    let at = |needle: &str| &file.selections[&(source.find(needle).unwrap() + 2)];
    assert!(at("b.unbox").starts_with("box 'a -> "), "{}", at("b.unbox"));
    assert_eq!(at("x.unbox"), "int\nReceiver: box int");
    assert_eq!(at("y.unbox"), "str\nReceiver: box str");

    let members = choices(&lib, &format!("{source}\nx."), "");
    assert!(
        members
            .iter()
            .any(|m| m.name == "unbox" && m.ty == "int" && !m.field)
    );
    assert!(
        members
            .iter()
            .any(|m| m.name == "value" && m.ty == "int" && m.field)
    );
    assert!(!members.iter().any(|m| m.name == "hidden"));
}

#[test]
fn roles_and_effect_handlers_use_the_actual_receiver_constraints() {
    let lib = Prelude::standard().unwrap();
    let source = "role Decode 'a:
    type value
    our a.decode: value
impl Decode int:
    type value = bool
    our n.decode = n == 0\n";
    let doc = format!("{source}(1).decode");
    let analysis = lib.analyze(
        Path::new("main.yu"),
        doc.clone().into(),
        Some(&HashMap::new()),
    );
    for start in [
        doc.find("n.decode").unwrap() + 2,
        doc.rfind("decode").unwrap(),
    ] {
        assert_eq!(analysis.files[0].selections[&start], "bool\nReceiver: int");
    }
    let members = choices(&lib, &format!("{source}(1).de"), "de");
    assert!(
        members.iter().any(|m| m.name == "decode" && m.ty == "bool"),
        "{members:?}"
    );
    let others = choices(&lib, &format!("{source}\"s\".de"), "de");
    assert!(!others.iter().any(|m| m.name == "decode"));
    let handler = "act p:
    our run(x: [p] _) = catch x:
        choose(), k -> p::run(k 10)
        v -> v
    our choose: () -> int\n";
    assert!(
        choices(&lib, &format!("{handler}p::choose().ru"), "ru")
            .iter()
            .any(|m| m.name == "run" && m.ty == "int")
    );
    assert!(choices(&lib, &format!("{handler}(1).ru"), "ru").is_empty());
}

#[test]
fn no_untyped_fallback_at_a_dot_or_leak_from_a_speculative_method() {
    let lib = Prelude::standard().unwrap();
    for text in [
        "my f x = x.",
        "// .",
        "...\n\nHello .",
        "my a = 42; \"arbitrary .",
    ] {
        assert!(choices(&lib, text, "").is_empty(), "{text}");
    }
    let words = "my xs = [\"a\", \"b\"]; xs.jo";
    let numbers = "my xs = [1,2]; xs.jo";
    assert!(
        choices(&lib, words, "jo")
            .iter()
            .any(|m| m.name == "join" && m.ty == "str -> str")
    );
    assert!(choices(&lib, numbers, "jo").is_empty());
    let map = choices(&lib, "my xs = [1,2]; xs.ma", "ma");
    assert!(
        map.iter()
            .any(|m| m.name == "map" && m.ty.starts_with("(int ->")),
        "{map:?}"
    );
    let text = "my f (x: int) = x; my g a = f(";
    let path = Path::new("paper.yu");
    let (visible, fitting) =
        lib.editor_arguments(path, path, text, Some(&HashMap::new()), text.len(), "");
    assert!(visible.contains(&"a".to_string()));
    assert!(!fitting.contains_key("a"));
}

#[test]
fn completion_and_hover_in_a_linked_manuscript_keep_the_chapter_offsets() {
    let lib = Prelude::standard().unwrap();
    let root = Path::new("main.yu");
    let path = Path::new("child.yu");
    let main = "my headline s = s\n\n...\n\n\\embed mod child";
    let child = "emit manuscript::get()\n\n...\n\n和🦋\\headline(\"abc\".trim)";
    let offset = child.find("trim").unwrap();
    let files = HashMap::from([(root.into(), main.into()), (path.into(), child.into())]);
    let index = lib.analyze(root, main.into(), Some(&files));
    assert!(index.files[0].selections.is_empty());
    assert_eq!(index.files[1].selections[&offset], "str\nReceiver: str");
    let edited = &child[..offset + 2];
    let choices = lib.editor_methods(root, path, edited, Some(&files), offset, "tr");
    assert!(
        choices.iter().any(|m| m.name == "trim" && m.ty == "str"),
        "{choices:?}"
    );
}

#[test]
fn callback_argument_prefers_a_function_on_the_list_element_type() {
    let lib = Prelude::standard().unwrap();
    let root = Path::new("main.yu");
    let text = "my inc(n:int) = n + 1; my other(n:str) = n; [1,2].map(";
    let (visible, fitting) =
        lib.editor_arguments(root, root, text, Some(&HashMap::new()), text.len(), "");
    assert!(visible.iter().any(|name| name == "other"));
    assert_eq!(
        fitting,
        HashMap::from([("inc".into(), "int -> int".into())])
    );
}

#[test]
fn methods_inside_for_body_use_the_bound_element() {
    let lib = Prelude::standard().unwrap();
    let doc = "for i in 0..<3: say (i*15).show";
    let analysis = lib.analyze(Path::new("paper.yu"), doc.into(), Some(&HashMap::new()));
    let file = &analysis.files[0];
    assert!(file.problems.is_empty());
    assert_eq!(
        file.selections
            .get(&doc.find("show").unwrap())
            .map(String::as_str),
        Some("str\nReceiver: int")
    );
    let members = choices(&lib, doc.strip_suffix("show").unwrap(), "");
    assert!(members.iter().any(|m| m.name == "show" && m.ty == "str"));
}
