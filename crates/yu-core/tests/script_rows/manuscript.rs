use super::*;
use yu_core::effect::nominal::syntax::yumark::{Leaf, Paragraph, single_block};

const BOOK: &str = include_str!("../../../../examples/yumark_manuscript.yu");
const BUILD: &str =
    "'a -> ['e, manuscript 'b] 'c where 'a: Render('b, effects = 'e), 'a: Format(block = 'c)";
const OUTPUT: &str =
    "<p>行間と余白</p><p>0 &lt; x &amp;&amp; x &lt; 1</p>\n[行間と余白, 0 < x && x < 1]\n";

fn run(src: &str, expected: &str) {
    let mut out = Vec::new();
    let roots = compile(src).run(&mut out, 128).unwrap();
    assert!(roots.iter().all(|value| value == "()"));
    if expected.is_empty() {
        assert!(roots.is_empty());
    }
    assert_eq!(out, expected.as_bytes());
}

fn header() -> &'static str {
    BOOK.split_once("our build").unwrap().0
}

#[test]
fn manuscript_build_keeps_the_reader_and_dictionary_key_correlated() {
    check(BOOK, &[("build", BUILD)]);
    run(BOOK, OUTPUT);
    run(&BOOK.replace('\n', "\r\n"), OUTPUT);
    run(BOOK.trim_end(), OUTPUT);
}

#[test]
fn manuscript_can_be_drawn_from_a_library_without_capturing_its_scope() {
    let src = BOOK
        .replace(
            "our build f",
            "mod commands:\n    my escape s = \"wrong\"\n    our build f",
        )
        .replace("(build (", "(commands::build (");
    check(&src, &[("commands::build", BUILD)]);
    run(&src, OUTPUT);
}

#[test]
fn manuscript_checks_unused_references_but_never_prints_or_forces_them() {
    run("my x = 1\n...\n文書\\x;", "");
    run(
        "my word () = { say \"oops\"; 1 }\nmy m = manuscript::get()\n...\n\\word()",
        "",
    );
    for prefix in [
        "if true: 1 else: 2",
        "my f x = case x: true -> 1, false -> 2",
        "my f () =\n    42",
    ] {
        let src = format!("{prefix}\n...\n本文\\missing;");
        let e = Prelude::standard()
            .unwrap()
            .compile_script(src.clone().into())
            .err()
            .unwrap();
        assert_eq!(e.cause, Cause::Unknown("missing".into()));
        assert_eq!(&src[e.range], "missing");
    }
}

#[test]
fn manuscript_get_is_lazy_and_draw_repeats_the_leaf_actions_in_source_order() {
    let src = format!(
        r#"{}my word x = {{ say x; x }}
my first = manuscript::get()
my second = manuscript::get()
say "start"
say ((html {{tag:0,}}).render first)
say (((paper {{tag:0,}}).render second).paragraphs)
...
\word("A")

\word("B")
"#,
        header()
    );
    run(&src, "start\nA\nB\n<p>A</p><p>B</p>\nA\nB\n[A, B]\n");
}

#[test]
fn manuscript_only_requires_the_requested_format_at_the_embedding() {
    let book = |fmt: &str| {
        format!(
            r#"{}struct chart {{ n:int }}
impl RenderBlock html chart:
    type effects = []
    our f.render_block c = "chart"
my figure = chart {{n:1,}}
our build f = f.render (manuscript::get())
build ({fmt} {{tag:0,}})
...
\figure;
"#,
            header()
        )
    };
    assert_eq!(
        compile(&book("html")).run(&mut Vec::new(), 128).unwrap(),
        ["\"chart\""]
    );
    let src = book("paper");
    let e = Prelude::standard()
        .unwrap()
        .compile_script(src.clone().into())
        .err()
        .unwrap();
    assert_eq!(e.cause, Cause::Unknown("RenderBlock".into()));
    assert_eq!(&src[e.range], "\\figure;");
}

#[test]
fn manuscript_reader_uses_operation_identity_and_respects_nearer_handlers() {
    run(
        "act manuscript:\n    our get: () -> int\nmy run (a:[manuscript] _) = catch a: manuscript::get(), k -> k 42\nsay (run (manuscript::get()))\n...\nabc",
        "42\n",
    );
    run(
        "my run (a:[manuscript _] _) = catch a: manuscript::get(), k -> 42\nsay (run (manuscript::get()))\n...\nabc",
        "42\n",
    );
}

#[test]
fn manuscript_offsets_exclude_the_marker_and_exactly_one_final_terminator() {
    for nl in ["\n", "\r\n"] {
        let src = format!("my x=1{nl}... \t{nl}日本語{nl}ABC{nl}");
        let parts = single_block(src.clone().into()).unwrap().unwrap();
        let [Paragraph::Inline(leaves)] = &parts[..] else {
            panic!()
        };
        let [Leaf::Text { value, span }] = &leaves[..] else {
            panic!()
        };
        assert_eq!(value, &format!("日本語{nl}ABC"));
        assert_eq!(&src[span.clone()], value);
    }
}
