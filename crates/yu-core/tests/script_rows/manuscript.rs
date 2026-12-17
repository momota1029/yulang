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

#[test]
fn script_arguments_are_per_run_and_only_the_selected_renderer_executes() {
    use yu_core::effect::nominal::syntax::script::Host;
    check(
        "our read () = args::get()",
        &[("read", "() -> [args] list str")],
    );
    let script = compile(include_str!("../../../../examples/yumark_cli.yu"));
    let run = |args: &[&str]| {
        let mut out = Vec::new();
        let args = args.iter().map(|s| s.to_string()).collect::<Vec<_>>();
        script
            .run_with_args(&mut out, 128, Host::Native, &args)
            .unwrap();
        String::from_utf8(out).unwrap()
    };
    let html = "<!doctype html><meta charset=utf-8><title>Yumark</title>\n<p>行間と余白</p><p>0 &lt; x &amp;&amp; x &lt; 1</p>\n";
    let usage = "usage: --format html | --format paper\n";
    assert_eq!(run(&["--format", "html"]), html);
    assert_eq!(
        run(&["--format", "paper"]),
        "15\n行間と余白\n14\n0 < x && x < 1\n"
    );
    assert_eq!(run(&["--format", "html", "extra"]), usage);
    assert_eq!(run(&["--format"]), usage);
    assert_eq!(run(&[]), usage);
    assert_eq!(run(&["--format", "html"]), html);
}

#[test]
fn manuscript_passes_a_trailing_document_as_the_last_suspended_argument() {
    let src = format!(
        r#"{}my wrap {{prefix = "!"}} d = prefix + d (html {{tag:0,}})
my ignore d = "nothing"
my bomb () = {{ say "forced"; "bad" }}
say ((html {{tag:0,}}).render (manuscript::get()))
...
\wrap(prefix=">"){{一

二}}

\wrap{{三}}

\ignore{{\bomb()}}"#,
        header()
    );
    run(
        &src,
        "<p>><p>一</p><p>二</p></p><p>!<p>三</p></p><p>nothing</p>\n",
    );
}
