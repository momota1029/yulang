//! Compile a suspended inline sequence using ordinary Yulang functions and roles.
use super::*;
use yu_core::effect::nominal::syntax::yumark::{InlineStep, fold_inline};

const DOC: &str = include_str!("../../../../examples/yumark_inline_tree.yu");
const HTML: (&str, &str) = ("html_parts", "() -> [ask, joined, log, read] str");
const PAPER: (&str, &str) = ("paper_parts", "() -> [ask, read] int");

fn output(src: &str, expected: &str) {
    let mut out = Vec::new();
    compile(src).run(&mut out, 128).unwrap();
    assert_eq!(out, expected.as_bytes());
}

// Test adapter for the three suspended bindings in the example.
// Give each join a binding so that a large tree doesn't have to pass
// through the surface parser as a single nested expression.
fn document(names: &[&str]) -> String {
    let mut code = String::new();
    let mut i = 0;
    let root = fold_inline(names, |step| -> Result<String, ()> {
        match step {
            InlineStep::Leaf(name) => Ok(name.to_string()),
            InlineStep::Join(l, r) => {
                let name = format!("part{i}");
                i += 1;
                code.push_str(&format!("my {name} = branch {l} {r}\n"));
                Ok(name)
            }
        }
    })
    .unwrap()
    .unwrap();
    DOC.replace(
        "my doc = branch a: branch b c",
        &format!("{code}my doc = {root}"),
    )
}

#[test]
fn odd_remainders_go_right_and_joins_follow_both_children() {
    for src in [DOC, &document(&["a", "b", "c"])] {
        check(src, &[HTML, PAPER]);
        output(
            src,
            "ready\nask\nlog\nread\n(43|C)\n(A|(43|C))\n(A|(43|C))\nask\nread\n44\n",
        );
    }
    let five = document(&["a", "b", "c", "a", "b"]);
    check(&five, &[HTML, PAPER]);
    output(
        &five,
        concat!(
            "ready\nask\nlog\n(A|43)\nread\nask\nlog\n(A|43)\n",
            "(C|(A|43))\n((A|43)|(C|(A|43)))\n((A|43)|(C|(A|43)))\nask\nread\nask\n87\n"
        ),
    );
}

#[test]
fn only_sequences_with_two_or_more_leaves_require_join() {
    let without_join = |src: &str| {
        let (start, rest) = src.split_once("impl JoinInline html html_pair:").unwrap();
        let (_, end) = rest.split_once("my html_pack").unwrap();
        format!("{start}my html_pack{end}")
    };
    let single = without_join(&document(&["b"]));
    check(
        &single,
        &[
            ("html_parts", "() -> [ask, log] str"),
            ("paper_parts", "() -> [ask] int"),
        ],
    );
    output(&single, "ready\nask\nlog\n43\nask\n42\n");
    reject(
        &without_join(&document(&["a", "b"])),
        Cause::Unknown("JoinInline".into()),
    );
}

#[test]
fn a_resumption_repeats_only_the_remaining_work() {
    let (before, _) = DOC.split_once("say \"ready\"").unwrap();
    let src = format!("{before}say (handle (html_parts()))");
    output(
        &src.replace("handle:k 42", "handle k(42) + handle k(3)"),
        "ask\nlog\nread\n(43|C)\n(A|(43|C))\nlog\nread\n(4|C)\n(A|(4|C))\n(A|(43|C))(A|(4|C))\n",
    );
    output(&src.replace("handle:k 42", "\"stop\""), "ask\nstop\n");
}

fn reject(src: &str, want: Cause) {
    let lib = Prelude::standard().unwrap();
    for err in [
        lib.compile_script(src.into()).err(),
        lib.inspect_script(src.into()).err(),
    ] {
        assert_eq!(err.expect(src).cause, want);
    }
}

#[test]
fn missing_leaf_is_required_at_use_and_declared_rows_bound_both_kinds_of_body() {
    let incomplete = DOC.replace(
        "impl RenderInline paper formula:\n    type effects = []\n    our p.render_inline x = x.n\n",
        "",
    );
    let html_only = incomplete
        .replace("our paper_parts() = doc paper_pack: paper { id:1, }", "")
        .replace("say:handle paper_parts()", "");
    check(&html_only, &[HTML]);
    output(
        &html_only,
        "ready\nask\nlog\nread\n(43|C)\n(A|(43|C))\n(A|(43|C))\n",
    );
    reject(&incomplete, Cause::Unknown("RenderInline".into()));
    for effect in ["log", "joined"] {
        let declared = format!("type effects = [{effect}]");
        reject(
            &DOC.replace(&declared, "type effects = []"),
            Cause::UndeclaredEffect(effect.into()),
        );
    }
}

#[test]
fn structural_pass_is_linear_in_calls_and_logarithmic_in_depth() {
    for n in [0, 1, 2, 3, 4, 5, 1023, 1024, 1025, 100_000usize] {
        let mut calls = 0;
        let mut next = 0;
        let depth = fold_inline(&(0..n).collect::<Vec<_>>(), |step| -> Result<u32, ()> {
            calls += 1;
            Ok(match step {
                InlineStep::Leaf(&i) => {
                    assert_eq!(i, next);
                    next += 1;
                    0
                }
                InlineStep::Join(l, r) => 1 + l.max(r),
            })
        })
        .unwrap();
        assert_eq!(next, n);
        assert_eq!(calls, n + n.saturating_sub(1));
        assert_eq!(depth, (n > 0).then(|| n.next_power_of_two().ilog2()));
    }
}

#[test]
fn separately_defined_words_share_types_but_keep_their_own_values() {
    let more = concat!(
        "our e = leaf(\\_ -> formula { n:1, })\n",
        "our d = leaf(\\_ -> word { text:\"D\", })\n",
        "my b = leaf",
    );
    let src = document(&["a", "d", "d", "a"])
        .replace("my a = leaf", "our a = leaf")
        .replace("my c = leaf", "our c = leaf")
        .replace("my b = leaf", more)
        .replace("my part", "our part");
    let image = compile(&src);
    let scheme = |name: &str| &image.schemes().iter().find(|(n, _)| n == name).unwrap().1;
    assert!(std::sync::Arc::ptr_eq(scheme("a"), scheme("d")));
    assert!(std::sync::Arc::ptr_eq(scheme("part0"), scheme("part1")));
    // Only the effect differs for c, and only the dictionary key for e.
    for different in ["c", "e"] {
        assert!(!std::sync::Arc::ptr_eq(scheme("a"), scheme(different)));
    }
    let mut out = vec![];
    image.run(&mut out, 128).unwrap();
    assert_eq!(
        out,
        b"ready\n(A|D)\n(D|A)\n((A|D)|(D|A))\n((A|D)|(D|A))\n4\n"
    );
}

#[test]
fn positional_calls_reuse_the_prefix_and_preserve_leaf_values_and_effects() {
    let src = DOC.replace(
        "my doc = branch a: branch b c",
        r#"my d = leaf(\_ -> word { text:"D", })
our left = branch(a, b)
our right = branch(d, b)
our other = branch(a, c)
my doc = branch(left, right)"#,
    );
    let image = compile(&src);
    let scheme = |name: &str| &image.schemes().iter().find(|(n, _)| n == name).unwrap().1;
    assert!(std::sync::Arc::ptr_eq(scheme("left"), scheme("right")));
    assert!(!std::sync::Arc::ptr_eq(scheme("left"), scheme("other")));
    let mut out = Vec::new();
    image.run(&mut out, 128).unwrap();
    assert_eq!(
        out,
        b"ready\nask\nlog\n(A|43)\nask\nlog\n(D|43)\n((A|43)|(D|43))\n((A|43)|(D|43))\nask\nask\n86\n"
    );
}

const QUOTE: &str = r#"role Format 'f:
    type inline
    type block
role RenderInline 'f 'x:
    where 'f: Format(inline = 'i)
    type effects
    our f.render_inline: 'x -> [effects] 'i
struct html { tag:int }
impl Format html:
    type inline = str
    type block = str
impl RenderInline html str:
    type effects = []
    our f.render_inline s = "<span>" + s + "</span>"
"#;

#[test]
fn quotes_suspend_calls_and_project_format_outputs() {
    let src = format!(
        "{QUOTE}{}",
        r#"my make () = { say "eval"; "Hi" }
our doc = '[\make();]
say "ready"
say (doc (html {tag:0,}))
say (doc (html {tag:1,}))
"#
    );
    let ty =
        "'a -> ['e, out] 'b where 'a: RenderInline(str, effects = 'e), 'a: Format(inline = 'b)";
    check(&src, &[("doc", ty)]);
    let expected = "ready\neval\n<span>Hi</span>\neval\n<span>Hi</span>\n";
    output(&src, expected);
    let block = src
        .replace("render_inline", "render_block")
        .replace("RenderInline", "RenderBlock")
        .replace("inline = 'i", "block = 'i")
        .replace("'[\\make();]", "'{ \\make(); }");
    check(
        &block,
        &[(
            "doc",
            &ty.replace("RenderInline", "RenderBlock")
                .replace("inline =", "block ="),
        )],
    );
    output(&block, expected);
}

#[test]
fn text_empty_and_embedded_strings_share_a_renderer() {
    let src = format!(
        "{QUOTE}{}",
        r#"my t = "同"
my fmt = html {tag:0,}
say ('[同] fmt)
say ('[\t;] fmt)
say ('[] fmt)
"#
    );
    output(&src, "<span>同</span>\n<span>同</span>\n<span></span>\n");
}

const JOIN: &str = r#"role JoinInline 'f:
    where 'f: Format(inline = 'i)
    type effects
    our f.join_inline: 'i -> 'i -> [effects] 'i
impl JoinInline html:
    type effects = [out]
    our f.join_inline l r = { say (l + ":" + r); "(" + l + "|" + r + ")" }
"#;

#[test]
fn quoted_branches_share_the_requirement_but_run_in_postorder() {
    let src = format!(
        "{QUOTE}{JOIN}{}",
        r#"my make () = { say "eval"; "B" }
our doc = '[A\make();C]
say "ready"
say (doc (html {tag:0,}))
"#
    );
    let ty = "'a -> ['e, 'e1, 'e2, out] 'b where 'a: RenderInline(str, effects = 'e), 'a: Format(inline = 'b), 'a: RenderInline(str, effects = 'e1), 'a: JoinInline(effects = 'e2)";
    check(&src, &[("doc", ty)]);
    output(
        &src,
        "ready\neval\n<span>B</span>:<span>C</span>\n<span>A</span>:(<span>B</span>|<span>C</span>)\n(<span>A</span>|(<span>B</span>|<span>C</span>))\n",
    );
}

#[test]
fn two_projected_arguments_are_checked_even_outside_a_quote() {
    let src =
        format!("{QUOTE}{JOIN}my f x = x.join_inline \"a\"\nsay (f (html {{tag:0,}}) \"b\")\n");
    output(&src, "a:b\n(a|b)\n");
    for bad in [
        src.replace("\"a\"", "1"),
        src.replace("\"b\"", "1"),
        format!(
            "{QUOTE}{}3\n",
            JOIN.split("= { say").next().unwrap().to_owned() + "= "
        ),
    ] {
        let e = Prelude::standard()
            .unwrap()
            .compile_script(bad.clone().into())
            .err()
            .unwrap_or_else(|| panic!("{bad}"));
        assert_eq!(e.cause, Cause::InconsistentTypes, "{bad}");
    }
}

#[test]
fn paragraph_uses_the_inline_projection_as_the_block_key() {
    let header = format!(
        "{QUOTE}{JOIN}{}",
        r#"role RenderBlock 'f 'x:
    where 'f: Format(block = 'b)
    type effects
    our f.render_block: 'x -> [effects] 'b
impl RenderBlock html str:
    type effects = []
    our f.render_block s = "<p>" + s + "</p>"
my eq = "eq"
"#
    );
    let src = format!("{header}our doc = '{{hi}}\nsay (doc (html {{tag:0,}}))");
    check(
        &src,
        &[(
            "doc",
            "'a -> ['e, 'e1] 'b where 'a: RenderInline(str, effects = 'e), 'a: Format(inline = 'c), 'a: RenderBlock('c, effects = 'e1), 'a: Format(block = 'b)",
        )],
    );
    output(&src, "<p><span>hi</span></p>\n");
    output(&src.replace("{hi}", "{ \\eq; }"), "<p>eq</p>\n");
    output(
        &src.replace("{hi}", "{前\\eq;後}"),
        "<span>eq</span>:<span>後</span>\n<span>前</span>:(<span>eq</span>|<span>後</span>)\n<p>(<span>前</span>|(<span>eq</span>|<span>後</span>))</p>\n",
    );
}

const BLOCKS: &str = include_str!("../../../../examples/yumark_blocks.yu");
const TEXT: &str = "行間と余白\n\n0 < x && x < 1";
const MULTI: &str = "'a -> ['e, 'e1, 'e2] 'b where 'a: RenderInline(str, effects = 'e), 'a: Format(inline = 'c), 'a: RenderBlock(blocks 'b, effects = 'e2), 'a: Format(block = 'b), 'a: RenderBlock('c, effects = 'e1)";

#[test]
fn paragraphs_share_requirements_and_collect_the_chosen_formats_results() {
    let expected = [
        ("doc", MULTI),
        ("layout", "() -> flow_box"),
        ("web", "() -> str"),
    ];
    check(BLOCKS, &expected);
    output(
        BLOCKS,
        "<p>行間と余白</p><p>0 &lt; x &amp;&amp; x &lt; 1</p>\n[行間と余白, 0 < x && x < 1]\n",
    );
    let header = BLOCKS.split_once("our layout").unwrap().0;
    check(
        &header.replace(TEXT, &vec!["word"; 100].join("\n\n")),
        &[("doc", MULTI)],
    );
}

#[test]
fn empty_block_has_the_projected_element_type_and_no_phantom_paragraph() {
    for text in ["", " \n\n \t"] {
        let src = BLOCKS.replace(TEXT, text);
        check(
            &src,
            &[
                (
                    "doc",
                    "'a -> ['e] 'b where 'a: RenderBlock(blocks 'b, effects = 'e), 'a: Format(block = 'b)",
                ),
                ("layout", "() -> flow_box"),
                ("web", "() -> str"),
            ],
        );
        output(&src, "\n[]\n");
    }
}

const BLOCK_ROLE: &str = r#"role RenderBlock 'f 'x:
    where 'f: Format(block = 'b)
    type effects
    our f.render_block: 'x -> [effects] 'b
"#;

#[test]
fn paragraph_wrapping_and_standalone_effects_precede_the_single_collection() {
    let src = format!(
        "{QUOTE}{BLOCK_ROLE}{}",
        r#"act watch:
    our see: str -> str
my mark (s:str) = {say s; s}
struct blocks 'b {items:list 'b}
impl RenderBlock html str:
    type effects = [out]
    our f.render_block s = mark ("<p>" + s + "</p>")
impl RenderBlock html (blocks str):
    type effects = [watch]
    our f.render_block s = watch::see (s.items.join "")
my doc = '{first

\mark("middle");

last}
our web () = doc (html {tag:0,})
say "ready"
say (catch web(): watch::see x, k -> k ("saw:" + x))
"#
    );
    check(&src, &[("web", "() -> [out, watch] str")]);
    output(
        &src,
        concat!(
            "ready\n<p><span>first</span></p>\nmiddle\n<p>middle</p>\n<p><span>last</span></p>\n",
            "saw:<p><span>first</span></p><p>middle</p><p><span>last</span></p>\n"
        ),
    );
    let empty = src.replace("first\n\n\\mark(\"middle\");\n\nlast", "");
    check(&empty, &[("web", "() -> [watch] str")]);
    output(&empty, "ready\nsaw:\n");
}

#[test]
fn blocks_is_scoped_and_checked_only_when_collecting() {
    let header = format!(
        "{QUOTE}{BLOCK_ROLE}{}",
        r#"impl RenderBlock html str:
    type effects = []
    our f.render_block s = s
mod parts:
    our struct blocks 'b {items:list 'b}
"#
    );
    let call = "\nsay (doc (html {tag:0,}))";
    output(
        &format!("{header}my doc = '{{A}}{call}"),
        "<span>A</span>\n",
    );
    let quote = "my doc = '{A\n\nB}";
    reject(&format!("{header}{quote}"), Cause::Unknown("blocks".into()));
    let imported = format!("{header}use parts::blocks\n");
    reject(
        &format!("{imported}{quote}").replace("items:", "other:"),
        Cause::InconsistentTypes,
    );
    let good = format!(
        "{imported}{}{}{}",
        r#"impl RenderBlock html (blocks str):
    type effects = []
    our f.render_block s = s.items.join "/"
"#,
        quote,
        call
    );
    output(&good, "<span>A</span>/<span>B</span>\n");
    let bad = good
        .replace("blocks str", "blocks int")
        .replace("s.items.join \"/\"", "\"wrong\"");
    reject(&bad, Cause::Unknown("RenderBlock".into()));
    reject(
        &bad.replace("A\n\nB", ""),
        Cause::Unknown("RenderBlock".into()),
    );
}
