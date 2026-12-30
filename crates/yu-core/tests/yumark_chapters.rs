#![cfg(feature = "syntax")]
//! Resolve a chapter once, then draw it at each request in the parent.
use std::{fs, path::PathBuf};
use yu_core::effect::nominal::syntax::{
    Cause, Diagnostic, ModuleError, Prelude,
    script::{Host, ManuscriptSession, RunError, Script},
};

#[path = "yumark_chapters/deferred.rs"]
mod deferred;
#[path = "yumark_chapters/mark.rs"]
mod mark;
#[path = "yumark_chapters/notes.rs"]
mod notes;
#[path = "yumark_chapters/references.rs"]
mod references;

const FORMAT: &str = "use std::yumark::format::*\nuse std::yumark::html::*\n";
const DRAW: &str = "say ((html {tag:0,}).render (manuscript::get()))\n";
const SEND: &str = "emit (manuscript::get())\n...\n";

struct Book(PathBuf);

impl Book {
    fn new(name: &str) -> Self {
        let dir = std::env::temp_dir().join(format!("yumark-{name}-{}", std::process::id()));
        fs::create_dir(&dir).unwrap();
        Self(dir)
    }

    fn write(&self, file: &str, src: &str) {
        let path = self.0.join(file);
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(path, src).unwrap();
    }

    fn compile(&self, src: &str) -> Result<Script, Diagnostic> {
        Prelude::standard()
            .unwrap()
            .compile_at(src.into(), Some(&self.0.join("main.yu")), false)
    }

    fn error(&self, src: &str) -> Diagnostic {
        self.compile(src).err().expect("expected chapter error")
    }
}

impl Drop for Book {
    fn drop(&mut self) {
        fs::remove_dir_all(&self.0).unwrap();
    }
}

fn output(script: &Script, args: &[String]) -> String {
    let mut out = Vec::new();
    script
        .run_with_args(&mut out, 512, Host::Native, args)
        .unwrap();
    String::from_utf8(out).unwrap()
}

#[test]
fn typeset_can_define_renderers_without_installing_a_manuscript_reader() {
    let book = Book::new("renderer");
    let preamble = "use std::yumark::format::*\nuse std::yumark::typeset::*\n";
    let script = book.compile(&format!("{preamble}say \"ready\"")).unwrap();
    assert_eq!(output(&script, &["--html".into()]), "ready\n");
    assert!(matches!(
        book.error(&format!("{preamble}say manuscript::get()")).cause,
        Cause::Unknown(name) if name == "manuscript"
    ));
}

#[test]
fn malformed_font_metric_fails_before_table_validation() {
    std::thread::Builder::new()
        .stack_size(32 * 1024 * 1024)
        .spawn(|| {
            let script = Book::new("metric")
                .compile("use std::yumark::format::*\nuse std::yumark::typeset::*\noutput (manuscript::get())\n...\n本文")
                .unwrap();
            let mut args = vec![String::from("--flow"), String::new()];
            args.extend(vec!["0".to_string(); 33]);
            args.push("1_0".into());
            let result = script.run_with_args(&mut Vec::new(), 512, Host::Native, &args);
            assert!(matches!(result, Err(RunError::Abort(s)) if &*s == "invalid metric"));
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
fn book_order_is_the_reading_order_and_each_format_keeps_every_paragraph() {
    let file = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../examples/yumark_book/main.yu");
    let script = Prelude::standard()
        .unwrap()
        .compile_at(
            fs::read_to_string(&file).unwrap().into(),
            Some(&file),
            false,
        )
        .unwrap();
    let paragraphs = [
        "紙面を分ける",
        "第一章　段を作る",
        "一ページを二段に分ける。一段には六行が入る。",
        "第二章　紙をめくる",
        "二段を合わせて十二行になる。次の行は次のページへ送る。",
    ];
    let html = paragraphs.map(|p| format!("<p>{p}</p>")).concat() + "\n";
    let paper = paragraphs.map(|p| format!("{}\n{p}\n", p.len())).concat();
    assert_eq!(output(&script, &[]), html);
    assert_eq!(output(&script, &["paper".into()]), paper);
}

#[test]
fn missing_yumark_body_in_a_chapter_keeps_the_chapter_source_and_multiline_arguments() {
    let book = Book::new("indent");
    let entry = "mod chapter;\nsay 1";
    book.write("chapter.yu", "...\n\\f\n    {題}:\n次の段落");
    let error = book.error(entry);
    assert_eq!(
        error.source.as_deref(),
        Some(book.0.join("chapter.yu").as_path())
    );
    let excerpt = error.excerpt(entry).unwrap();
    assert!(excerpt.contains("3 |     {題}:"), "{excerpt}");
    assert!(excerpt.contains("4 | 次の段落"), "{excerpt}");
    let message = error.yumark_body_message(false).unwrap();
    assert!(message.contains("字下げ"), "{message}");
    assert!(
        message.contains("\n    \\f\n        {題}:\n            本文"),
        "{message}"
    );
}

#[test]
fn qualified_commands_use_the_chapter_namespace_before_the_string_argument() {
    let book = Book::new("qualified");
    let src = format!(
        "{FORMAT}mod chapter;\n{DRAW}...\n{}",
        r"先に\chapter::odd;、次に\chapter::inner::title:key;。"
    );
    book.write(
        "chapter.yu",
        "our odd = \"補題\"\npub mod inner:\n    pub title x = x",
    );
    assert_eq!(
        output(&book.compile(&src).unwrap(), &[]),
        "<p>先に補題、次にkey。</p>\n"
    );
    book.write("chapter.yu", "my odd = \"非公開\"");
    assert_eq!(book.error(&src).cause, Cause::Unknown("odd".into()));
    assert!(matches!(
        book.error(&src.replace("::odd;", "::;")).cause,
        Cause::Syntax
    ));
}

#[test]
fn chapter_routes_are_equivalent_to_importing_the_public_chapter() {
    let book = Book::new("route");
    book.write("author/title/section_n.yu", &format!("{SEND}a < b"));
    let modules = "mod author:\n    pub mod title:\n        pub mod section_n;\n";
    for (import, body) in [
        ("", r"\embed author/title::section_n"),
        ("", r"\embed(author/title::section_n)"),
        ("", r"\embed:author/title::section_n"),
        ("use author/title::section_n\n", r"\embed(section_n)"),
        ("use author/title::section_n as last\n", r"\embed:last;"),
    ] {
        let src = format!("{FORMAT}{modules}{import}{DRAW}...\n{body}");
        assert_eq!(
            output(&book.compile(&src).unwrap(), &[]),
            "<p>a &lt; b</p>\n"
        );
        let hidden = src.replace("pub mod section_n", "my mod section_n");
        assert_eq!(
            book.error(&hidden).cause,
            Cause::Unknown("section_n".into())
        );
    }
}

#[test]
fn sending_is_lazy_and_nested_uses_run_again_at_each_draw() {
    let book = Book::new("nested");
    book.write("intro.yu", &format!("{SEND}一\n\\embed(mod leaf)"));
    book.write(
        "leaf.yu",
        &format!("my word () = {{say \"leaf\"; \"X\"}}\n{SEND}二 \\word();"),
    );
    let body = "...\n\\my word = \"outer\";\n\\embed(mod intro)\n\\word;\n\\embed:intro";
    let unused = book.compile(body).unwrap();
    assert_eq!(output(&unused, &[]), "");
    let src = format!("{FORMAT}say \"start\"\n{DRAW}{DRAW}{body}");
    let script = book.compile(&src).unwrap();
    let once = "leaf\nleaf\n<p>一</p><p>二 X</p><p>outer</p><p>一</p><p>二 X</p>\n";
    assert_eq!(output(&script, &[]), format!("start\n{once}{once}"));
}

#[test]
fn a_closed_chapter_formula_rebinds_and_still_checks_new_expressions_in_the_child() {
    let book = Book::new("edits");
    let src = format!("{FORMAT}use std::yumark::math::*\n{DRAW}...\n\\embed(mod chapter)");
    let mut session = ManuscriptSession::new(&book.0.join("main.yu"), "html", "site");
    for (name, hit) in [("x", false), ("y", true)] {
        book.write("chapter.yu", &format!("{SEND}${name}$"));
        let (edited, reused) = session.compile(src.as_str().into(), |_| {}).unwrap();
        assert_eq!(reused, hit);
        let result = output(edited, &[]);
        assert!(result.contains(&format!("<mi>{name}</mi>")));
        assert_eq!(result, output(&book.compile(&src).unwrap(), &[]));
    }
    let invalid = format!("{SEND}\\unknown;");
    book.write("chapter.yu", &invalid);
    let diagnostic = book.error(&src);
    let incremental = session.compile(src.as_str().into(), |_| {}).err().unwrap();
    assert_eq!(incremental, diagnostic);
    assert_eq!(diagnostic.cause, Cause::Unknown("unknown".into()));
    assert_eq!(
        diagnostic.source.as_deref(),
        Some(book.0.join("chapter.yu").as_path())
    );
    assert_eq!(&invalid[diagnostic.range], "unknown");
}

#[test]
fn missing_send_and_cycles_are_diagnosed_without_running_the_book() {
    let book = Book::new("failures");
    let src = format!("{FORMAT}{DRAW}...\n\\embed(mod child)");
    book.write("child.yu", "...\nunused");
    assert_eq!(book.error(&src).cause, Cause::Unknown("emit".into()));
    let scoped = "...\n\\my x = 1;\n\\embed(mod child)";
    assert_eq!(book.error(scoped).cause, Cause::Unknown("emit".into()));
    book.write("child.yu", &format!("{SEND}\\embed(mod child)"));
    assert!(
        matches!(book.error(&src).cause, Cause::ModuleLoad(e) if matches!(*e, ModuleError::Cycle(_)))
    );
}

#[test]
fn bare_routes_end_at_the_newline_and_keep_ordinary_identifiers() {
    let book = Book::new("bare");
    book.write("chapter1.yu", &format!("{SEND}First"));
    let body = "  \\embed mod chapter1\r\n\\embed\tchapter1\r\n\\import:second;";
    let src = format!("{FORMAT}my import s = s\n{DRAW}...\n{body}");
    assert_eq!(
        output(&book.compile(&src).unwrap(), &[]),
        "<p>First</p><p>First</p><p>second</p>\n"
    );
    let missing = src.replace("mod chapter1", "mod ");
    assert_eq!(book.error(&missing).cause, Cause::Syntax);
}

#[test]
fn render_sites_and_formula_literals_refer_to_the_revision_that_was_read() {
    let book = Book::new("sites");
    let format = include_str!("fixtures/yumark_sites.yu").replace("= escape s", "= f.site + s");
    let text = format!(
        "{format}\nsay ((html {{site:\"\",}}).render (manuscript::get()))\n...\n親\n\\embed mod intro"
    );
    let intro = format!("{SEND}子\n\n$\"語\"$");
    book.write("intro.yu", &intro);
    let mut strings = Vec::new();
    let script = Prelude::standard()
        .unwrap()
        .compile_with_math_literals(text.into(), &book.0.join("main.yu"), "html", "site", |s| {
            strings.push(s.to_string())
        })
        .unwrap();
    book.write("intro.yu", "changed");
    assert_eq!(strings, ["語"]);
    let files = script.render_sources();
    assert_eq!(files.len(), 1);
    assert_eq!(&*files[0], book.0.join("intro.yu"));
    assert_eq!(files[0].text(), intro);
    let start = intro.find('子').unwrap();
    let html = output(&script, &[]);
    assert!(
        html.contains(&format!("text:{start}:{}:1子", start + '子'.len_utf8())),
        "{html}"
    );
}

#[test]
fn the_entry_namespace_takes_precedence_over_bundled_programs() {
    let book = Book::new("local-std");
    let text = "use std::yumark::article::*\nmod std:\n    pub mod yumark:\n        pub mod article:\n            pub title = \"local\"\nsay title";
    assert_eq!(output(&book.compile(text).unwrap(), &[]), "local\n");
}

#[test]
fn the_article_template_and_math_library_share_one_private_initialization() {
    let book = Book::new("libraries");
    let src = "use std::yumark::format::*\nuse std::yumark::article::*\nuse std::yumark::typeset::*\nuse std::yumark::article::*\nmy title = \"local\"\nsay title\nsay (a4 {} 42 1).chars.show";
    assert_eq!(output(&book.compile(src).unwrap(), &[]), "local\n42\n");
    assert_eq!(
        book.error(&format!("{src}\nsay headline")).cause,
        Cause::Unknown("headline".into())
    );
}

#[test]
fn chapter_and_section_resets_keep_independent_figure_and_table_counters() {
    let src = r#"use std::yumark::format::*
use std::yumark::typeset::*
my chart key = figure key "図版" (grid [["a"]])
my data_table key = tabular key "記録" (grid [["b"]])
output (manuscript::get())
...
\chapter("c", "初め")

\subsection("s", "測定")

\chart("a")

\data_table("b")

\chart("c2")

\subsection("t", "再測定")

\chart("d")

\chapter("e", "結び")

\data_table("f")

"#;
    // Compiling the complete typesetting library in debug mode needs
    // the same stack allowance as the native math_pdf entry point.
    let commands = std::thread::Builder::new()
        .stack_size(32 * 1024 * 1024)
        .spawn(move || {
            let book = Book::new("numbering");
            output(&book.compile(src).unwrap(), &["--html".into()])
        })
        .unwrap()
        .join()
        .unwrap();
    let headings: Vec<_> = commands
        .lines()
        .filter_map(|line| line.strip_prefix("heading "))
        .collect();
    assert_eq!(
        headings,
        [
            "1　初め",
            "1.1　測定",
            "図1.1.1",
            "表1.1.1",
            "図1.1.2",
            "1.2　再測定",
            "図1.2.1",
            "2　結び",
            "表2.1",
        ]
    );
}

#[test]
fn each_revision_relinks_paths_but_reuses_the_code_for_independent_file_slots() {
    let book = Book::new("slots");
    let format = include_str!("fixtures/yumark_sites.yu").replace("= escape s", "= f.site + s");
    let src = format!(
        "{format}\nsay \"tick\"\nsay ((html {{site:\"\",}}).render (manuscript::get()))\n...\n\\embed mod intro\n\\embed mod back\n\\embed intro"
    );
    let entry = book.0.join("main.yu");
    let mut session = ManuscriptSession::new(&entry, "html", "site");
    book.write("intro.yu", &format!("{SEND}前\n\\embed mod nested"));
    book.write("back.yu", &format!("{SEND}後"));
    for (body, hit) in [
        ("一", false),
        ("二つ", true),
        ("三\n\n四", false),
        ("五\n\n六", true),
    ] {
        book.write("nested.yu", &format!("{SEND}{body}"));
        let (edited, reused) = session.compile(src.as_str().into(), |_| {}).unwrap();
        assert_eq!(reused, hit);
        let cold = Prelude::standard()
            .unwrap()
            .compile_with_render_sites(src.as_str().into(), &entry, "html", "site")
            .unwrap();
        assert_eq!(edited.render_sources(), cold.render_sources());
        let result = output(edited, &[]);
        assert_eq!(result, output(&cold, &[]));
        assert_eq!(result.matches("tick").count(), 1);
        assert_eq!(result.matches('前').count(), 2);
        assert_eq!(result.matches('後').count(), 1);
        assert_eq!(result.matches(body.chars().next().unwrap()).count(), 2);
    }
    book.write("nested/mod.yu", SEND);
    let diagnostic = session.compile(src.as_str().into(), |_| {}).err().unwrap();
    assert!(
        matches!(diagnostic.cause, Cause::ModuleLoad(e) if matches!(*e, ModuleError::Conflict(..)))
    );
    fs::remove_file(book.0.join("nested/mod.yu")).unwrap();
    book.write("nested.yu", &format!("say \"added\"\n{SEND}五\n\n六"));
    let (script, reused) = session.compile(src.into(), |_| {}).unwrap();
    assert!(!reused);
    assert_eq!(output(script, &[]).matches("added").count(), 1);
}

#[test]
fn each_chapter_selects_its_own_inline_dictionary_for_the_parent_format() {
    let book = Book::new("typed");
    book.write(
        "names.yu",
        &format!("my item = \"a < b\"\n{SEND}式　\\item;"),
    );
    book.write("numbers.yu", &format!("my item = 3\n{SEND}値　\\item;"));
    let src = format!(
        r#"{FORMAT}impl RenderInline html int:
    type effects = []
    our f.render_inline n = n.show
{DRAW}...
\embed mod names
\embed mod numbers"#
    );
    assert_eq!(
        output(&book.compile(&src).unwrap(), &[]),
        "<p>式　a &lt; b</p><p>値　3</p>\n"
    );
}

#[test]
fn in_memory_chapters_use_the_same_search_and_never_read_a_missing_file_from_disk() {
    use std::{collections::HashMap, sync::Arc};
    let book = Book::new("memory");
    let root = book.0.join("main.yu");
    let child = book.0.join("chapter.yu");
    let alt = book.0.join("main/chapter/mod.yu");
    let src: Arc<str> = format!("{FORMAT}{DRAW}...\n\\embed mod chapter").into();
    let mut files = HashMap::from([(root.clone(), src.clone())]);
    let mut session = ManuscriptSession::new(&root, "html", "site");
    let mut render = |files: &HashMap<PathBuf, Arc<str>>| {
        session
            .compile_with_sources(src.clone(), files, |_| {})
            .map(|(s, reused)| (output(s, &[]), reused))
    };
    book.write("chapter.yu", &format!("{SEND}disk"));
    assert!(
        matches!(render(&files).unwrap_err().cause, Cause::ModuleLoad(e) if matches!(*e, ModuleError::Missing(..)))
    );
    for (word, reused) in [("甲", false), ("乙", true)] {
        let text = format!("{SEND}{word}");
        files.insert(child.clone(), text.clone().into());
        book.write("chapter.yu", &text);
        assert_eq!(
            render(&files).unwrap(),
            (output(&book.compile(&src).unwrap(), &[]), reused)
        );
    }
    files.insert(alt.clone(), format!("{SEND}other").into());
    assert!(
        matches!(render(&files).unwrap_err().cause, Cause::ModuleLoad(e) if matches!(*e, ModuleError::Conflict(..)))
    );
    files.remove(&alt);
    files.insert(child.clone(), format!("{SEND}\\embed mod main").into());
    assert!(
        matches!(render(&files).unwrap_err().cause, Cause::ModuleLoad(e) if matches!(*e, ModuleError::Cycle(_)))
    );
    files.insert(child.clone(), format!("{SEND}\\unknown;").into());
    assert_eq!(
        render(&files).unwrap_err().source.as_deref(),
        Some(child.as_path())
    );
    files.insert(child, format!("{SEND}復帰").into());
    assert!(render(&files).unwrap().0.contains("復帰"));
}

#[test]
fn plain_paragraphs_move_across_chapter_calls_and_keep_their_render_sites() {
    let book = Book::new("prose");
    let entry = book.0.join("main.yu");
    let child = book.0.join("one.yu");
    let mut files = std::collections::HashMap::new();
    let header =
        include_str!("fixtures/yumark_sites.yu").replace("= escape s", "= f.site + escape s");
    let mut session = ManuscriptSession::new(&entry, "html", "site");
    let mut check = |before: &str, between: &str, after: &str, body: &str, hit: bool| {
        let src = format!(
            "{header}\nsay ((html {{site:\"\",}}).render (manuscript::get()))\n\n...\n\n{before}\\embed mod one\n{between}\\embed one\n{after}"
        );
        let chapter = format!("my echo s = {{ say s; s }}\n{SEND}{body}");
        files.insert(child.clone(), chapter.clone().into());
        book.write("one.yu", &chapter);
        let (edited, reused) = session
            .compile_with_sources(src.as_str().into(), &files, |_| {})
            .unwrap();
        assert_eq!(reused, hit, "{src}");
        let cold = Prelude::standard()
            .unwrap()
            .compile_with_render_sites(src.as_str().into(), &entry, "html", "site")
            .unwrap();
        assert_eq!(edited.render_sources(), cold.render_sources());
        let actual = output(edited, &[]);
        assert_eq!(actual, output(&cold, &[]));
        assert_eq!(actual.matches("tick\n").count(), 2);
    };
    let fixed = "甲\\echo(\"tick\")。\n\n乙";
    check("", "", "", fixed, false);
    check(
        "前\n\n",
        "中一\n\n中二\n\n",
        "最後",
        "🐈\n\n甲\\echo(\"tick\")。",
        true,
    );
    check("", "", "", fixed, true);
    // A single block does not invoke the blocks dictionary.
    check("", "", "", "甲\\echo(\"tick\")。", false);
}

#[test]
fn article_accepts_new_paragraphs_without_rechecking_the_preamble() {
    std::thread::Builder::new()
        .stack_size(32 * 1024 * 1024)
        .spawn(|| {
            let book = Book::new("prose-article");
            let entry = book.0.join("main.yu");
            let mut session = ManuscriptSession::new(&entry, "paper", "site");
            let prefix = "use std::mark::format::*\nuse std::mark::typeset::*\n\
                use std::mark::article::*\nwrite_article manuscript::get()\n\n...\n\n";
            let original = "#:first はじめに\n#:next 次へ";
            let edited = "#:first はじめに\nテスト\n\n次。\n\n#:next 次へ\n最後。";
            for (i, body) in [original, edited, original].into_iter().enumerate() {
                let src = format!("{prefix}{body}");
                let (script, reused) = session.compile(src.as_str().into(), |_| {}).unwrap();
                assert_eq!(reused, i != 0);
                let cold = Prelude::standard()
                    .unwrap()
                    .compile_with_render_sites(src.as_str().into(), &entry, "paper", "site")
                    .unwrap();
                let args = &["--html".into()];
                assert_eq!(output(script, args), output(&cold, args));
            }
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
fn a_format_without_text_can_still_draw_only_blocks() {
    let book = Book::new("blocks-only");
    let entry = book.0.join("main.yu");
    let mut session = ManuscriptSession::new(&entry, "html", "site");
    let src = r#"use std::yumark::format::*
struct html {tag:int}
impl Format html:
    type inline = str
    type block = str
impl RenderBlock html str:
    type effects = []
    our f.render_block s = s
impl RenderBlock html (blocks str):
    type effects = []
    our f.render_block xs = xs.items.join "|"
my word = "A"
say ((html {tag:0,}).render (manuscript::get()))

...

\word;

\word;"#;
    let (script, _) = session.compile(src.into(), |_| {}).unwrap();
    assert_eq!(output(script, &[]), "A|A\n");
    let text = format!("{src}\n\n本文");
    let error = session.compile(text.as_str().into(), |_| {}).err().unwrap();
    assert_eq!(error, book.error(&text));
}

#[test]
fn list_item_is_a_scoped_call_with_an_inline_body_and_a_sibling_ordinal() {
    let book = Book::new("list-calls");
    let source = r#"my list_item info body =
    my value = body:html {tag:0,}
    info.depth.show + info.kind + info.number.show + info.first.show + ":" + value
my label = "ok"

...

9. first
   continuation
   - inside \label;
   - second
1. end

1. reset"#;
    let source = format!("{FORMAT}{DRAW}{source}");
    let script = book.compile(&source).unwrap();
    assert_eq!(
        output(&script, &[]),
        "<p>1.9true:first\ncontinuation</p><p>2-1false:inside ok</p><p>2-2false:second</p><p>1.10false:end</p><p>1.1true:reset</p>\n"
    );
}

#[test]
fn repeated_formula_runs_keep_each_site_and_intervening_computation() {
    std::thread::Builder::new()
        .stack_size(32 << 20)
        .spawn(|| {
            let book = Book::new("formula-runs");
            let entry = book.0.join("main.yu");
            let mut session = ManuscriptSession::new(&entry, "paper", "site");
            let prefix = "use std::mark::format::*\nuse std::mark::typeset::*\n\
                use std::mark::article::*\nmy echo s = { say \"called\"; s }\n\
                write_article manuscript::get()\n\n...\n\n";
            for (i, (gap, value)) in [("", "x"), ("前文\n\n🐈\n\n", "y^3"), ("", "x")]
                .iter()
                .enumerate()
            {
                let source = format!(
                    "{prefix}最初 $a$ と $b$。\n\n$$a+1$$\n\n{gap}\
                    後ろ \\echo(\"tick\")。\n\n次 ${value}$ と $c$。\n\n$$b+2$$\n\n\
                    本文 $b$ と $a$。\n\n$$y+3$$\n\n最後 $z$ と $t$。\n\n\
                    和 $x$、積 $y$、差 $z$、商 $w$。\n\n\
                    間 $a$、$b$ \\echo(\"more\") の後に $c$、$d$、$e$。\n\n\
                    壱 $g$、弐 ${value}$、参 $i$、肆 $j$。"
                );
                let (script, reused) = session.compile(source.as_str().into(), |_| {}).unwrap();
                assert_eq!(reused, i != 0);
                let cold = Prelude::standard()
                    .unwrap()
                    .compile_with_render_sites(source.as_str().into(), &entry, "paper", "site")
                    .unwrap();
                assert!(script.control_words() < cold.control_words());
                let args = &["--html".into()];
                let actual = output(script, args);
                assert_eq!(actual, output(&cold, args));
                assert_eq!(actual.matches("called\n").count(), 2);
            }
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
fn short_mixed_paragraphs_keep_independent_sites_across_edits_and_local_styles() {
    std::thread::Builder::new()
        .stack_size(32 << 20)
        .spawn(|| {
            let book = Book::new("inline-siblings");
            let entry = book.0.join("main.yu");
            let mut session = ManuscriptSession::new(&entry, "paper", "site");
            let prefix = "use std::mark::format::*\nuse std::mark::typeset::*\n\
                use std::mark::article::*\nuse std::mark::print::*\n\
                my echo s = { say \"side\"; s }\n\
                write_article manuscript::get()\n\n...\n\n";
            for (revision, word) in ["word", "長い本文", "word"].into_iter().enumerate() {
                let mut source = prefix.to_string();
                for i in 0..12 {
                    // Each text/math pair shares a dictionary with its
                    // siblings. The embedded call is always evaluated.
                    source.push_str(&format!("Row {i} $ {i} $ \\echo(\"item\") {word}.\n\n"));
                    if i == 6 {
                        source.push_str("\\strong[bold $a$ and $b$.]\n\n$$a=b$$\n\n");
                    }
                }
                let (script, reused) = session.compile(source.as_str().into(), |_| {}).unwrap();
                assert_eq!(reused, revision > 0);
                let cold = Prelude::standard()
                    .unwrap()
                    .compile_with_render_sites(source.as_str().into(), &entry, "paper", "site")
                    .unwrap();
                let args = &["--html".into()];
                let actual = output(script, args);
                assert_eq!(actual, output(&cold, args));
                assert_eq!(actual.matches("side\n").count(), 12);
                assert!(script.control_words() < cold.control_words());
            }
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
fn printing_prose_once_shares_code_and_preserves_fixed_blocks() {
    std::thread::Builder::new()
        .stack_size(32 << 20)
        .spawn(|| {
            let book = Book::new("cold-prose");
            let entry = book.0.join("main.yu");
            let prefix = "use std::mark::format::*\nuse std::mark::typeset::*\n\
                use std::mark::ams::*\nmy echo s = { say \"once\"; s }\n\
                write_article manuscript::get()\n\n...\n\n";
            let lib = Prelude::standard().unwrap();
            let measure = |count| {
                let mut src = format!("{prefix}#:first Intro\n\n");
                for i in 0..count {
                    if i == count / 2 {
                        src.push_str("Before \\echo(\"tick\") and $x+1$.\n\n");
                    }
                    src.push_str(&format!("Row {i} 日本語.\n\n"));
                }
                let mut words = None;
                lib.run_entry(
                    src.as_str().into(),
                    Some(&entry),
                    true,
                    |script, literals| {
                        assert!(literals.is_some());
                        words = Some(script.control_words());
                        let html = output(script, &["--html".into()]);
                        assert_eq!(html.matches("once\n").count(), 1);
                        let mut rest = html.as_str();
                        for i in 0..count {
                            if i == count / 2 {
                                rest = rest.split_once("tick").unwrap().1;
                            }
                            rest = rest.split_once(&format!("Row {i} 日本語.")).unwrap().1;
                        }
                        Ok(vec![])
                    },
                )
                .unwrap();
                words.unwrap()
            };
            assert_eq!(measure(8), measure(80));
        })
        .unwrap()
        .join()
        .unwrap();
}
