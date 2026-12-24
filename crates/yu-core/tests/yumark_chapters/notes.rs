use super::*;

const COMMANDS: &str = r#"my heading n key title = "H" + n.show + title
my subtitle d = "S" + d(html {tag:0,})
my quote d = "Q(" + d(html {tag:0,}) + ")"
my attribution d = "A" + d(html {tag:0,})
my inline_link d address = d(html {tag:0,}) + "@" + address
my mark s = s + "!"
"#;

#[test]
fn subtitle_quote_and_attribution_are_scoped_document_calls() {
    let book = Book::new("notes-calls");
    let body = r#"# 題
: 副 \mark("題")
> 上
> 下 \mark("段")
: [典 \mark("拠")](https://example.org/?a=1&b=2)
次
> 単独

: 本文"#;
    let src = format!("{FORMAT}{COMMANDS}{DRAW}...\n{body}");
    let script = book.compile(&src).unwrap();
    assert_eq!(
        output(&script, &[]),
        concat!(
            "<p>H1題</p><p>S<p>副 題!</p></p>",
            "<p>Q(<p>上\n下 段!</p><p>A<p>典 拠!@https://example.org/?a=1&b=2</p></p>)</p>",
            "<p>次</p><p>Q(<p>単独</p>)</p><p>: 本文</p>\n"
        )
    );
}

#[test]
fn emphasis_and_strong_pass_inline_documents_to_the_manuscript_scope() {
    let book = Book::new("notes-emphasis");
    let src = format!(
        r#"{FORMAT}{COMMANDS}my emph d = "E(" + d(html {{tag:0,}}) + ")"
my strong d = "B(" + d(html {{tag:0,}}) + ")"
{DRAW}...
*強調* and **bold \mark("text")** here."#
    );
    let script = book.compile(&src).unwrap();
    assert_eq!(
        output(&script, &[]),
        "<p>E(強調) and B(bold text!) here.</p>\n"
    );
}

#[test]
fn bare_brackets_keep_delimiters_and_evaluate_contents_in_place() {
    let book = Book::new("notes-brackets");
    let src = format!(
        r#"{FORMAT}{COMMANDS}my wrap d = "<" + d(html {{tag:0,}}) + ">"
{DRAW}...
[text] [] [外[内 \mark("式")]] \wrap[引数] [後]:wrap [名 [注]](target)"#
    );
    let script = book.compile(&src).unwrap();
    assert_eq!(
        output(&script, &[]),
        "<p>[text] [] [外[内 式!]] &lt;引数&gt; &lt;後&gt; 名 [注]@target</p>\n"
    );
}

#[test]
fn markup_keeps_the_source_ranges_of_embedded_names() {
    let book = Book::new("notes-ranges");
    for body in [
        "# 題\r\n: 副 \\unknown;",
        "> 本文\r\n> 次 \\unknown;",
        "> 本文\r\n: [参照 \\unknown;](address)",
        "前 [中 [\\unknown;]] 後",
        "前 `守る \\ignored(1)` 後 \\unknown;",
    ] {
        let src = format!("{FORMAT}{COMMANDS}{DRAW}...\r\n{body}");
        let error = book.error(&src);
        assert_eq!(&src[error.range.clone()], "unknown", "{error:?}");
        assert!(matches!(error.cause, Cause::Unknown(ref name) if name == "unknown"));
    }
}

#[test]
fn inline_code_keeps_literal_source_and_does_not_create_a_link_or_call() {
    let book = Book::new("notes-code");
    let src = format!(
        r#"{FORMAT}{DRAW}...
前`\unknown(2) [x](url) *$n$* // <a&b>`後
`開いたまま
次の行`

`[a] | b`"#
    );
    let script = book.compile(&src).unwrap();
    assert_eq!(
        output(&script, &[]),
        "<p>前<code>\\unknown(2) [x](url) *$n$* // &lt;a&amp;b&gt;</code>後\n`開いたまま\n次の行`</p><p><code>[a] | b</code></p>\n"
    );
}

#[test]
fn inline_code_in_a_link_and_a_quote_resolves_in_the_manuscript_scope() {
    let book = Book::new("notes-code-scope");
    let src = format!(
        r#"{FORMAT}{COMMANDS}my inline_code s = "C(" + s + ")"
{DRAW}...
> `a]b`
: [`ref`](u)"#
    );
    let script = book.compile(&src).unwrap();
    assert_eq!(
        output(&script, &[]),
        "<p>Q(<p>C(a]b)</p><p>A<p>C(ref)@u</p></p>)</p>\n"
    );
}

#[test]
fn html_and_plain_paper_can_render_the_same_literal_code() {
    let book = Book::new("notes-code-both");
    let src = r#"use std::mark::format::*
use std::mark::html::*
use std::mark::paper::*
our build f = f.render manuscript::get()
say:build:html {tag:0,}
say:build(paper {tag:0,}).paragraphs[0]
...
前`<n> & "a" \unknown(2) [x](url)`後"#;
    let script = book.compile(src).unwrap();
    assert_eq!(
        output(&script, &[]),
        concat!(
            "<p>前<code>&lt;n&gt; &amp; \"a\" \\unknown(2) [x](url)</code>後</p>\n",
            "前<n> & \"a\" \\unknown(2) [x](url)後\n"
        )
    );
}
