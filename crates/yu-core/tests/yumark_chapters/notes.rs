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
    ] {
        let src = format!("{FORMAT}{COMMANDS}{DRAW}...\r\n{body}");
        let error = book.error(&src);
        assert_eq!(&src[error.range.clone()], "unknown", "{error:?}");
        assert!(matches!(error.cause, Cause::Unknown(ref name) if name == "unknown"));
    }
}
