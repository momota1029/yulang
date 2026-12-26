use super::*;

#[test]
fn a_user_command_handles_the_named_request_before_its_body() {
    // No typeset or mark prelude. The command has one argument, and the
    // ordinary effect handler chooses what the name denotes in this format.
    let book = Book::new("label-handler");
    let src = r#"use std::yumark::format::*
use std::yumark::html::*
my capture (a:[label] _) = catch a:
    label::named(),k -> capture (k "事実")
    label::posted (name,title),k -> name + title + k ()
    v -> v
my f (d:_ -> [label] _) = {
    my text = capture (d (html {tag:0,}))
    "先頭" + text
}
my r = odd
say r.name
say ((html {tag:0,}).render (manuscript::get()))
...
\f:odd {本文}
"#;
    assert_eq!(
        output(&book.compile(src).unwrap(), &[]),
        "odd\n<p>先頭odd事実<p>本文</p></p>\n"
    );
}

#[test]
fn post_is_a_typed_operation_of_the_declared_name() {
    let book = Book::new("label-post");
    let src = r#"use std::yumark::format::*
my capture (a:[odd] _) = catch a:
    odd::post text,k -> { k (); text }
    v -> "none"
my f _ = "not drawn"
say (capture (odd::post "observed"))
say odd.name
...
\f:odd {本文}
"#;
    assert_eq!(output(&book.compile(src).unwrap(), &[]), "observed\nodd\n");
    let wrong = src.replace("\"observed\"", "1");
    assert_eq!(book.error(&wrong).cause, Cause::InconsistentTypes);
}

#[test]
fn a_reference_named_like_an_enum_keeps_its_own_operation() {
    let book = Book::new("reference-and-enum");
    let src = r#"use std::yumark::format::*
my capture (a:[result] _) = catch a:
    result::post text,k -> { k (); text }
    v -> "none"
my f _ = "not drawn"
my echo s = case result::ok s:
    result::ok text -> text
    result::err _ -> "missing"
say (capture (result::post (echo "visible")))
say result.name
...
\f:result {本文}
"#;
    assert_eq!(
        output(&book.compile(src).unwrap(), &[]),
        "visible\nresult\n"
    );
    assert!(
        book.compile(&src.replace("result::post (echo", "result::missing (echo"))
            .is_err()
    );
}

#[test]
fn declarations_and_registration_have_different_lifetimes() {
    let book = Book::new("label-drop");
    let src = format!(
        "{FORMAT}my ignore _ = \"省略\"\nsay odd.name\n{DRAW}...\n\\ignore:odd {{\\missing;}}"
    );
    // Even an undrawn body must be well scoped.
    assert_eq!(book.error(&src).cause, Cause::Unknown("missing".into()));
    let good = src.replace("\\missing;", "本文");
    assert_eq!(
        output(&book.compile(&good).unwrap(), &[]),
        "odd\n<p>省略</p>\n"
    );
    let twice = format!("{good}\n#:odd 題名");
    let err = book.error(&twice);
    assert_eq!(err.cause, Cause::Duplicate("odd".into()));
    assert_eq!(&twice[err.range], "odd");
}

#[test]
fn chapter_handles_survive_text_edits_but_a_rename_invalidates_the_import() {
    let book = Book::new("label-edits");
    let file = book.0.join("main.yu");
    let child = format!("{SEND}#:section 目標\n本文");
    book.write("child.yu", &child);
    let src = format!(
        "{FORMAT}my heading _ _ title = title\nmy name = child::section.name\n{DRAW}...\n先に\\name;。\n\\embed mod child"
    );
    let mut session = ManuscriptSession::new(&file, "html", "site");
    let (first, reused) = session.compile(src.clone().into(), |_| {}).unwrap();
    assert!(!reused);
    assert!(output(first, &[]).contains("先にsection。"));
    book.write("child.yu", &child.replace("本文", "続き"));
    let (second, reused) = session.compile(src.clone().into(), |_| {}).unwrap();
    assert!(reused);
    assert_eq!(
        output(second, &[]),
        output(&book.compile(&src).unwrap(), &[])
    );
    book.write("child.yu", &child.replace("section", "other"));
    let error = session.compile(src.clone().into(), |_| {}).err().unwrap();
    assert_eq!(error.cause, Cause::Unknown("section".into()));
    let changed = src.replace("section", "other");
    let (last, reused) = session.compile(changed.clone().into(), |_| {}).unwrap();
    assert!(!reused);
    assert!(output(last, &[]).contains("先にother。"));
    assert_eq!(
        output(last, &[]),
        output(&book.compile(&changed).unwrap(), &[])
    );
}

#[test]
fn a_caption_posts_when_the_title_is_drawn_even_if_the_body_is_dropped() {
    let book = Book::new("caption-handler");
    let src = r#"use std::yumark::format::*
use std::yumark::html::*
my capture(a: [label] _) = catch a:
    label::named(), k -> capture k("図")
    label::posted (name, title), k -> name + title + k()
    v -> v
my draw(title: _ -> [label] _, body): str = capture title(html {tag:0,})
my skip(title: _ -> [label] _, body) = body(html {tag:0,})
say skipped.name
say((html {tag:0,}).render(manuscript::get()))
...
\draw:picture[題]{捨てる}
\skip:skipped[捨てる]{本文}
"#;
    assert_eq!(
        output(&book.compile(src).unwrap(), &[]),
        "skipped\n<p>picture図題</p><p><p>本文</p></p>\n"
    );
}

#[test]
fn display_and_row_names_are_file_bindings_at_their_own_source_spans() {
    let book = Book::new("formula-sites");
    let src = r#"use std::yumark::format::*
use std::yumark::typeset::*
say whole.name
say pair.name
say left.name
say right.name
my legacy = "literal"
say legacy
...
$$:whole
x = 1
$$
$$::pair
a = 1 \label:left \
b = 2 \label:right
$$
$$
c = 3 \label("legacy")
$$
"#;
    assert_eq!(
        output(&book.compile(src).unwrap(), &["--html".into()]),
        "whole\npair\nleft\nright\nliteral\n"
    );
    for name in ["whole", "pair", "left", "right"] {
        let twice = src.replace("...\n", &format!("...\n#:{name} 先に宣言\n"));
        let err = book.error(&twice);
        assert_eq!(err.cause, Cause::Duplicate(name.into()));
        assert_eq!(&twice[err.range.clone()], name);
        assert!(err.range.start > twice.find("先に宣言").unwrap());
    }
}

#[test]
fn row_declarations_are_local_to_direct_displays_including_gather() {
    let book = Book::new("formula-boundaries");
    let src = r#"use std::yumark::format::*
use std::yumark::typeset::*
my outside = "quoted"
my local = "nested"
my short = "inline"
my sample = '{
$$:outside
x = 7
$$
$$
c = 4 \label:local
$$
}
say outside
say local
say short
say plain.name
say inner.name
...
$$
c = 2 \label:plain
$$
$$
gather(a=1 \label:inner,b=2)
$$
$x \label:short$
"#;
    assert_eq!(
        output(&book.compile(src).unwrap(), &["--html".into()]),
        "quoted\nnested\ninline\nplain\ninner\n"
    );
}
