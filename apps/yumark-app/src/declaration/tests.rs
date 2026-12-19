use super::*;

fn declarations(source: &str) -> Result<(Vec<Declaration>, Vec<Input>), String> {
    super::declarations(&parse(source)?, source)
}

fn tools(source: &str) -> Result<Vec<Declaration>, String> {
    declarations(source).map(|(tools, _)| tools)
}

#[test]
fn project_struct_and_field_docs_and_exact_registration_ranges() {
    let source = r#"use std::mark::typeset::*
-- 章を追加。
-- 原稿に反映。
pub struct chapter {
    -- 章の題
    title: str,
    count: int, -- 配置順
    draft: bool,
} derives mcp::Input

---
Read the document.
Second line.
---
our struct query {full: bool} derives mcp::Input

-- This function doc is not the public description.
our add_chapter(ch: chapter) = ch.count + 1 -- neither is this
pub inspect (q: query) = q.full

my tools() =
    // mcp::tool "bogus" fake
    mcp::tool "read" inspect
    mcp::tool "add_chapter" add_chapter
"#
    .replace('\n', "\r\n");
    let (declarations, inputs) = declarations(&source).unwrap();
    let [read, add] = &declarations[..] else {
        panic!("{declarations:#?}")
    };
    assert_eq!(inputs.len(), 2);
    assert_eq!(inputs[0].name, "chapter");
    assert_eq!(inputs[0].params, add.params);
    assert_eq!(inputs[1].name, "query");
    assert_eq!(inputs[1].params, read.params);
    for d in &inputs {
        assert_eq!(source[d.derives.clone()].trim(), "derives mcp::Input");
        assert_eq!(d.after_struct, d.derives.end);
    }
    assert_eq!(read.name, "read");
    assert_eq!(read.function, "inspect");
    assert_eq!(read.input, "query");
    assert_eq!(
        read.description.as_ref(),
        "Read the document.\nSecond line."
    );
    assert_eq!(
        read.params.as_ref(),
        [("full".into(), "bool".into(), "".into())]
    );
    assert_eq!(add.name, "add_chapter");
    assert_eq!(add.function, "add_chapter");
    assert_eq!(add.input, "chapter");
    assert_eq!(add.description.as_ref(), "章を追加。\n原稿に反映。");
    assert_eq!(
        add.params.as_ref(),
        [
            ("title".into(), "str".into(), "章の題".into()),
            ("count".into(), "int".into(), "配置順".into()),
            ("draft".into(), "bool".into(), "".into()),
        ]
    );
    assert_eq!(
        &source[read.registration.clone()],
        r#"mcp::tool "read" inspect"#
    );
    assert_eq!(
        &source[add.registration.clone()],
        r#"mcp::tool "add_chapter" add_chapter"#
    );
}

#[test]
fn only_the_outer_tools_body_and_immediately_attached_docs_count() {
    let source = r#"-- unrelated

struct input {title:str} derives mcp::Input
my action(ch:input): str = ch.title
my fake = "my tools = [mcp::tool]"
my local() =
    my tools() = mcp::tool "inner" action
    tools()
// my tools() = mcp::tool "in_comment" action
my other = [mcp::tool "other" action]
"#;
    let (registered, inputs) = declarations(source).unwrap();
    assert!(registered.is_empty());
    assert_eq!(inputs.len(), 1);
    assert_eq!(inputs[0].name, "input");
    let source = format!("{source}my tools() = mcp::tool \"move\" action");
    let declarations = tools(&source).unwrap();
    assert_eq!(declarations.len(), 1);
    assert_eq!(declarations[0].name, "move");
    assert_eq!(declarations[0].description.as_ref(), "");
}

const SAMPLE: &str = r#"struct chapter {title: str} derives mcp::Input
my add(ch: chapter) = ch.title
my tools() = mcp::tool "new" add"#;

#[test]
fn malformed_or_indirect_registrations_cannot_escape_validation() {
    for replacement in [
        r#"other::tool "new" add"#,
        r#"mcp::other "new" add"#,
        r#"mcp::tool "new" other::add"#,
        r#"mcp::tool "new" add()"#,
        r#"mcp::tool "new" (add)"#,
        r#"mcp::tool "new" missing"#,
        r#"mcp::tool "new" add, mcp::tool "new" add"#,
        r#"mcp::tool "new" add, "mcp::tool""#,
        r#"mcp::tool "new" add more"#,
        r#"mcp::tool "bad name" add"#,
        r#"mcp::tool key add"#,
        r#"mcp::tool add"#,
    ] {
        let bad = SAMPLE.replace(r#"mcp::tool "new" add"#, replacement);
        assert!(tools(&bad).is_err(), "{bad}");
    }
    for source in [
        SAMPLE.replace("my tools() =", "my tools ="),
        SAMPLE.replace("my tools() =", "my tools() = wrap"),
        SAMPLE.replace("my tools() =", "my tools(name: str) ="),
        SAMPLE.replace("my tools() =", "my tools() =\n    my x = 1\n   "),
        SAMPLE.replace(
            "my tools() =",
            "my tools() =\n    mcp::tool \"new\" add\n   ",
        ),
        format!("{SAMPLE}\nmy tools = []"),
        format!("{SAMPLE}\nmy add(ch: chapter) = ch.title"),
        format!("{SAMPLE}\nstruct chapter {{n:int}} derives mcp::Input"),
        SAMPLE.replace(
            "my add(ch: chapter) = ch.title",
            "my local() =\n    my add(ch:chapter) = ch.title\n    add",
        ),
    ] {
        assert!(tools(&source).is_err(), "{source}");
    }
}

#[test]
fn only_annotated_local_input_structs_with_explicit_scalar_fields() {
    for param in [
        "()",
        " x",
        "(x)",
        "(x: int)",
        "(x: chapter, y:int)",
        "(x:chapter) y",
        "(x: other::chapter)",
        "({title}:chapter)",
        "(_:chapter)",
        "",
    ] {
        let bad = SAMPLE.replace("(ch: chapter)", param);
        assert!(tools(&bad).is_err(), "{bad}");
    }
    for (from, to) in [
        ("chapter {", "chapter 'a {"),
        ("{title: str}", "(str)"),
        ("title: str", "title: str, title: bool"),
        ("title: str", "title: opt str"),
        ("title: str", "title: str -> str"),
        ("title: str", "title: t::str"),
        ("title: str", "title: unit"),
        ("title: str", "title: _"),
        ("derives mcp::Input", "// derives mcp::Input"),
        ("mcp::Input", "mcp::Input via helper"),
        ("mcp::Input", "mcp::Input x"),
        ("mcp::Input", "other::Input"),
        ("mcp::Input", "Eq, mcp::Input"),
        ("mcp::Input", "mcp::Input, mcp::Input"),
    ] {
        let bad = SAMPLE.replace(from, to);
        assert!(tools(&bad).is_err(), "{bad}");
    }
}

#[test]
fn derive_each_input_once_even_if_unregistered_or_reused() {
    let source = format!(
        r#"struct unused {{why:str}} derives mcp::Input derives Eq
struct ordinary {{why:str}} derives Eq
{SAMPLE}"#
    )
    .replace(
        "my tools() = ",
        "my tools() =\n    mcp::tool \"other\" add\n    ",
    );
    let (tools, inputs) = declarations(&source).unwrap();
    assert_eq!(tools.len(), 2);
    assert!(tools.iter().all(|t| t.input == "chapter"));
    assert_eq!(inputs.len(), 2);
    let unused = &inputs[0];
    assert_eq!(unused.name, "unused");
    assert_eq!(
        &source[unused.derives.end..unused.after_struct],
        " derives Eq"
    );
    assert_eq!(inputs[1].name, "chapter");
    assert!(declarations("struct invalid {xs: list str} derives mcp::Input").is_err());
}

#[test]
fn only_direct_three_argument_editor_commands_get_an_action() {
    let source = r#"-- \editor("doc", value, action)
my x = "editor(a, b, c)"

...

\column("main"){
\editor("view", f(x, y))

\editor("live", f(x, y), "save")

\other::editor("qualified", y, "save")

\editor("trailing", y,)

\editor("many", y, "save", 1)
}
"#;
    let root = parse(source).unwrap();
    let suffix = source.find(r#"("live""#).unwrap();
    assert_eq!(editable_editors(&root).collect::<Vec<_>>(), [suffix]);
}
