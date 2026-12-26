use crate::{
    HeaderImportRouteSeparator, SyntaxEnvironment, SyntaxKind, SyntaxNode, parse_file, scan_header,
};
use std::sync::Arc;

fn parse(source: &str, valid: bool) -> SyntaxNode {
    let source: Arc<str> = source.into();
    let header = Arc::new(scan_header(source.clone()));
    let parsed = parse_file(source.clone(), header, Arc::new(SyntaxEnvironment::empty()));
    assert_eq!(parsed.green().to_string(), &*source);
    let ds = parsed.syntax_diagnostics().unwrap();
    assert_eq!(ds.is_empty(), valid, "{source}: {ds:?}");
    SyntaxNode::new_root(parsed.green().clone())
}

#[test]
fn host_and_library_segments_keep_their_spelling_before_the_band() {
    use SyntaxKind::*;
    let src = "pub use Code.Example.org:8443/my-lab/yu.stats/図::draw as render v1.2\r\nsay render";
    let root = parse(src, true);
    let path = root.descendants().find(|n| n.kind() == UsePath).unwrap();
    let parts: Vec<_> = path
        .children_with_tokens()
        .map(|n| (n.kind(), n.to_string()))
        .collect();
    assert_eq!(
        parts,
        [
            (Identifier, "Code.Example.org:8443"),
            (Slash, "/"),
            (Identifier, "my-lab"),
            (Slash, "/"),
            (Identifier, "yu.stats"),
            (Slash, "/"),
            (Identifier, "図"),
            (ColonColon, "::"),
            (Identifier, "draw")
        ]
        .map(|(k, t)| (k, t.into()))
    );
    let version = root.descendants().find(|n| n.kind() == UseVersion).unwrap();
    assert_eq!(version.to_string(), "v1.2");
    assert_eq!(
        u32::from(version.text_range().start()) as usize,
        src.find("v1.2").unwrap()
    );
}

#[test]
fn remote_routes_project_from_the_declaration_head_only() {
    use HeaderImportRouteSeparator::*;
    let source = "my use v2.code.example.org/a/1.0/api::{a as b, inner::item}\nuse github.com/t-1/t_2/colors::*\n";
    let header = scan_header(source.into());
    parse(source, true);
    let [alias, nested, glob] = header.imports() else {
        panic!("{header:?}")
    };
    assert_eq!(
        alias.path(),
        ["v2.code.example.org", "a", "1.0", "api", "a"]
    );
    assert_eq!(alias.alias(), Some("b"));
    assert_eq!(
        nested.route().separators(),
        [Slash, Slash, Slash, ColonColon, ColonColon]
    );
    assert_eq!(glob.path(), ["github.com", "t-1", "t_2", "colors"]);
    assert_eq!(glob.route().separators(), [Slash, Slash, Slash]);
    parse("use packages.example.org/a/b::(+) v2.0.0-rc.1", true);
    parse(
        "use local/theme/colors::palette v1.9\nuse realm/tools/colors::palette\nuse author/title::section_n",
        true,
    );
}

#[test]
fn invalid_remote_names_and_ports_do_not_create_host_paths() {
    for value in [
        "h..test/a/b",
        "-h.test/a/b",
        "h-.test/a/b",
        "h.t:0/a/b",
        "h.t:65536/a/b",
        "h.t:abc/a/b",
        "h.t:/a/b",
        "h.t/colors",
        "h.t//b",
        "h.t/a//b",
        "h.t/../b",
        "h.t/a/./b",
        "h.t/a/..",
        "h.t/a%20b/c",
        "h.t/a@b/c",
        "mod h.t/a/b",
        "realm/h.t/a/b",
        "x::h.t/a/b",
        "x as h.t/a/b",
    ] {
        parse(&format!("use {value}::answer\nsay answer"), false);
    }
}

#[test]
fn saved_remote_names_share_the_source_grammar() {
    for (raw, expected) in [
        ("GITHUB.com:443/A/lib", "github.com/A/lib"),
        ("code.Example.org:08443/a.b", "code.example.org:8443/a.b"),
    ] {
        assert_eq!(crate::remote_library(raw).as_deref(), Some(expected));
    }
    for bad in [
        "local/name",
        "a.b",
        "h.t/a/.",
        "h.t/a/..",
        "a.b/path?param",
        "a.b:0/x",
        "a.b:443@c.d/x",
        "a.b/test//lib",
        "a.b/a#b",
    ] {
        assert_eq!(crate::remote_library(bad), None, "{bad}");
    }
}
