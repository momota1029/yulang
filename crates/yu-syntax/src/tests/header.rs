use crate::header::discover_header;
use crate::{HeaderImportForm, HeaderImportRouteSeparator, HeaderImportSelection, HeaderStop};

#[test]
fn header_keeps_nonzero_indentation_outside_the_leading_header() {
    let header = discover_header("  use a\nuse b\n");
    assert_eq!(header.coverage, 0..2);
    assert_eq!(header.stop, HeaderStop::FirstNonHeader);
    assert!(header.imports.is_empty());
}

#[test]
fn leading_header_projects_forms_routes_groups_and_stops_before_body() {
    let source = "use std::io::{read, nested::{write, flush}, close}\r\nuse mod math/value\r\nuse realm/tools::format\r\nuse band::support::value\r\nmy x = 1\r\nuse late\r\n";
    let header = discover_header(source);
    assert_eq!(header.coverage, 0..source.find("my x").unwrap());
    assert_eq!(header.stop, HeaderStop::FirstNonHeader);
    assert_eq!(
        header
            .imports
            .iter()
            .map(|x| x.path().join("::"))
            .collect::<Vec<_>>(),
        [
            "std::io::read",
            "std::io::nested::write",
            "std::io::nested::flush",
            "std::io::close",
            "math::value",
            "tools::format",
            "support::value"
        ]
    );
    assert_eq!(header.imports[4].form(), HeaderImportForm::Mod);
    assert_eq!(
        header.imports[4].route().separators(),
        [HeaderImportRouteSeparator::Slash]
    );
    assert_eq!(header.imports[5].form(), HeaderImportForm::Realm);
    assert_eq!(header.imports[6].form(), HeaderImportForm::Band);
}

#[test]
fn projection_failure_discards_only_its_whole_declaration() {
    let source = "use a::{one, two as x as y}\nuse b as c\nuse q::*\nuse x v1\nuse final\n";
    let header = discover_header(source);
    assert_eq!(header.stop, HeaderStop::Eof);
    assert_eq!(header.coverage, 0..source.len());
    assert_eq!(
        header
            .imports
            .iter()
            .map(|x| x.path().join("::"))
            .collect::<Vec<_>>(),
        ["b", "q", "final"]
    );
    assert_eq!(header.imports[0].alias(), Some("c"));
    assert_eq!(header.imports[1].selection(), HeaderImportSelection::Glob);
    assert_eq!(header.imports[1].path(), ["q"]);
}

#[test]
fn leading_module_globs_keep_the_module_route_without_a_fake_star_segment() {
    let source =
        "use std::core::ops::*\nuse std::data::opt::*\nuse std::num::*\nuse std::num::frac::frac\n";
    let header = discover_header(source);
    assert_eq!(header.stop, HeaderStop::Eof);
    assert_eq!(header.imports.len(), 4, "{:#?}", header.imports);
    assert_eq!(
        header
            .imports
            .iter()
            .map(|import| import.path().join("::"))
            .collect::<Vec<_>>(),
        [
            "std::core::ops",
            "std::data::opt",
            "std::num",
            "std::num::frac::frac"
        ],
    );
    assert_eq!(
        header
            .imports
            .iter()
            .map(|import| import.selection())
            .collect::<Vec<_>>(),
        [
            HeaderImportSelection::Glob,
            HeaderImportSelection::Glob,
            HeaderImportSelection::Glob,
            HeaderImportSelection::Path
        ],
    );
    assert!(header.imports[..3].iter().all(|import| {
        import.route().separators().len() == import.path().len().saturating_sub(1)
            && import
                .route()
                .separators()
                .iter()
                .all(|separator| *separator == HeaderImportRouteSeparator::ColonColon)
    }));
}

#[test]
fn unfulfilled_alias_discards_direct_and_grouped_batches() {
    for source in [
        "use a as\nuse b",
        "use a::{one, two as}\nuse b",
        "use a as @\nuse b",
        "use a::{one, two as @}\nuse b",
    ] {
        let fresh = discover_header(source);
        if let Some(close) = source.find('}') {
            assert_eq!(fresh.stop, HeaderStop::FirstNonHeader, "{source}");
            assert_eq!(fresh.coverage, 0..close, "{source}");
            assert!(fresh.imports.is_empty(), "{source}");
        } else {
            assert_eq!(fresh.stop, HeaderStop::Eof, "{source}");
            assert_eq!(fresh.coverage, 0..source.len(), "{source}");
            assert_eq!(fresh.imports.len(), 1, "{source}");
            assert_eq!(fresh.imports[0].path(), ["b"], "{source}");
        }
    }
}

#[test]
fn recovered_alias_keeps_direct_and_grouped_projection() {
    for source in [
        "use a as @ alias\nuse b",
        "use a::{one, two as @ alias}\nuse b",
    ] {
        let fresh = discover_header(source);
        assert_eq!(fresh.stop, HeaderStop::Eof);
        let aliased = fresh
            .imports
            .iter()
            .find(|fact| fact.alias() == Some("alias"))
            .unwrap();
        assert_eq!(
            aliased.path().last().unwrap(),
            if source.contains('{') { "two" } else { "a" }
        );
        assert_eq!(
            fresh.imports.len(),
            if source.contains('{') { 3 } else { 2 }
        );
    }
}

#[test]
fn heredoc_longer_quote_run_does_not_end_the_operator_body() {
    let source =
        "prefix (!) 70 = \"\"\"body\n\"\"\"\"\nuse hidden\n\"\"\"\nuse visible\nmy value = 1";
    let fresh = discover_header(source);
    assert_eq!(fresh.coverage, 0..source.find("my value").unwrap());
    assert_eq!(fresh.operators.len(), 1);
    assert_eq!(fresh.imports.len(), 1);
    assert_eq!(fresh.imports[0].path(), ["visible"]);
}

#[test]
fn header_opaque_body_keeps_nested_regions_and_source_facts() {
    let source = "use a::\r\ninfix (<+>) 50 51 = {\r\n \"} use hidden\"\r\n '~'\r\n}\r\nuse λ::value\r\nmy x = 1";
    let fresh = discover_header(source);
    assert_eq!(fresh.coverage, 0..source.find("my x").unwrap());
    assert_eq!(fresh.operators.len(), 1);
    assert_eq!(fresh.imports.len(), 1);
    assert_eq!(fresh.imports[0].path(), ["λ", "value"]);
}

#[test]
fn header_error_keeps_retry_leading_outside_and_does_not_cancel_projection() {
    let source = "use @ a\r\nuse b\r\n";
    let fresh = discover_header(source);
    assert_eq!(fresh.stop, HeaderStop::Eof);
    assert_eq!(
        fresh
            .imports
            .iter()
            .map(|x| x.path().join("::"))
            .collect::<Vec<_>>(),
        ["a", "b"]
    );
    assert_eq!(fresh.imports[0].range(), &(0..7));
}

#[test]
fn header_body_opaque_string_rule_and_yumark_fence_do_not_expose_header_words() {
    for body in [
        "{ \"%fmt{\"}\"} tail\" }",
        "{ ~\"{\"}\"}\" }",
        "'{\n```raw\n}\nuse hidden\n```\n}",
        "'{\n> ```yulang\n> \"```\"\n> ```\n}",
        "{ \"\"\"one\nuse hidden\n\"\"\" }",
    ] {
        let source = format!("prefix (!) 70 = {body}\nuse visible\nmy value = 1");
        let header = discover_header(&source);
        assert_eq!(
            header.coverage,
            0..source.find("my value").unwrap(),
            "{source}"
        );
        assert_eq!(header.operators.len(), 1, "{source}");
        assert_eq!(header.imports.len(), 1, "{source}");
        assert_eq!(header.imports[0].path(), ["visible"], "{source}");
    }
}

#[test]
fn grouped_star_keeps_the_enclosing_path_and_neighbors() {
    let header = discover_header("use std::m::{x, *, y as z}\n");
    assert_eq!(header.stop, HeaderStop::Eof);
    assert_eq!(header.imports.len(), 3);
    assert_eq!(header.imports[0].path(), ["std", "m", "x"]);
    let glob = &header.imports[1];
    assert_eq!(glob.path(), ["std", "m"]);
    assert_eq!(glob.selection(), HeaderImportSelection::Glob);
    assert_eq!(
        glob.route().separators(),
        [HeaderImportRouteSeparator::ColonColon]
    );
    assert_eq!(header.imports[2].path(), ["std", "m", "y"]);
    assert_eq!(header.imports[2].alias(), Some("z"));
}

#[test]
fn header_facts_match_emitting_the_shared_grammar_into_rowan() {
    use crate::{OperatorTable, cursor::Recover, header::discover_header_with_cursor};
    for source in [
        include_str!("../../../../lib/std/prelude.yu"),
        "use a::{x, *, y as z}\r\nuse b as @ alias\r\npub lazy infix(and) 2 3 = f\r\nmy n = 1",
        "use a::{bad as}\nuse next\nprefix (!) 70 = f",
        "// leading trivia\nmy answer = 42",
    ] {
        let operators = OperatorTable::empty();
        let mut recover = Recover::new_for_test(&operators);
        let mut builder = rowan::GreenNodeBuilder::new();
        let with_tree = discover_header_with_cursor(source, &mut recover, &mut builder);
        let _ = builder.finish();
        let facts = discover_header(source);
        assert_eq!(facts.coverage, with_tree.coverage);
        assert_eq!(facts.stop, with_tree.stop);
        assert_eq!(facts.imports, with_tree.imports);
        assert_eq!(facts.operators, with_tree.operators);
    }
}
