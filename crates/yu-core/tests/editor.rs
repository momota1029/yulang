#![cfg(feature = "syntax")]
use std::{collections::HashMap, path::Path};
use yu_core::effect::nominal::syntax::{Prelude, script::editor::Analysis};

fn analyze(text: &str) -> Analysis {
    Prelude::standard()
        .unwrap()
        .analyze(Path::new("main.yu"), text.into(), Some(&HashMap::new()))
}

#[test]
fn private_type_and_shadowing() {
    let text = "// 編集 🦋\nmy x = true\nmy inc(n: int) = n + 1\nmy pick x = inc x\nsay (pick 2)\n";
    let a = analyze(text);
    let f = &a.files[0];
    assert!(
        f.problems.is_empty(),
        "{}",
        serde_json::to_string(&a).unwrap()
    );
    let symbol = |offset| &a.symbols[f.token_at(offset).unwrap().symbol.unwrap()];
    let n = symbol(text.find("n +").unwrap());
    assert_eq!(n.kind, "parameter");
    assert_eq!(n.ty.as_deref(), Some("int"));
    let x = symbol(text.rfind('x').unwrap());
    assert_eq!(x.ty.as_deref(), Some("int"));
    assert_eq!(x.range.start, text.find("x = inc").unwrap());
    let inc = symbol(text.find("inc x").unwrap());
    assert_eq!(inc.range.start, text.find("inc(").unwrap());
    assert!(inc.ty.as_deref().unwrap().contains("int"));
    assert_eq!(inc.kind, "function");
}

#[test]
fn incomplete_edit_keeps_lexical_bindings_and_reports_errors() {
    let a = analyze("my inc n = n\nmy missing = (");
    assert!(!a.files[0].problems.is_empty());
    assert!(a.symbols.iter().any(|s| s.name == "inc"));
    let b = analyze("my bad: int = true");
    let p = &b.files[0].problems[0];
    assert!(p.message.contains("expected int"), "{}", p.message);
    assert!(analyze("my bad: int = 1").files[0].problems.is_empty());
}

#[test]
fn manuscript_and_chapter_references_use_source_bytes() {
    std::thread::Builder::new()
        .stack_size(32 * 1024 * 1024)
        .spawn(|| {
            let parent = include_str!("../../../examples/yumark_packages/main.yu");
            let method = include_str!("../../../examples/yumark_packages/method.yu");
            let lib = Prelude::standard().unwrap();
            let sources = HashMap::from([("method.yu".into(), method.into())]);
            let start = parent.find("walk;").unwrap();
            for fragment in ["", "w", "walk"] {
                let text = parent.replacen("walk;", &format!("{fragment};"), 1);
                let members =
                    lib.editor_members(Path::new("main.yu"), &text, Some(&sources), start);
                assert!(
                    members.iter().any(|n| n == "walk"),
                    "{fragment:?}: {members:?}"
                );
                assert!(!members.iter().any(|n| n == "gap"));
            }
            let mut edited = sources.clone();
            edited.insert("main.yu".into(), parent.into());
            let shifted = format!("// 編集 🦋\n{method}");
            edited.insert("method.yu".into(), shifted.clone().into());
            let names = lib.editor_names(Path::new("main.yu"), &edited);
            let token = names.files[0].token_at(start).unwrap();
            let to = &names.symbols[token.symbol.unwrap()];
            assert_eq!(names.files[to.file].path, Path::new("method.yu"));
            assert_eq!(&shifted[to.range.clone()], "walk");

            let a = lib.analyze(Path::new("main.yu"), parent.into(), Some(&sources));
            let f = &a.files[0];
            assert!(
                f.problems.is_empty(),
                "{}",
                serde_json::to_string(&f.problems).unwrap()
            );
            let token = f.token_at(parent.find("walk;").unwrap()).unwrap();
            assert_eq!(token.kind, "label");
            let target = &a.symbols[token.symbol.unwrap()];
            assert_eq!(target.file, 1);
            assert_eq!(&method[target.range.clone()], "walk");
            let gap = f.token_at(parent.rfind("gap;").unwrap()).unwrap();
            assert_eq!(
                a.symbols[gap.symbol.unwrap()].range.start,
                parent.find("gap").unwrap()
            );
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
fn qualified_completion_reuses_the_readers_scope_and_public_aliases() {
    let source = r#"mod a:
    pub value = 3
    my hidden = 1
    pub conflict = 1
mod b:
    pub conflict = 2
mod c:
    our use a::value as answer
    use a::value as secret
    pub use a::*
    pub use b::*
    pub mod inner:
        our nested = true
my unrelated = 4
"#;
    let lib = Prelude::standard().unwrap();
    let names = |prefix: &str, suffix: &str| {
        let left = format!("{source}{prefix}");
        lib.editor_members(
            Path::new("main.yu"),
            &format!("{left}{suffix}"),
            Some(&HashMap::new()),
            left.len(),
        )
    };
    assert_eq!(names("say c::", ""), ["answer", "value"]);
    assert_eq!(names("say c::", "a"), ["answer", "value"]);
    assert_eq!(names("say c::inner::", "n"), ["nested"]);
    assert!(names("say unknown::", "").is_empty());
    assert!(names("say \"c::", "\"").is_empty());
    assert!(names("// c::", "").is_empty());
}

#[test]
fn syntax_problems_keep_source_order_and_distinct_missing_delimiters() {
    let text = "say \"和🦋\"; ]\r\nmy ok = 3\r\nmy open = [[(1";
    let a = analyze(text);
    let f = &a.files[0];
    let [extra, paren, inner, outer] = f.problems.as_slice() else {
        panic!("{}", serde_json::to_string(&f.problems).unwrap());
    };
    assert_eq!(&text[extra.range.clone()], "]");
    assert_eq!(extra.message, "unexpected syntax");
    for p in [paren, inner, outer] {
        assert_eq!(p.range, text.len()..text.len());
    }
    assert_eq!(paren.message, "expected `)`");
    assert_eq!(inner.message, "expected `]`");
    assert_eq!(outer.message, inner.message);
    assert!(a.symbols.iter().any(|s| s.name == "ok"));
    let fixed = text.replacen(']', "", 1) + ")]]";
    assert!(analyze(&fixed).files[0].problems.is_empty());
}

#[test]
fn editor_reports_both_operator_conflicts_and_recovery() {
    let text = "infix (<+>) 40 41 = left\ninfix (<+>) 42 43 = right\n]\n";
    let a = analyze(text);
    let [operator, extra] = a.files[0].problems.as_slice() else {
        panic!("{}", serde_json::to_string(&a.files[0].problems).unwrap());
    };
    assert_eq!(operator.range.start, text.find('\n').unwrap() + 1);
    assert!(operator.message.contains("<+>"));
    assert_eq!(&text[extra.range.clone()], "]");
}
