#![cfg(feature = "syntax")]
use std::{collections::HashMap, path::Path};
use yu_core::effect::nominal::syntax::{Prelude, script::editor::Analysis};

fn analyze(text: &str) -> Analysis {
    Prelude::standard()
        .unwrap()
        .analyze(Path::new("main.yu"), text.into(), Some(&HashMap::new()))
}

#[test]
fn display_failure_in_an_unused_body_names_the_receiver() {
    let source = "struct point {x:int,y:int}\npub f (x:point) = x.show\nsay 7";
    let a = analyze(source);
    let p = &a.files[0].problems[0];
    assert_eq!(&source[p.range.clone()], ".show");
    assert!(
        p.message.contains("Unsupported(FieldTail)"),
        "{}",
        p.message
    );
    assert!(p.message.contains("impl Display point"), "{}", p.message);
    let fixed = analyze(&source.replace(".show", ".x"));
    assert!(fixed.files[0].problems.is_empty());
}

#[test]
fn a_leftover_effect_is_named_at_the_body_that_performs_it() {
    let source = "act ask:\n    our get: () -> int\nrole R 'a:\n    our a.go: int\n\
                  struct p {x:int}\nimpl R p:\n    our a.go = ask::get()\nsay 1";
    let a = analyze(source);
    let p = &a.files[0].problems[0];
    assert_eq!(&source[p.range.clone()], "ask::get()");
    assert!(
        p.message.contains("UndeclaredEffect(\"ask\")"),
        "{}",
        p.message
    );
    let fixed = analyze(&source.replace("a.go: int", "a.go: [ask] int"));
    assert!(fixed.files[0].problems.is_empty());
}

#[test]
fn saved_module_inputs_include_absent_candidates_only_for_disk_analysis() {
    let root = std::env::temp_dir().join(format!("yu-unsaved-{}", std::process::id()));
    assert!(!root.exists());
    let lib = Prelude::standard().unwrap();
    let src = "mod chapter;\nsay chapter::value";
    let entry = root.join("paper.yu");
    let disk = lib.analyze(&entry, src.into(), None);
    assert_eq!(disk.files.len(), 1);
    assert!(disk.files[0].problems[0].message.contains("Missing"));
    let directory_entry = lib.analyze(&root.join("mod.yu"), src.into(), None);
    let files = HashMap::from([(root.join("chapter.yu"), "our value = 42".into())]);
    let memory = lib.analyze(&entry, src.into(), Some(&files));
    assert_eq!(memory.files.len(), 2);
    assert!(memory.files[0].problems.is_empty());
    for relative in [
        "chapter.yu",
        "chapter/mod.yu",
        "paper/chapter.yu",
        "paper/chapter/mod.yu",
    ] {
        let path = root.join(relative);
        assert!(disk.depends_on_disk_path(&path));
        assert_eq!(
            directory_entry.depends_on_disk_path(&path),
            !relative.starts_with("paper/")
        );
        assert!(!memory.depends_on_disk_path(&path));
    }
    assert!(!disk.depends_on_disk_path(&root.join("other.yu")));
    assert!(
        serde_json::to_value(&disk)
            .unwrap()
            .get("disk_candidates")
            .is_none()
    );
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
fn closed_tag_annotations_have_the_same_hover_in_both_spellings() {
    let text = "pub keep(x: :{some int, ready}) = x
pub pass(x: :ready | :some int) = keep x
pub empty(x: :{}) = x";
    let a = analyze(text);
    let f = &a.files[0];
    assert!(
        f.problems.is_empty(),
        "{}",
        serde_json::to_string(&a).unwrap()
    );
    let tags = "(:ready | :some int) -> :ready | :some int";
    for (name, expected) in [("keep", tags), ("pass", tags), ("empty", ":{} -> :{}")] {
        for (offset, _) in text.match_indices(name) {
            let id = f.token_at(offset).unwrap().symbol.unwrap();
            assert_eq!(a.symbols[id].ty.as_deref(), Some(expected), "{name}");
        }
    }
}

#[test]
fn local_hovers_follow_the_declaring_pattern_through_shadowing() {
    let text = r#"my f n =
    my (x, y) = (2, "name")
    my c = (x, y)
    my v =
        my c = "inside"
        c
    (c, v, n)
for i in 0..<3:
    my j = i + 2
    say j
"#;
    let a = analyze(text);
    let f = &a.files[0];
    assert!(
        f.problems.is_empty(),
        "{}",
        serde_json::to_string(&f.problems).unwrap()
    );
    for (decl, use_site, ty) in [
        ("x, y) =", "x, y)\n", "int"),
        ("y) =", "y)\n", "str"),
        ("c = (x", "c, v", "(int, str)"),
        ("c = \"inside", "c\n", "str"),
        ("v =", "v, n", "str"),
        ("i in", "i +", "int"),
        ("j =", "j\n", "int"),
    ] {
        let symbol = |s| f.token_at(text.find(s).unwrap()).unwrap().symbol.unwrap();
        let id = symbol(decl);
        assert_eq!(id, symbol(use_site), "{decl}");
        assert_eq!(a.symbols[id].ty.as_deref(), Some(ty), "{decl}");
    }
}

#[test]
fn local_hovers_show_the_original_scheme_and_the_contents_of_a_cell() {
    let text = r#"my run() =
    my same x = x
    my $n = 12
    (same $n, same true)
"#;
    let a = analyze(text);
    let f = &a.files[0];
    assert!(
        f.problems.is_empty(),
        "{}",
        serde_json::to_string(&f.problems).unwrap()
    );
    for (name, ty) in [("same", "'a -> 'a"), ("$n", "int")] {
        for (offset, _) in text.match_indices(name) {
            let id = f.token_at(offset).unwrap().symbol.unwrap();
            assert_eq!(a.symbols[id].ty.as_deref(), Some(ty), "{name}");
        }
    }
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
fn invalid_literals_keep_their_source_ranges_and_stop_speculative_completion() {
    let lib = Prelude::standard().unwrap();
    let main = Path::new("main.yu");
    let files = HashMap::new();
    for literal in [r#""\u{D800}""#, "1.0e309"] {
        let header = format!("// 原稿🦋\nmy dormant() = {literal}\nmod a:\n    pub answer = 42\n");
        let view = lib.analyze(main, header.clone().into(), Some(&files));
        let file = &view.files[0];
        assert_eq!(file.problems.len(), 1);
        assert_eq!(&file.text[file.problems[0].range.clone()], literal);
        assert!(!file.tokens.is_empty());
        for suffix in ["say a::", "...\n\\"] {
            let text = format!("{header}{suffix}");
            assert!(
                lib.editor_members(main, &text, Some(&files), text.len())
                    .is_empty()
            );
        }
    }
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
fn missing_yumark_body_suggests_indenting_under_its_own_header() {
    let header = "use std::mark::format::*\nuse std::mark::html::*\n\
        say ((html {tag:0,}).render (manuscript::get()))\n...\n";
    let text = format!("{header}\\my part:\n");
    let a = analyze(&text);
    let [problem] = a.files[0].problems.as_slice() else {
        panic!("{}", serde_json::to_string(&a.files[0].problems).unwrap());
    };
    assert_eq!(problem.range, text.len()..text.len());
    assert!(problem.message.contains("expected an indented Yumark body"));
    assert!(problem.message.contains("\n    \\my part:\n        Text"));
    let fixed = format!("{text}    Text\n\n\\part");
    assert!(analyze(&fixed).files[0].problems.is_empty());
}

#[test]
fn quoted_yumark_body_and_missing_brace_share_a_location_but_keep_both_messages() {
    let text = "my d = '{\\proof:\n";
    let a = analyze(text);
    let [body, close] = a.files[0].problems.as_slice() else {
        panic!("{}", serde_json::to_string(&a.files[0].problems).unwrap());
    };
    assert_eq!(body.range, text.len()..text.len());
    assert_eq!(body.range, close.range);
    assert!(body.message.contains("expected an indented Yumark body"));
    assert!(body.message.contains("\n    \\proof:\n        Text"));
    assert!(
        close.message.contains("closing") || close.message.contains('}'),
        "{}",
        close.message
    );
}

#[test]
fn missing_nested_yumark_body_points_past_the_outer_line_break() {
    for header in [r"\f(2):", r"\my part:", r"[図]:wrap:"] {
        let text = format!("...\r\n\\outer:\r\n    {header}\r\n次行");
        let a = analyze(&text);
        let [problem] = a.files[0].problems.as_slice() else {
            panic!("{}", serde_json::to_string(&a.files[0].problems).unwrap());
        };
        let start = text.find("次行").unwrap();
        assert_eq!(problem.range, start..start);
        assert!(
            problem
                .message
                .contains(&format!("\n    {header}\n        Text")),
            "{}",
            problem.message
        );
    }
}

#[test]
fn missing_yumark_body_cannot_use_a_closing_brace_as_its_text() {
    let a = analyze("my d = '{\\proof:\n    }");
    let [body] = a.files[0].problems.as_slice() else {
        panic!("{}", serde_json::to_string(&a.files[0].problems).unwrap());
    };
    assert!(body.message.contains("expected an indented Yumark body"));
    let a = analyze("...\n\\outer:\n    \\wrap{\\proof:\n次行");
    let [body, close] = a.files[0].problems.as_slice() else {
        panic!("{}", serde_json::to_string(&a.files[0].problems).unwrap());
    };
    assert!(body.message.contains("\n    \\proof:\n        Text"));
    assert!(!close.message.contains("indented"));
}

#[test]
fn yumark_body_hint_does_not_replace_other_missing_syntax() {
    for text in [
        "...\n\\title: ",
        "...\n\\ref:",
        "...\n\\proof{本文",
        "...\n> 引用\n: \n次行",
    ] {
        let a = analyze(text);
        let problems = &a.files[0].problems;
        assert!(!problems.is_empty(), "{text}");
        assert!(
            problems.iter().all(|p| !p.message.contains("indented")),
            "{text}"
        );
    }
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

#[test]
fn command_completion_resolves_imports_in_the_actual_chapter() {
    let lib = Prelude::standard().unwrap();
    let header = r#"mod a:
    pub title = 1
    pub conflict = 2
    pub skipped = 3
    my hidden = 4
mod b:
    pub conflict = 1
use a::* without skipped
use b::*
use a::skipped as rename
my headline text = text
...
\embed mod child
"#;
    let root = Path::new("main.yu");
    let active = Path::new("child.yu");
    let names = |before: &str, after: &str| {
        let source = format!("{before}{after}");
        let files = HashMap::from([
            (root.into(), header.into()),
            (active.into(), source.clone().into()),
        ]);
        lib.editor_commands(root, active, &source, Some(&files), before.len())
    };
    let want = ["headline", "local", "rename", "title"];
    let intro = "my local = true\nemit manuscript::get()\n...\n和文🦋";
    for tail in [
        "",
        "ti",
        "title",
        "ti(",
        "ti[題",
        "ti{本文",
        "ti{\\local[本文",
    ] {
        assert_eq!(names(&format!("{intro}\\"), tail), want);
        assert_eq!(names(&format!("{intro}[文字]:"), tail), want);
    }
    assert!(names(&format!("{intro} // \\"), "ti").is_empty());
    assert!(
        names(
            "my other = \"\\\\",
            "ti\"\nemit manuscript::get()\n...\n本文"
        )
        .is_empty()
    );
}

#[test]
fn completing_past_an_open_call_keeps_the_document_and_diagnostics() {
    let lib = Prelude::standard().unwrap();
    let main = Path::new("main.yu");
    let header = "mod a:\n    pub answer = 42\n";
    let text = format!("{header}say [(a::an");
    let files = HashMap::new();
    let offset = text.find("::an").unwrap() + 2;
    assert_eq!(
        lib.editor_members(main, &text, Some(&files), offset),
        ["answer"]
    );
    let view = lib.analyze(main, text.clone().into(), Some(&files));
    assert_eq!(view.files[0].text.as_ref(), text);
    assert_eq!(view.files[0].problems.len(), 2);
    let invalid = format!("{text}] )");
    assert!(
        lib.editor_members(main, &invalid, Some(&files), offset)
            .is_empty()
    );
}

#[test]
fn nested_document_errors_keep_the_written_name_through_library_calls() {
    std::thread::Builder::new().stack_size(32 * 1024 * 1024).spawn(|| {
        let header = "use std::mark::format::*\nuse std::mark::typeset::*\nuse std::mark::article::*\nuse std::mark::ams::theorem::*\nwrite_article manuscript::get()\n...\n";
        let nested = "和文🦋\\proof{本文\\unbound()}";
        let lib = Prelude::standard().unwrap();
        let main = Path::new("main.yu");
        let text = format!("{header}{nested}");
        let problem = lib.compile_at(text.clone().into(), Some(main), false).err().unwrap();
        assert!(problem.source.is_none());
        assert_eq!(&text[problem.range.clone()], "unbound");
        assert!(problem.excerpt(&text).unwrap().contains("unbound"));

        use yu_core::effect::nominal::syntax::script::{EditError, Incremental};
        let mut session = Incremental::default();
        let good = format!("{header}本文\n\n\\contents()");
        session.inspect_script(good.clone().into()).unwrap();
        let offset = good.find("contents").unwrap();
        let Err(EditError::Compile(problem)) = session.inspect_edit(offset..offset + 8, "unbound") else { panic!() };
        assert!(problem.source.is_none());
        assert_eq!(problem.range, offset..offset + 7);
        assert!(session.matches_source(&good));

        let child = format!("emit manuscript::get()\n...\n{nested}");
        let text = format!("{header}\\embed mod chapter");
        let files = HashMap::from([("chapter.yu".into(), child.clone().into())]);
        let result = lib.analyze(main, text.into(), Some(&files));
        assert!(result.files[0].problems.is_empty());
        let [diagnostic] = result.files[1].problems.as_slice() else { panic!() };
        assert_eq!(&child[diagnostic.range.clone()], "unbound");
    }).unwrap().join().unwrap();
}

#[test]
fn citation_positions_keep_literal_keys_separate_from_document_labels() {
    let source = r#"// \bib("comment")
my text = "check"
...
#:check 題
本\bib("check")、\bib("")、\bib("論-📚")。
短\bib:check;と\bib:論文2。\bib:other{本文}
\bib("a\"b")
\bib(text)
\theorem_ref("check")
"#;
    let index = analyze(source);
    let sites: Vec<_> = index.files[0]
        .citations()
        .map(|r| &source[r.clone()])
        .collect();
    assert_eq!(sites, ["check", "", "論-📚", "check", "論文2"]);
    let file = &index.files[0];
    for range in file.citations() {
        assert_eq!(file.citation_at(range.start), Some(range));
        assert_eq!(file.citation_at(range.end), Some(range));
        assert!(file.citation_at(range.start - 1).is_none());
        assert!(file.citation_at(range.end + 1).is_none());
    }
    let local = analyze("my bib x = x\n...\n文\\bib(\"my text\")");
    assert_eq!(local.files[0].citations().count(), 0);
    assert!(
        local.files[0]
            .citation_at(local.files[0].text.find("my text").unwrap())
            .is_none()
    );
}

#[test]
fn opened_bibliography_has_only_its_own_keys_and_source_ranges() {
    let source = "% 和文📚\r\n@string{a=\"b\"}\r\n@article{論-1, title = a}\r\n";
    let index = Analysis::attachment(Path::new("refs.bib"), source.into()).unwrap();
    let file = &index.files[0];
    assert!(file.problems.is_empty());
    assert_eq!(index.symbols.len(), 1);
    let key = &index.symbols[0];
    assert_eq!(&source[key.range.clone()], "論-1");
    assert!(file.token_at(key.range.start).unwrap().declaration);
    let bad = "# 📚\n[s]\nx = [\n";
    let index = Analysis::attachment(Path::new("refs.toml"), bad.into()).unwrap();
    assert!(index.symbols.is_empty());
    assert_eq!(index.files[0].problems.len(), 1);
    assert!(Analysis::attachment(Path::new("not.yu"), "".into()).is_none());
}

#[test]
fn an_ambiguous_join_is_a_warning_beside_the_problems() {
    let source = "struct user_id {raw:int}\ncast(x:user_id): int = x.raw\n\
                  my c = false\nmy x = if c: 1 else: user_id {raw:7}\nmy y = x\n";
    let file = &analyze(source).files[0];
    assert!(file.problems.is_empty());
    let [warning] = file.warnings.as_slice() else {
        panic!("{:?}", file.warnings)
    };
    assert_eq!(&source[warning.range.clone()], "x");
    let settled = analyze(&source.replace("my y =", "my y:int ="));
    assert!(settled.files[0].problems.is_empty());
    assert!(settled.files[0].warnings.is_empty());
}

#[test]
fn infix_like_reports_the_target_in_the_unsaved_defining_file() {
    let lib = Prelude::standard().unwrap();
    let entry = Path::new("book/main.yu");
    let ops = Path::new("book/ops.yu");
    let code = "use mod ops::(~)\nmy total = 1 ~ 2";
    for (target, message) in [
        ("不明", "no visible infix operator"),
        ("not", "no visible infix operator"),
        ("~", "cyclic `like` reference"),
    ] {
        let source = format!(r"pub infix (~) like ({target}) = \x -> \y -> x + y");
        let files = HashMap::from([(ops.into(), source.clone().into())]);
        let checked = lib.analyze(entry, code.into(), Some(&files));
        assert!(checked.files[0].problems.is_empty());
        let child = &checked.files[1];
        assert_eq!(child.path, ops);
        assert_eq!(child.problems.len(), 1, "{source}");
        let problem = &child.problems[0];
        assert_eq!(&source[problem.range.clone()], target);
        assert_eq!(problem.range.start, source.rfind(target).unwrap());
        assert!(problem.message.contains(message), "{}", problem.message);
    }
}

#[test]
fn operator_headers_follow_the_unsaved_module_and_do_not_escape_the_project() {
    let lib = Prelude::standard().unwrap();
    let path = Path::new("book/main.yu");
    let ops = Path::new("book/ops.yu");
    let code = "use mod ops::{(~), keep}\nmy result = 40 ~ 2\nkeep result";
    let mut files = HashMap::from([(
        ops.into(),
        "pub infix (~) 3.0.0 3.0.1 = \\x -> \\y -> x + y\npub keep n = n".into(),
    )]);
    let check = |fs| lib.analyze(path, code.into(), Some(fs));
    let valid = check(&files);
    assert_eq!(valid.files.len(), 2);
    assert!(valid.files.iter().all(|f| f.problems.is_empty()));
    assert!(!valid.depends_on_disk_path(ops));
    files.insert(ops.into(), "pub keep n = n".into());
    let missing = lib.analyze(path, code.into(), Some(&files));
    assert!(!missing.files[0].problems.is_empty());
}
