#![cfg(feature = "syntax")]

use yu_core::effect::nominal::syntax::{Prelude, script::editor::Analysis};

fn analyze(source: &str) -> Analysis {
    let index = Prelude::standard().unwrap().analyze(
        "main.yu".as_ref(),
        source.into(),
        Some(&Default::default()),
    );
    let file = &index.files[0];
    let mut end = 0;
    for t in &file.tokens {
        assert!(
            end <= t.range.start && !source[t.range.clone()].is_empty(),
            "{source}"
        );
        end = t.range.end;
    }
    assert!(index.symbols.iter().all(|s| !s.name.is_empty()));
    index
}

fn colors<'a>(a: &'a Analysis, name: &str) -> Vec<&'a str> {
    let file = &a.files[0];
    file.tokens
        .iter()
        .filter(|t| &file.text[t.range.clone()] == name)
        .map(|t| t.kind)
        .collect()
}

#[test]
fn selected_members_use_the_receiver_even_when_a_field_is_callable() {
    let a = analyze(
        r#"struct box 'a {value: 'a} with:
    our b.unbox = b.value
my value = 0
my read = \.value
my xs = [box {value: 42}]
say: xs.map read
say: xs.map(\.unbox).map(\.show).join(" ")
say: xs.map: \.value
say: [{get:\() -> 42,}].map: \.get()"#,
    );
    assert!(a.files[0].problems.is_empty());
    assert_eq!(colors(&a, "'a"), ["typeParameter"; 2]);
    assert_eq!(colors(&a, "box"), ["type"; 2]);
    assert_eq!(colors(&a, "b"), ["parameter"; 2]);
    assert_eq!(colors(&a, "read"), ["function"; 2]);
    assert_eq!(
        colors(&a, "value"),
        [
            "property", "property", "variable", "property", "property", "property"
        ]
    );
    assert_eq!(colors(&a, "unbox"), ["method"; 2]);
    assert_eq!(colors(&a, "map"), ["method"; 5]);
    assert_eq!(colors(&a, "show"), ["method"]);
    assert_eq!(colors(&a, "get"), ["property"; 2]);
}

#[test]
fn effects_constructors_and_arm_parameters_keep_their_roles() {
    let a = analyze(
        r#"act ask:
    our get: () -> int
    our run(x: [ask] _) = catch x:
        get(), k -> ask::run(k 1)
        v -> v
enum tone:
    green
    red int
my f x = case x:
    tone::green -> 0
    tone::red n -> n
say (f (tone::red(ask::run(ask::get()))))"#,
    );
    assert!(a.files[0].problems.is_empty());
    assert_eq!(colors(&a, "ask"), ["event"; 5]);
    assert_eq!(colors(&a, "get"), ["event"; 3]);
    assert_eq!(colors(&a, "run"), ["function"; 3]);
    assert_eq!(colors(&a, "tone"), ["enum"; 4]);
    assert_eq!(colors(&a, "red"), ["enumMember"; 3]);
    assert_eq!(colors(&a, "n"), ["parameter"; 2]);
    let n: Vec<_> = a.files[0]
        .tokens
        .iter()
        .filter(|t| &a.files[0].text[t.range.clone()] == "n")
        .collect();
    assert!(n[0].declaration && !n[1].declaration);
    assert_eq!(n[0].symbol, n[1].symbol);
}

#[test]
fn interpolation_and_yumark_examples_preserve_offsets_and_isolate_names() {
    let a = analyze(
        r#"my f x = "日本語 %{x.show}\n"
say (f 42)"#,
    );
    assert_eq!(colors(&a, "x"), ["parameter"; 2]);
    assert_eq!(colors(&a, "show"), ["method"]);
    assert_eq!(colors(&a, "%"), ["operator"]);
    assert_eq!(colors(&a, "n"), ["escape"]);

    let a = analyze("...\n例\n```yuami\nmy f x = x.name\n```\n```rust\nmy other\n```\n");
    assert_eq!(colors(&a, "my"), ["keyword"]);
    assert_eq!(colors(&a, "f"), ["function"]);
    assert_eq!(colors(&a, "x"), ["parameter"; 2]);
    assert_eq!(colors(&a, "name"), ["property"]);
    assert!(colors(&a, "other").is_empty());
    assert!(a.files[0].tokens.iter().all(|t| t.symbol.is_none()));
}

#[test]
fn manuscript_markers_cover_all_three_dots_including_in_examples() {
    let a = analyze("say \"...\"\r\n... \t\r\n```yuami\nsay xs[1..]\n...\n# Title\n```\n...\n");
    let file = &a.files[0];
    let markers: Vec<_> = file
        .tokens
        .iter()
        .flat_map(|t| t.paint())
        .filter(|t| t.kind == "keyword" && &file.text[t.range.clone()] == "...")
        .map(|t| t.range.start)
        .collect();
    assert_eq!(
        markers,
        [
            file.text.find("... ").unwrap(),
            file.text.find("...\n#").unwrap()
        ]
    );
}

#[test]
fn reference_prefixes_split_only_when_painted() {
    let a = analyze(
        r#"struct box 'a {value: 'a}
my $合計 = 0
&合計 = $合計 + 1
say "$literal &literal" // $comment
"#,
    );
    let file = &a.files[0];
    let names: Vec<_> = file.tokens.iter().filter(|t| t.sigil).collect();
    assert_eq!(names.len(), 3);
    for (name, prefix) in names.iter().zip(["$", "&", "$"]) {
        let pieces: Vec<_> = name.paint().collect();
        assert_eq!(pieces.len(), 2);
        assert_eq!(pieces[0].kind, "sigil");
        assert_eq!(&file.text[pieces[0].range.clone()], prefix);
        assert!(!pieces[0].declaration);
        assert_eq!(&file.text[pieces[1].range.clone()], "合計");
        assert_eq!(pieces[1].kind, name.kind);
        assert_eq!(pieces[1].declaration, name.declaration);
        for offset in [name.range.start, name.range.start + 1] {
            assert_eq!(file.token_at(offset).unwrap().range, name.range);
        }
    }
    assert!(names[0].declaration);
    assert_eq!(colors(&a, "'a"), ["typeParameter"; 2]);
}

#[test]
fn operators_and_documented_examples_are_not_reference_prefixes() {
    let a = analyze("infix (&) 5.0.0 5.0.1 = f\na &b");
    assert_eq!(colors(&a, "&"), ["operator"; 2]);
    assert!(!a.files[0].tokens.iter().any(|t| t.sigil));
    for text in ["-- \\say($total)", "---\n\\say(&value)\n---"] {
        let a = analyze(text);
        assert!(!a.files[0].tokens.is_empty());
        assert!(
            a.files[0]
                .tokens
                .iter()
                .flat_map(|t| t.paint())
                .all(|t| t.kind == "comment")
        );
    }
}
