#![cfg(feature = "syntax")]
//! Yulang2 std::text, public methods, typed rows and run-time option joins.
use yu_core::effect::nominal::syntax::{
    Diagnostic, Prelude,
    script::{RunError, Script},
};

fn compile(source: &str) -> Result<Script, Diagnostic> {
    Prelude::standard().unwrap().compile_script(source.into())
}

fn run(source: &str) -> (Vec<String>, String) {
    let script = compile(source).unwrap_or_else(|err| panic!("{source}\n{err:?}"));
    let mut out = vec![];
    let roots = script.run(&mut out, 32).unwrap();
    (roots, String::from_utf8(out).unwrap())
}

#[test]
fn unmodified_playground_sources() {
    assert_eq!(
        run(include_str!("../../../examples/playground/config.yu")).1,
        "(port, just 8080)\n(service, just \"api\")\n"
    );
    assert_eq!(
        run(include_str!("../../../examples/playground/string-match.yu")).1,
        "GET color\nSET color = deep-blue\nuser alice\nunknown\n"
    );
}

#[test]
fn independent_string_methods_and_function_calls() {
    let source = r#"my x = "　林🍎あ  ".trim
my prefix = x.starts_with
my split = std::text::str::split_once "a==b"
(x.len, prefix "林", x.ends_with "🍎あ", x.eq "林🍎あ")
std::text::str::index_range_raw(x, 1, 2)
split "="
"a".split_once ""
"missing".split_once "="
"a".split ""
"🍎x🍎".split "🍎""#;
    assert_eq!(
        run(source).0,
        [
            "(3, true, true, true)",
            "\"🍎\"",
            "opt::just (\"a\", \"=b\")",
            "opt::just (\"\", \"a\")",
            "opt::nil",
            "[\"a\"]",
            "[\"\", \"x\", \"\"]"
        ]
    );
    assert!(matches!(
        compile(r#"std::text::str::index_range_raw "🍎" 0 2"#)
            .unwrap()
            .run(&mut vec![], 32),
        Err(RunError::Abort(_))
    ));
}

#[test]
fn trimmed_methods_and_partial_splits_match_the_free_functions() {
    let source = r#"my x = "　猫 🙂 "
my split = x.trim.split
(x.trim_start, std::text::str::trim_start x)
(x.trim_end, std::text::str::trim_end x)
(split " ", std::text::str::split (std::text::str::trim x) " ")"#;
    assert_eq!(
        run(source).0,
        [
            r#"("猫 🙂 ", "猫 🙂 ")"#,
            r#"("\u{3000}猫 🙂", "\u{3000}猫 🙂")"#,
            r#"(["猫", "🙂"], ["猫", "🙂"])"#,
        ]
    );
}

#[test]
fn decimal_width_changes_neither_the_grammar_nor_the_range() {
    let source = r#"for s in ["+9223372036854775807", "-9223372036854775808", "9223372036854775808", "-9223372036854775809", "+00000000000000000001", "0000000000000000000_", "00000000000000000000_"]:
    say s.to_int"#;
    assert_eq!(
        run(source).1,
        "just 9223372036854775807\njust -9223372036854775808\njust 9223372036854775808\njust -9223372036854775809\njust 1\nnil\nnil\n"
    );
}

#[test]
fn decimal_is_exact_and_rejects_non_digit_separators() {
    let source = r#"for s in ["", "-", "+", "+001", "-0", " 3", "３", "1_0", "12x", "-123456789012345678901234567890"]:
    say s.to_int"#;
    assert_eq!(
        run(source).1,
        "nil\nnil\nnil\njust 1\njust 0\nnil\nnil\nnil\nnil\njust -123456789012345678901234567890\n"
    );
    for bad in [
        r#""s".split 1"#,
        r#"my n: opt str = "1".to_int"#,
        r#"my xs: list int = "a".split " ""#,
        r#"std::text::str::len 1"#,
    ] {
        assert!(compile(bad).is_err(), "{bad}");
    }
}

#[test]
fn string_equality_checks_both_operands_in_both_entry_paths() {
    assert_eq!(
        run("my same x = x == \"a\"\nsame \"a\"\n\"a\" == \"b\"").0,
        ["true", "false"]
    );
    assert_eq!(
        run("my $s = \"x\"\n$s == \"x\"\n$s == \"X\"").0,
        ["true", "false"]
    );
    assert!(compile("\"a\" == 1").is_err());
    assert!(compile("my $s = \"x\"\n1 == $s").is_err());
}

#[test]
fn non_selected_payload_slots_stay_lazy_and_repeated_joins_keep_their_tags() {
    let source = r#"enum box 'a = none | some 'a
for i in 1..3:
    my v = if i == 1: box::some (i+1) else: if i == 2: box::none else: box::some (i+2)
    say (case v: box::some n -> n, box::none -> 0)"#;
    assert_eq!(run(source).1, "2\n0\n5\n");
    let aborted = r#"my $ok = false
my x = if $ok {builtin::abort "bad"; just 1} else {nil}
say x"#;
    assert_eq!(run(aborted).1, "nil\n");
}

#[test]
fn lists_of_tuples_check_every_mutable_column() {
    let s = r#"my $rows: list (int, str) = []
&rows = $rows + [(1,"a")]
&rows[0] = (2,"b")
$rows"#;
    assert_eq!(run(s).0, ["()", "()", "[(2, \"b\")]"]);
    for invalid in ["(1,2)", "(true,\"a\")", "(1,2,3)"] {
        assert!(
            compile(&s.replace("(1,\"a\")", invalid)).is_err(),
            "{invalid}"
        );
    }
}

#[test]
fn config_lookup_keeps_section_scope_and_the_last_duplicate() {
    let source = r##"my c = std::text::config::parse "#start
a = global
[x]
a = first
[y]
a = other
 [ x ]
bad
# a = ignored
 a = red=blue
empty =  "
my get_x = c.get "x"
(c.get "" "a", get_x "a", get_x "empty", get_x "absent", std::text::config::get c "y" "a")"##;
    assert_eq!(
        run(source).0,
        [
            r#"(opt::just "global", opt::just "red=blue", opt::just "", opt::nil, opt::just "other")"#
        ]
    );
}

#[test]
fn bundled_structure_is_private_and_does_not_alias_a_local_type() {
    let src = r#"struct config { n: int } with:
    our c.get = c.n
my local = config { n: 9 }
my c = std::text::config::parse "a=2"
"#;
    assert_eq!(
        run(&format!("{src}(local.get, c.get \"\" \"a\")")).0,
        ["(9, opt::just \"2\")"]
    );
    for bad in [
        "c.entries",
        "std::text::config::config { entries: [] }",
        "std::text::config::get local \"\" \"a\"",
    ] {
        assert!(compile(&format!("{src}{bad}")).is_err(), "{bad}");
    }
}

#[test]
fn library_constructors_and_annotations_keep_their_defining_scope() {
    let body = "my c = std::text::config::parse \"k=v\"\nsay (c.get \"\" \"k\")";
    for decl in [
        "type config = int",
        "enum opt 'a = nope | okay 'a",
        "enum choice = just | foo\nuse choice::*",
    ] {
        assert_eq!(run(&format!("{decl}\n{body}")).1, "just \"v\"\n");
    }
}

#[test]
fn long_configuration_uses_a_fixed_loop_image() {
    let config = |n| {
        compile(&format!(
            "my c = std::text::config::parse \"{}k=end\"\nc.get \"\" \"k\"",
            "k=x\\n".repeat(n)
        ))
        .unwrap()
    };
    let long = config(4096);
    assert_eq!(long.control_words(), config(1).control_words());
    assert_eq!(long.run(&mut Vec::new(), 8).unwrap(), ["opt::just \"end\""]);
}

#[test]
fn str_methods_and_paths_have_the_same_schemes_before_specialization() {
    let lib = Prelude::standard().unwrap();
    for prefix in [
        "",
        "use std::text::str::*\n",
        "my before = \" abc \".trim\n",
    ] {
        let src = format!(
            r#"{prefix}our via_path x = std::text::str::trim x
our twice (line:str) =
    my clean = line.trim
    clean.trim
our starts (s:str) = s.starts_with
our number (s:str) = s.to_int
our once (s:str) = s.split_once "="
our pieces (s:str) = s.split ","
our field x = x.trim
(twice " abc ", field {{trim: 4}})"#
        );
        let (script, types) = lib.inspect_script(src.into()).unwrap();
        let expected = [
            ("via_path", "str -> str"),
            ("twice", "str -> str"),
            ("starts", "str -> str -> bool"),
            ("number", "str -> opt int"),
            ("once", "str -> opt (str, str)"),
            ("pieces", "str -> list str"),
            ("field", "{trim: 'a} -> 'a"),
        ];
        assert_eq!(
            types,
            expected.map(|(name, ty)| (name.into(), Some(ty.into())))
        );
        assert_eq!(script.run(&mut Vec::new(), 64).unwrap(), [r#"("abc", 4)"#]);
    }
    let demand = "our bad (s:str)=s.trim + 1";
    assert!(compile(demand).is_ok());
    for src in [
        "our bad (s:str)=s.trim + 1\nbad \"abc\"",
        "our bad x = std::text::str::len 1",
    ] {
        assert!(matches!(
            compile(src).err().unwrap().cause,
            yu_core::effect::nominal::syntax::Cause::InconsistentTypes
        ));
    }
}

#[test]
fn bytes_and_paths_keep_their_defining_names_before_specialization() {
    let lib = Prelude::standard().unwrap();
    let src = r#"struct bytes {n: int}
our local (v: bytes) = v.n
our encode x = builtin::string_to_bytes x
our convert x = std::text::str::to_bytes x
our cat a b = (convert a).concat (encode b)
our as_path x = std::text::path::of_bytes x
our from_path (p: std::text::path::path) = p.to_bytes
our size x = (as_path (encode x)).to_bytes.len
our decode x = std::text::bytes::to_utf8_lossy x
our empty x = (convert x).is_empty
our shown x = (as_path (convert x)).show
(size "天", decode (cat "é" "a"), empty "")"#;
    let (script, types) = lib.inspect_script(src.into()).unwrap();
    let expected = [
        ("local", "bytes -> int"),
        ("encode", "str -> std::text::bytes::bytes"),
        ("convert", "str -> std::text::bytes::bytes"),
        ("cat", "str -> str -> std::text::bytes::bytes"),
        (
            "as_path",
            "std::text::bytes::bytes -> std::text::path::path",
        ),
        (
            "from_path",
            "std::text::path::path -> std::text::bytes::bytes",
        ),
        ("size", "str -> int"),
        ("decode", "std::text::bytes::bytes -> str"),
        ("empty", "str -> bool"),
        ("shown", "str -> str"),
    ];
    assert_eq!(
        types,
        expected.map(|(name, ty)| (name.into(), Some(ty.into())))
    );
    assert_eq!(
        script.run(&mut Vec::new(), 64).unwrap(),
        [r#"(3, "éa", true)"#]
    );
}

#[test]
fn non_specialized_calls_cannot_open_or_forge_bytes() {
    let lib = Prelude::standard().unwrap();
    for src in [
        "our bad () = std::text::str::to_bytes 1",
        "our bad x = (std::text::str::to_bytes x).concat [1]",
        "our bad x = std::text::bytes::concat (std::text::str::to_bytes x) [1]",
        "our bad x = (std::text::str::to_bytes x).data",
        "use std::text::bytes::*\nour bad x = (std::text::str::to_bytes x).data",
        "our bad x = (std::text::path::of_bytes x).raw",
        "our bad () = std::text::path::of_bytes [97]",
        "our bad x = builtin::bytes_to_utf8_lossy (builtin::string_to_bytes x)",
        "struct bytes {n: int}\nour local (v: bytes) = v.n\nour bad x = local (builtin::string_to_bytes x)",
    ] {
        assert!(
            matches!(
                lib.compile_script(src.into()).err().unwrap().cause,
                yu_core::effect::nominal::syntax::Cause::InconsistentTypes
            ),
            "{src}"
        );
    }
}

#[test]
fn paths_keep_opaque_bytes_and_count_utf8_octets() {
    let src = r#"my a = std::text::str::to_bytes "天"
my b = std::text::str::to_bytes "é"
my c = a.concat b
my path = std::text::path::of_bytes c
my show(p: std::text::path::path) = p.show
(a.len, b.len, c.len, std::text::bytes::index_raw a 0, show path, std::text::bytes::eq c path.to_bytes, std::text::bytes::eq a b, c.to_utf8_lossy, (std::text::str::to_bytes "").is_empty)"#;
    assert_eq!(
        run(src).0,
        [r#"(3, 2, 5, 229, "天é", true, false, "天é", true)"#]
    );
    assert_eq!(
        run("builtin::bytes_to_utf8_lossy [97,255,98]").0,
        [r#""a�b""#]
    );
    assert!(matches!(
        compile("builtin::bytes_to_utf8_lossy [256]")
            .unwrap()
            .run(&mut Vec::new(), 32),
        Err(RunError::Abort(_))
    ));
    assert!(matches!(
        compile(r#"std::text::path::of_bytes "abc""#)
            .err()
            .unwrap()
            .cause,
        yu_core::effect::nominal::syntax::Cause::InconsistentTypes
    ));
    for src in [
        "std::text::bytes::bytes {data:[257]}",
        "std::text::path::path {raw:1}",
        r#"(std::text::str::to_bytes "x").data"#,
        r#"std::text::bytes::len "str""#,
        r#"my view(b: std::text::bytes::bytes) = b.len
view (std::text::path::of_bytes (std::text::str::to_bytes "abc"))"#,
    ] {
        assert!(compile(src).is_err(), "{src}");
    }
}

#[test]
fn text_indices_and_matches_use_whole_grapheme_clusters() {
    let src = r#"my s = "á👨‍👩‍👦b"
(s.len, std::text::str::index_range_raw s 1 2, s.starts_with "a", "á".ends_with "́", "áa".split "a", "áa".split_once "a", (std::text::str::to_bytes "á").len)"#;
    assert_eq!(
        run(src).0,
        [format!(
            r#"(3, {family:?}, false, false, [{accent:?}, ""], opt::just ({accent:?}, ""), 3)"#,
            family = "👨‍👩‍👦",
            accent = "á"
        )]
    );
}

#[test]
fn replacing_one_match_and_splicing_take_complete_text_elements() {
    let src = r#"("abab".replace_once "a" "c", "a".replace_once "" "b", "a".replace_once "x" "y", std::text::str::splice_raw "á👨‍👩‍👦b" 0 2 "X")"#;
    assert_eq!(run(src).0, [r#"("cbab", "a", "a", "Xb")"#]);
}

#[test]
fn byte_equality_uses_the_element_sequence_in_the_defining_scope() {
    let source = r#"pub same x y = std::text::bytes::eq x y
my a = std::text::str::to_bytes "日"
my b = std::text::str::to_bytes "a"
(same (a.concat b) (std::text::str::to_bytes "日a"),same (b.concat a) (a.concat b),same a a,same a b)"#;
    let (script, types) = Prelude::standard()
        .unwrap()
        .inspect_script(source.into())
        .unwrap();
    assert_eq!(
        types,
        [(
            "same".into(),
            Some("std::text::bytes::bytes -> std::text::bytes::bytes -> bool".into())
        )]
    );
    assert_eq!(
        script.run(&mut Vec::new(), 64).unwrap(),
        ["(true, false, true, false)"]
    );
}

#[test]
fn line_view_schemes_select_nominal_methods_before_fold_defaults() {
    let src = r#"our view (s:str) = s.lines
our line (s:str) = s.lines.each
our all (s:str) = s.lines.each.list
our size s = std::text::str::line_count s
our extent s i = std::text::str::line_range s i
our slice s i = std::text::str::index_range s i
our read (s:str) i = s.lines.index i
our collect (s:str) = ((s.lines.each).replace_once "todo:" "done:").list"#;
    let (_, types) = Prelude::standard()
        .unwrap()
        .inspect_script(src.into())
        .unwrap();
    assert_eq!(
        types,
        [
            ("view", "str -> std::text::str::lines"),
            ("line", "str -> [nondet] str"),
            ("all", "str -> list str"),
            ("size", "str -> int"),
            ("extent", "str -> int -> range"),
            ("slice", "str -> range -> str"),
            ("read", "str -> int -> str"),
            ("collect", "str -> list str")
        ]
        .map(|(name, ty)| (name.into(), Some(ty.into())))
    );
}

#[test]
fn line_view_uses_grapheme_offsets_and_keeps_lf_and_last_empty_line() {
    let src = r#"my s = "é\r\n🍎\rx\n"
std::text::str::line_count s
std::text::str::line_count ""
s.lines.each.list
"".lines.each.list
s.lines.index 1
s.lines.index 3
std::text::str::index_range s (2..)
std::text::str::index_range s (2..3)
s.lines.fold 0 (\n t -> n + t.len)"#;
    assert_eq!(
        run(src).0,
        [
            "3",
            "1",
            r#"["e\u{301}\r\n", "🍎\rx\n", ""]"#,
            r#"[""]"#,
            r#""🍎\rx\n""#,
            r#""""#,
            r#""🍎\rx\n""#,
            r#""🍎\r""#,
            "6"
        ]
    );
    for invalid in [
        r#""s".lines.index 2"#,
        r#"std::text::str::index_range "s" (1..2)"#,
    ] {
        assert!(matches!(
            compile(invalid).unwrap().run(&mut vec![], 32),
            Err(RunError::Abort(_))
        ));
    }
}

#[test]
fn editing_the_source_during_each_preserves_the_value_snapshot() {
    let prefix = r#"use std::control::nondet::*
use std::control::var::*
use std::text::str::*
my $doc = "keep\ntodo: one\nskip\ntodo: two"
"#;
    let guarded = r#"my edit_line = \line ->
    guard (line.starts_with "todo:")
    my rewritten = line.replace_once "todo:" "done:"
    &doc = $doc.replace_once line rewritten
    rewritten
my touched = (edit_line $doc.lines.each).list
("touched", touched, "after", $doc).say"#;
    let qualified = guarded
        .replace("line.starts_with", "std::text::str::starts_with line")
        .replace("line.replace_once", "std::text::str::replace_once line")
        .replace("$doc.replace_once", "std::text::str::replace_once $doc");
    for body in [guarded, &qualified] {
        assert_eq!(
            run(&format!("{prefix}{body}")).1,
            "(touched, [done: one\n, done: two], after, keep\ndone: one\nskip\ndone: two)\n"
        );
    }
    let chain = r#"my touched = (($doc.lines.each).replace_once "todo:" "done:").list
("touched", touched).say"#;
    assert_eq!(
        run(&format!("{prefix}{chain}")).1,
        "(touched, [keep\n, done: one\n, skip\n, done: two])\n"
    );
}

#[test]
fn line_references_recompute_offsets_on_each_update() {
    let src = r#"my $doc = "a\nx\nz"
my lines = std::text::str::line_view &doc
my middle = lines.index 1
(&doc.lines.index 0).update (\s -> "longer\n")
middle.update (\s -> s.replace_once "x" "new")
(middle.get(), $doc)"#;
    assert_eq!(run(src).0, ["()", "()", r#"("new\n", "longer\nnew\nz")"#]);
    for invalid in [
        "my $doc = 1\nmy x = &doc.lines\n1",
        "our f () = {my $doc=1; std::text::str::line_view &doc}",
        "our reveal &doc = &doc.lines.source",
    ] {
        assert!(compile(invalid).is_err(), "{invalid}");
    }
}

#[test]
fn line_reference_each_returns_one_unit_for_each_original_line() {
    let src = r#"my $doc = "keep\ntodo: one\nskip\ntodo: two"
(&doc.lines.each.replace_once "todo:" "complete:").list
$doc"#;
    assert_eq!(
        run(src).0,
        [
            "[(), (), (), ()]",
            r#""keep\ncomplete: one\nskip\ncomplete: two""#
        ]
    );
}

#[test]
fn config_load_has_the_host_row_and_parse_needs_no_host() {
    let lib = Prelude::standard().unwrap();
    let src = r#"pub load path = std::text::config::load path
pub parse text = std::text::config::parse text
pub port text = (parse text).get "" "port"
pub pairs (p: list (str, str)) = p"#;
    let (_, types) = lib.inspect_script(src.into()).unwrap();
    assert_eq!(
        types
            .iter()
            .map(|(_, t)| t.as_deref().unwrap())
            .collect::<Vec<_>>(),
        [
            "str -> [file, std::io::file::io_err] std::text::config::config",
            "str -> std::text::config::config",
            "str -> opt str",
            "list (str, str) -> list (str, str)",
        ]
    );
    assert!(compile(&format!("{src}\npairs [(\"k\", 1)]")).is_err());
    let program = r##"my c = catch std::text::config::load "/mock":
    std::io::file::file::load path, k -> k (result::ok ("path=" + path.show + "\n#x=no\n[s]\nx=1\n[s]\nx=2"))
    v -> v
(c.get "" "path", c.get "" "#x", c.get "s" "x")"##;
    let image = compile(program).unwrap();
    assert_eq!(
        image
            .run_with_host(
                &mut vec![],
                100,
                yu_core::effect::nominal::syntax::script::Host::Unsupported
            )
            .unwrap(),
        [r#"(opt::just "/mock", opt::nil, opt::just "2")"#]
    );
}

#[test]
fn range_assignment_exposes_the_invariant_contents_and_the_reference_row() {
    let src = r#"act ask:
    pub get: () -> str
our edit &doc =
    &doc[1..<2] = ask::get()
our local r t =
    my $doc = "abc"
    &doc[r] = t
    $doc
our alias (d: ref 'e str) r t =
    my &doc = d
    &doc[r] = t
my h (x: [ask] _) = catch x:
    ask::get(), k -> k "XY"
my $doc = "abcd"
h: edit &doc
$doc"#;
    let (_, types) = Prelude::standard()
        .unwrap()
        .inspect_script(src.into())
        .unwrap();
    assert_eq!(types[0].1.as_deref(), Some("ref 'e str -> ['e, ask] ()"));
    assert_eq!(types[1].1.as_deref(), Some("range -> str -> str"));
    assert_eq!(
        types[2].1.as_deref(),
        Some("ref 'e str -> range -> str -> ['e] ()")
    );
    assert_eq!(run(src).0, ["()", r#""aXYcd""#]);
    for invalid in [
        r#"our bad &doc =
    &doc[0..<1] = true"#,
        r#"our bad (d: ref 'e str) r =
    my &doc = d
    &doc[r] = 1"#,
        r#"my $doc = [1,2]
&doc[0..<1] = "x""#,
        r#"my $doc = "abc"
&doc[false] = "x""#,
        r#"our edit &doc =
    &doc[1..<2] = "x"
my $n = 1
edit &n"#,
    ] {
        assert!(
            matches!(
                compile(invalid).err().unwrap().cause,
                yu_core::effect::nominal::syntax::Cause::InconsistentTypes
            ),
            "{invalid}"
        );
    }
}

#[test]
fn range_assignment_captures_arguments_once_and_checks_each_callback_input() {
    let src = r#"my $doc = "abcd"
my &alias = ref { run: \f -> &doc = f (f $doc) }
&alias[{say "key"; 1..<2}] = {say "rhs"; "XY"}
$doc"#;
    let (roots, out) = run(src);
    assert_eq!(out, "key\nrhs\n");
    assert_eq!(roots, ["()", r#""aXYYcd""#]);
    assert_eq!(
        run(r#"my &alias = ref { run: \f -> () }
&alias[99..] = "unused""#)
        .0,
        ["()"]
    );
    // First invocation shortens the document. The same upper bound is
    // now out of range even though it was valid in the original string.
    assert!(matches!(
        compile(&src.replace("1..<2", "1..<4").replace("XY", "x"))
            .unwrap()
            .run(&mut vec![], 32),
        Err(RunError::Abort(_))
    ));
}

#[test]
fn string_writes_share_checked_grapheme_bounds_with_reads() {
    let src = r#"my $doc = "é\r\n😀X"
&doc[0..<1] = "a"
&doc[1..1] = "b"
&doc[2..<2] = "!"
my r = if false: 1..<2 else: 3..
std::text::str::index_range $doc r
&doc[r] = "z"
$doc"#;
    assert_eq!(
        run(src).0,
        ["()", "()", "()", r#""😀X""#, "()", r#""ab!z""#]
    );
    for range in ["2..<1", "0..3", "4..", "(-1)..1"] {
        let src = format!("my $doc = \"abc\"\n&doc[{range}] = \"x\"");
        assert!(
            matches!(
                compile(&src).unwrap().run(&mut vec![], 32),
                Err(RunError::Abort(_))
            ),
            "{range}"
        );
    }
}

#[test]
fn one_range_witness_constrains_all_writes_through_the_same_reference() {
    let lib = Prelude::standard().unwrap();
    for (a, b) in [("key", "1..<2"), ("1..<2", "key")] {
        let src = format!("our edit &doc key =\n    &doc[{a}] = \"x\"\n    &doc[{b}] = \"y\"");
        let (_, types) = lib.inspect_script(src.into()).unwrap();
        assert_eq!(
            types[0].1.as_deref(),
            Some("ref 'e str -> range -> ['e] ()")
        );
    }
}

#[test]
fn a_late_string_write_constrains_repeated_writes_through_a_long_key_alias() {
    let mut body = String::from("our edit &doc key =\n    my a0 = key\n");
    for i in 1..32 {
        body.push_str(&format!("    my a{i} = a{}\n", i - 1));
    }
    body.push_str(&"    &doc[a31] = \"a\"\n".repeat(32));
    body.push_str("    &doc[0..<1] = \"b\"\nmy $s = \"xx\"\n");
    assert_eq!(run(&format!("{body}edit &s (1..<2)\nsay $s\n")).1, "ba\n");
    let bad = format!("{body}edit &s 1\nsay $s\n");
    let err = compile(&bad).err().unwrap();
    assert!(matches!(
        err.cause,
        yu_core::effect::nominal::syntax::Cause::InconsistentTypes
    ));
    assert_eq!(&bad[err.range], "edit &s 1");
}

#[test]
fn find_preserves_bound_constructors_in_nested_patterns() {
    let source = r#"our range_pair(value: opt range): (int, int) = case value:
    just (range::within (bound::included start, bound::excluded end)) -> (start, end)
    _ -> (-1, -1)
(range_pair ("é🍎abc".find "bc"), range_pair ("abc".find ""),
 range_pair ("é".find "e"), range_pair (just (1..2)),
 range_pair (just (1..<3)), range_pair (just (std::data::range::exclusive 0 3)))"#;
    let (script, types) = Prelude::standard()
        .unwrap()
        .inspect_script(source.into())
        .unwrap();
    assert_eq!(
        types,
        [("range_pair".into(), Some("opt range -> (int, int)".into()))]
    );
    assert_eq!(
        script.run(&mut vec![], 64).unwrap(),
        ["((3, 5), (0, 0), (-1, -1), (-1, -1), (1, 3), (-1, -1))"]
    );
    assert_eq!(run(r#"std::text::str::index_range "abc" (range::within (bound::included 0, bound::excluded 1))"#).0, [r#""a""#]);
    for bad in [
        "included 1",
        "within (bound::unbounded,bound::unbounded)",
        "range::within 4",
        "range::within (1, 2)",
        "bound::included true",
    ] {
        assert!(compile(bad).is_err(), "{bad}");
    }
}

#[test]
fn search_repeat_join_and_trim_are_typed_before_use() {
    let lib = Prelude::standard().unwrap();
    for prefix in [
        "",
        "my before = (1..<3)\n",
        "my before = [\"a\"].join \"\"\n",
    ] {
        let src = format!(
            r#"{prefix}our find s p = std::text::str::find s p
our contains (s:str) p = s.contains p
our repeat (s:str) n = s.repeat n
our join xs sep = std::text::str::join xs sep
our join2 (xs:list str) sep = xs.join sep
our left (s:str) = s.trim_start
our right (s:str) = s.trim_end
"#
        );
        let (_, types) = lib.inspect_script(src.into()).unwrap();
        let expected = [
            ("find", "str -> str -> opt range"),
            ("contains", "str -> str -> bool"),
            ("repeat", "str -> int -> str"),
            ("join", "list str -> str -> str"),
            ("join2", "list str -> str -> str"),
            ("left", "str -> str"),
            ("right", "str -> str"),
        ];
        assert_eq!(
            types,
            expected.map(|(name, ty)| (name.into(), Some(ty.into())))
        );
    }
    assert_eq!(run(r#"("é".contains "e", "a".contains "", ["x","","y"].join "-", std::text::str::join [] ".",
        ("ab".repeat 5000).len, std::text::str::repeat "x" -2, " \tx ".trim_start, " x \r\n".trim_end)"#).0,
        [r#"(false, true, "x--y", "", 10000, "", "x ", " x")"#]);
}

#[test]
fn string_ranges_validate_original_payloads_before_shifting() {
    for range in [
        "0..(-1)",
        "(-1)<..",
        "std::data::range::exclusive (-1) 1",
        "if true: 0..(-1) else: 0..<0",
    ] {
        for op in ["std::text::str::index_range $doc r", "&doc[r] = \"x\""] {
            let source = format!("my $doc = \"abc\"\nmy r = {range}\n{op}");
            assert!(
                matches!(
                    compile(&source).unwrap().run(&mut vec![], 64),
                    Err(RunError::Abort(_))
                ),
                "{source}"
            );
        }
    }
    let source = r#"my $doc = "abc"
my r = if false: 0..(-1) else: 0..<0
std::text::str::index_range $doc r
&doc[r] = "x"
$doc"#;
    assert_eq!(run(source).0, [r#""""#, "()", r#""xabc""#]);
}

#[test]
fn config_sections_keep_empty_headers_reopened_groups_and_all_duplicates() {
    let source = r#"our sections c = std::text::config::sections c
our section_view(s: std::text::config::section): (str, list (str, str)) =
    (s.name, s.entries)
my c = std::text::config::parse "[db]\nport = 8\n[empty]\n[db]\nport=9\n#ignored=x\n[tail]"
my rows: list std::text::config::section = c.sections
my pairs: list (str, list (str, str)) = rows.map section_view
(c.get "db" "port", pairs, rows[1].entries, rows[2].name)"#;
    let lib = Prelude::standard().unwrap();
    for prefix in ["", "my before = std::io::file::meta\n", ""] {
        let (script, types) = lib
            .inspect_script(format!("{prefix}{source}").into())
            .unwrap();
        assert_eq!(
            types[0].1.as_deref(),
            Some("std::text::config::config -> list (std::text::config::section)")
        );
        assert_eq!(
            types[1].1.as_deref(),
            Some("std::text::config::section -> (str, list (str, str))")
        );
        assert_eq!(
            script.run(&mut vec![], 64).unwrap(),
            [
                r#"(opt::just "9", [("", []), ("db", [("port", "8"), ("port", "9")]), ("empty", []), ("tail", [])], [("port", "8"), ("port", "9")], "empty")"#
            ]
        );
    }
    assert_eq!(
        run(r#"(std::text::config::parse "").sections"#).0,
        [r#"[section { name: "", entries: [] }]"#]
    );
    assert!(compile("our leak p = (std::text::config::parse p).names").is_err());
}

#[test]
fn nested_lists_keep_row_boundaries_in_projection_and_mapping() {
    let src = r#"my xs: list (list (int, str)) = [[], [(1,"A"),(2,"B")], [], [(3,"C")]]
my twice = xs + xs
(twice[5], twice[0], twice[7], xs.map (\part -> part + [(0, "!")]))"#;
    assert_eq!(
        run(src).0,
        [
            r#"([(1, "A"), (2, "B")], [], [(3, "C")], [[(0, "!")], [(1, "A"), (2, "B"), (0, "!")], [(0, "!")], [(3, "C"), (0, "!")]])"#
        ]
    );
    assert!(matches!(
        compile("[[], [2]][2]").unwrap().run(&mut vec![], 64),
        Err(RunError::Abort(_))
    ));
    assert!(compile("my a: list int = [1]\nmy b: list float = [2.0]\n[a,b]").is_err());
}

#[test]
fn map_applies_the_callback_once_per_element_and_keeps_its_row() {
    let source = r#"our transform xs f = std::data::list::map xs f
my visit x =
    say x
    (x,x)
[].map visit
[1,2,3].map visit"#;
    let (script, types) = Prelude::standard()
        .unwrap()
        .inspect_script(source.into())
        .unwrap();
    assert_eq!(
        types[0].1.as_deref(),
        Some("list 'a -> ('a -> ['e] 'b) -> ['e] list 'b")
    );
    let mut out = Vec::new();
    assert_eq!(
        script.run(&mut out, 64).unwrap(),
        ["[]", "[(1, 1), (2, 2), (3, 3)]"]
    );
    assert_eq!(out, b"1\n2\n3\n");
}

#[test]
fn qualified_str_concat_is_a_binary_string_function() {
    assert_eq!(
        run("my cat x y = std::text::str::concat x y\nsay (cat \"a\" \"β\")").1,
        "aβ\n"
    );
    assert!(compile("std::text::str::concat 1 \"a\"").is_err());
}

#[test]
fn builtin_positions_can_share_a_call_tail_or_continue_into_the_next_one() {
    let src = r#"say: builtin::str_partition("left right", " ")
say: builtin::int_div(9, 3)
say: builtin::int_div(9)(3)
say: builtin::int_div 9: 3
say: builtin::str_index_range_raw("abcdef", 1, 4)
say: builtin::str_index_range_raw("abcdef")(1, 4)
say: builtin::str_index_range_raw("abcdef", 1) 4
say: builtin::str_index_range("abcdef", 1..<4).len"#;
    assert_eq!(
        run(src).1,
        "(true, left, right)\n3\n3\n3\nbcd\nbcd\nbcd\n3\n"
    );
    for invalid in [
        "builtin::int_div(9)",
        "builtin::int_div(9, 3, 2)",
        "builtin::int_div(x=9, 3)",
        "builtin::int_div((), 3)",
        "builtin::int_div()(3)",
        r#"builtin::str_index_range("abcdef", 1..<4, 5)"#,
    ] {
        assert!(compile(invalid).is_err(), "{invalid}");
    }
}

#[test]
fn builtin_positions_are_evaluated_left_to_right_once() {
    let src = r#"my trace x = { say x; x }
say: builtin::str_index_range_raw(trace "abcd", trace 1, trace 3)"#;
    assert_eq!(run(src).1, "abcd\n1\n3\nbc\n");
}

#[test]
fn line_fold_can_be_reused_and_visits_the_final_fragment_once() {
    let src = r#"my s = "a\nb\n"
my count = s.lines.fold 0
count (\n t -> n + 1)
count (\n t -> n + t.len)
"".lines.fold 0 (\n _ -> n + 1)
"\n\n".lines.fold [] (\xs t -> xs + [t])
"x\r\n🍎\ré".lines.fold [] (\xs t -> xs + [t])"#;
    assert_eq!(
        run(src).0,
        [
            "3",
            "4",
            "1",
            r#"["\n", "\n", ""]"#,
            r#"["x\r\n", "🍎\re\u{301}"]"#
        ]
    );
}

#[test]
fn line_fold_resumes_each_choice_and_respects_early_exit() {
    let branches = r#"my s = "A\nB\nC"
my step acc line =
    if line == "A\n": acc + (each ["a", "b"])
    else: acc + line
(s.lines.fold "" step).list"#;
    assert_eq!(run(branches).0, [r#"["aB\nC", "bB\nC"]"#]);
    let stop = r#"my s = "a\nb\n"
act stop:
    our done: str -> never
catch s.lines.fold "" (\a t -> {say t; stop::done t}):
    stop::done t, _ -> t
    x -> x"#;
    assert_eq!(run(stop), (vec![r#""a\n""#.into()], "a\n\n".into()));
}

#[test]
fn ascii_fields_do_not_cut_crlf_or_the_first_part_of_a_cluster() {
    let src = r#"my s = "1,2\r\n3,4\n"
s.len
s.split "\n"
s.split_once "\n"
s.split ","
"\r\n\n\n".split_once "\n\n"
" ́1 ".trim
"1,́2,3".split_once ","
"1,́2,3".split ","
"1\r\n2\r\r\n".len"#;
    assert_eq!(
        run(src).0,
        [
            "8",
            r#"["1,2\r\n3,4", ""]"#,
            r#"opt::just ("1,2\r\n3,4", "")"#,
            r#"["1", "2\r\n3", "4\n"]"#,
            r#"opt::just ("\r\n", "")"#,
            r#"" \u{301}1""#,
            r#"opt::just ("1,\u{301}2", "3")"#,
            r#"["1,\u{301}2", "3"]"#,
            "5",
        ]
    );
}

#[test]
fn repeated_primitive_calls_evaluate_current_arguments_in_order() {
    let source = r#"my test x y = builtin::str_starts_with ({say x; x}) ({say y; y})
my first = test "猫a" "猫"
my second = test "犬b" "猫"
(first, second)"#;
    let (roots, output) = run(source);
    assert_eq!(roots, ["(true, false)"]);
    assert_eq!(output, "猫a\n猫\n犬b\n猫\n");
}

#[test]
fn cached_primitive_heads_preserve_trailing_calls_and_binary_operands() {
    let source = r#"my n s = builtin::str_len s + 4
my leading s = (builtin::str_trim s).starts_with "猫"
(n "x", n "猫a", leading " 猫", leading " 犬")"#;
    assert_eq!(run(source).0, ["(5, 6, true, false)"]);
}

#[test]
fn repeated_primitive_operands_use_each_receiver_and_partial_argument() {
    let source = r#"my first = " 猫や犬 ".trim.starts_with
my second = " 犬や猫 ".trim.starts_with
(first "猫", second "猫", first "犬", second "犬")"#;
    assert_eq!(run(source).0, ["(true, false, false, true)"]);
}

#[test]
fn mapped_byte_pairs_use_octet_lengths_and_keep_duplicate_names() {
    let source = r#"my pairs = ["", "天", "ab"].map: \s -> ("x", std::text::str::to_bytes s)
say: pairs.map: \(k,v) -> (k, v.len, v.to_utf8_lossy)
say: pairs.fold 0: \n (_,v) -> n + v.len
my empty = (0..<0).map(\i -> ("y", std::text::str::to_bytes "empty"))
say: builtin::length empty
say: pairs.map: \(_,v) -> (v.concat v).len"#;
    assert_eq!(
        run(source).1,
        "[(x, 0, ), (x, 3, 天), (x, 2, ab)]\n5\n0\n[0, 6, 4]\n"
    );
}

#[test]
fn a_path_read_from_a_column_keeps_its_companion_and_its_privacy() {
    let source = r#"my paths = ["", "天", "ab"].map: \s -> std::text::path::of_bytes: std::text::str::to_bytes s
say: paths[1].show
say: paths.map: \p -> (p.show, p.to_bytes.len)
say: paths.fold "": \s p -> s + p.show
say: result::ok paths"#;
    assert_eq!(
        run(source).1,
        "天\n[(, 0), (天, 3), (ab, 2)]\n天ab\nok [\"\", \"天\", \"ab\"]\n"
    );
    for expr in [
        r#"say: paths[1].raw"#,
        r#"say: paths.map: \p -> p.raw"#,
        r#"say: paths.map: \p -> p.to_bytes.data"#,
        r#"say: paths.map: \p -> p.to_bytes"#,
    ] {
        let prefix = source.lines().next().unwrap();
        assert!(compile(&format!("{prefix}\n{expr}")).is_err(), "{expr}");
    }
}

#[test]
fn indexing_and_parsing_share_the_opaque_grapheme_type() {
    let src = r#"use std::text::parse::*
pub letter (c:char) = c.to_string
my get = std::text::str::index_raw "が👩‍🚀"
say: letter (get 0)
say: letter (get 1)
say: read_prefix "🍒!" (\() -> letter (parse::item()))"#;
    assert_eq!(run(src).1, "が\n👩‍🚀\nok {rest: \"!\", value: \"🍒\"}\n");
    for index in ["(-1)", "1", "9223372036854775808"] {
        let src = format!("say: (std::text::str::index_raw \"が\" {index}).to_string");
        assert!(
            matches!(
                compile(&src).unwrap().run(&mut vec![], 32),
                Err(RunError::Abort(_))
            ),
            "{src}"
        );
    }
}

#[test]
fn grapheme_columns_preserve_identity_and_keep_their_contents_private() {
    let src = r#"pub take(s:str, i:int):char = std::text::str::index_raw s i
my xs:list char = [0,1].map (take "が👩‍🚀")
say xs[0].to_string
say xs[1].to_string
say: xs.map (\c -> c.to_string)"#;
    assert_eq!(run(src).1, "が\n👩‍🚀\n[が, 👩‍🚀]\n");
    let src = r#"struct char {value:int}
my a:char = char {value:1}
my b = std::text::str::index_raw "a" 0
say (a.value,b.to_string)"#;
    assert_eq!(run(src).1, "(1, a)\n");
    for bad in [
        r#"my f () = char {text:"ab",}"#,
        r#"my f(c:char) = c.text"#,
        r#"my a:char = "abc""#,
        r#"struct char {text:str}
my a:char = std::text::str::index_raw "a" 0"#,
        r#"my xs:list char = ["a"]"#,
        r#"my xs:list str = [std::text::str::index_raw "abc" 0]"#,
    ] {
        assert!(compile(bad).is_err(), "{bad}");
    }
}
