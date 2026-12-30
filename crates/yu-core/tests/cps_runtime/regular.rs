//! Compare the same checked module on the reference VM, the register
//! machine, and the observed and standalone builds.
use super::*;

#[test]
fn priority_and_empty_matches_are_observable() {
    check(
        r#"use std::text::regex::*
say: is_match "あ" "いあ"
say: is_match "x" "abc"
say: find "a|ab" "zab"
say: find "ab|a" "zab"
say: find "a.*?b" "xa1b2b"
say: find "a.*b" "xa1b2b"
say: find "x" "ab"
say: find "" "xy"
say: find_all "a+" "caata"
say: find_all "aa" "aaa"
say: find_all "" "αβ"
say: find_all "x" "abc""#,
        concat!(
            "ok true\nok false\n",
            "ok(just \"a\")\nok(just \"ab\")\n",
            "ok(just \"a1b\")\nok(just \"a1b2b\")\n",
            "ok nil\nok(just \"\")\n",
            "ok [\"aa\", \"a\"]\nok [\"aa\"]\n",
            "ok [\"\", \"\", \"\"]\nok []\n",
        ),
    );
}

#[test]
fn capture_zero_is_the_match_and_an_empty_group_is_present() {
    check(
        r#"use std::text::regex::captures
say: captures "(a)?()(β)" "zββ"
say: captures "(a)" "b"
say: captures "" ""
say: captures "(?:x)(?<a>α)|b" "xyb"
say: captures "(?:x)(?<a>α)|b" "xαb"
say: captures "e(\\p{M})" "e\u{301}"
case captures "e(\\p{M})" "e\u{301}":
    result::ok [just whole, just part] -> say (whole == "e\u{301}", part == "\u{301}")
    _ -> say false"#,
        concat!(
            "ok [just \"β\", nil, just \"\", just \"β\"]\n",
            "ok []\nok [just \"\"]\nok [just \"b\", nil]\n",
            "ok [just \"xα\", just \"α\"]\n",
            // §7.6 quotes constructor arguments, including combining marks.
            "ok [just \"e\\u{301}\", just \"\\u{301}\"]\n(true, true)\n",
        ),
    );
    check(
        r#"case std::text::regex::captures "(" "abc":
    result::ok _ -> say false
    result::err why -> say: why.len > 0"#,
        "true\n",
    );
}

#[test]
fn capture_interface_is_complete_without_a_concrete_call() {
    let lib = Prelude::standard().unwrap();
    let src = "use std::text::regex::captures\npub pick p s = captures p s";
    for _ in 0..2 {
        let script = lib.compile_script(src.into()).unwrap();
        assert_eq!(
            script.schemes()[0].1.to_string(),
            "str -> str -> result (list (opt str)) str"
        );
    }
    for src in [
        r#"say: std::text::regex::captures 4 "x""#,
        r#"say: std::text::regex::captures "x" true"#,
        "use std::text::regex::*\nsay: builtin::regex_captures \"x\" \"x\"",
    ] {
        assert!(lib.compile_script(src.into()).is_err(), "{src}");
    }
}

#[test]
fn matching_uses_unicode_scalars_inside_grapheme_clusters() {
    check(
        r#"say: std::text::regex::find "e" "e\u{301}"
say: std::text::regex::find_all "\\p{Greek}+" "aΩκαbπ"
say: std::text::regex::split "\\p{M}" "e\u{301}o"
say: std::text::regex::replace_all "\\p{M}" "e\u{301}o" "!""#,
        "ok(just \"e\")\nok [\"Ωκα\", \"π\"]\nok [\"e\", \"o\"]\nok \"e!o\"\n",
    );
}

#[test]
fn splits_include_empty_gaps_and_replacement_is_literal() {
    check(
        r#"use std::text::regex::*
say: split "," ",x,,y,"
say: split "," ""
say: split "" "αβ"
say: replace_all "(.)" "xy" "$1"
say: replace_all "" "αβ" "="
say: replace_all "x" "ab" "!"
case replace_all "(.)" "ab" "\\1":
    result::ok text -> say text
    result::err why -> say why"#,
        concat!(
            "ok [\"\", \"x\", \"\", \"y\", \"\"]\nok [\"\"]\n",
            "ok [\"\", \"α\", \"β\", \"\"]\n",
            "ok \"$1$1\"\nok \"=α=β=\"\nok \"ab\"\n\\1\\1\n",
        ),
    );
}

#[test]
fn invalid_patterns_return_reasons() {
    for call in [
        r#"is_match "(" "abc""#,
        r#"find "[" """#,
        r#"find_all "a{2,1}" "abc""#,
        r#"split "(?=.)" "abc""#,
        r#"replace_all "(.)\\1" "abc" "!""#,
    ] {
        check(
            &format!(
                "use std::text::regex::*\ncase {call}:\n    result::ok _ -> say false\n    result::err why -> say: why.len > 0"
            ),
            "true\n",
        );
    }
}

#[test]
fn importing_the_module_does_not_open_its_private_operations() {
    let lib = Prelude::standard().unwrap();
    for prefix in ["", "use std::text::regex::*\n"] {
        for operation in ["regex_is_match", "regex_find_all"] {
            let code = format!("{prefix}say: builtin::{operation} \"a\" \"ab\"");
            assert!(lib.compile_cps_at(code.into(), None).is_err());
        }
    }
}

#[test]
fn interfaces_do_not_depend_on_the_first_concrete_subject() {
    let source = r#"use std::text::regex::*
pub t p x = is_match p x
pub f p x = find p x
pub a p x = find_all p x
pub s p x = split p x
pub r p x y = replace_all p x y"#;
    let prelude = Prelude::standard().unwrap();
    for _ in 0..2 {
        let script = prelude.compile_script(source.into()).unwrap();
        let got: Vec<_> = script
            .schemes()
            .iter()
            .map(|(key, ty)| (key.as_str(), ty.to_string()))
            .collect();
        assert_eq!(
            got,
            [
                ("t", "str -> str -> result bool str".into()),
                ("f", "str -> str -> result (opt str) str".into()),
                ("a", "str -> str -> result (list str) str".into()),
                ("s", "str -> str -> result (list str) str".into()),
                ("r", "str -> str -> str -> result str str".into()),
            ]
        );
        for bad in [r#"say: find "a" 3"#, r#"say: replace_all true "x" """#] {
            assert!(
                prelude
                    .compile_script(format!("use std::text::regex::*\n{bad}").into())
                    .is_err()
            );
        }
    }
}

#[test]
fn repeated_patterns_share_compilation_across_operations_but_never_a_subject() {
    check(
        r#"use std::text::regex::*
my search (p:str) (s:str) =
    say: is_match p s
    say: find_all p s
    say: replace_all p s "$0"
search "a+" "aa"
search "b+" "a"
search "a+" "b"
search "b+" "abb""#,
        "ok true\nok [\"aa\"]\nok \"$0\"\n\
         ok false\nok []\nok \"a\"\n\
         ok false\nok []\nok \"b\"\n\
         ok true\nok [\"bb\"]\nok \"a$0\"\n",
    );
}
