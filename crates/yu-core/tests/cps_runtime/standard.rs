//! §8. The standard source owns the option constructors, control
//! flow and conversions. Resolving a module never runs its other code.
use super::*;

#[test]
fn config_parses_in_memory() {
    examples(&["playground/config"]);
}

#[test]
fn graphemes_and_an_empty_separator() {
    check(
        r##"say ("é\r\n🎉".len)
say ("é\r\n🎉".starts_with "e")
say ("á".ends_with "́")
say ("á".contains "́")
say (" abc ".trim)
say ("ab".repeat 3)
say ("ab".repeat (-1))
say ("ab".split "")"##,
        "3\nfalse\nfalse\nfalse\nabc\nababab\n\n[ab]\n",
    );
}

#[test]
fn paths_and_private_byte_layouts() {
    check(
        r##"my b=std::text::str::to_bytes "hé"
say b.len
say b.to_utf8_lossy
say: (b.concat b).to_utf8_lossy
my p=std::text::path::of_bytes (std::text::str::to_bytes "猫")
say: p.show
say: p.to_bytes.len"##,
        "3\nhé\nhéhé\n猫\n3\n",
    );
}

#[test]
fn closures_over_a_standard_receiver() {
    check(
        r##"my apply f x = f x
say: apply ("foo".starts_with) "fo""##,
        "true\n",
    );
}

#[test]
fn qualified_paths_and_explicit_imports() {
    check(
        r##"use std::text::str::len
say (len "aé")
say (std::text::str::len "abc")
say (std::text::str::index_range "é\r\n🎉" (1..<3))
say (std::text::str::replace_once "k=v" "=" " -> ")"##,
        "2\n3\n\r\n🎉\nk -> v\n",
    );
}

#[test]
fn int_module_including_a_parenthesized_operator() {
    check(
        r##"say (std::int::div (-5) 2)
say (std::int::mod (-5) 2)
say (std::int::le 1 2)
say (std::int::ge 2 2)"##,
        "-2\n-1\ntrue\ntrue\n",
    );
}

#[test]
fn lines_retain_delimiters_and_the_final_empty_line() {
    check(
        r##"say: "abc\nxyz\n".lines.fold "" (\s t -> s + t + "!")
my $doc = "a\nbc\n"
say: $doc.lines.index 1
say: $doc.lines.index 2"##,
        "abc\n!xyz\n!!\nbc\n\n\n",
    );
}

#[test]
fn the_public_map_and_list_methods() {
    check(
        r##"say: ["a","b","c"].join "-"
say [1,2,3].first
say [1,2,3].last
say: std::data::list::map [1,2] (\x -> x+1)"##,
        "a-b-c\njust 1\njust 3\n[2, 3]\n",
    );
}

#[test]
fn config_uses_the_last_key_and_keeps_all_sections() {
    check(
        r##"my c = std::text::config::parse "a=1\n[foo]\nb=3\n[bar]\n[foo]\nb=4"
say (c.get "" "a")
say (c.get "foo" "b")
say (c.get "bar" "none")
say c.sections"##,
        "just \"1\"\njust \"4\"\nnil\n[section { name: , entries: [(a, 1)] }, section { name: foo, entries: [(b, 3), (b, 4)] }, section { name: bar, entries: [] }]\n",
    );
}

#[test]
fn an_open_import_does_not_capture_a_private_binding() {
    check(
        r#"use std::text::str::*
say (len "aé")"#,
        "2\n",
    );
    check(
        r##"use std::text::str::*
say (len "aé")
my len _ = 9
say: len "abc""##,
        "9\n9\n",
    );
}

#[test]
fn standard_choices_and_arbitrary_precision() {
    check(
        r##"say ("123".to_int)
say ("01".to_int)
say ("".to_int)
say ("-10000000000000000000000000".to_int)
say ("k=v".split_once "=")
say ("ab".split_once "=")"##,
        "just 123\njust 1\nnil\njust -10000000000000000000000000\njust (\"k\", \"v\")\nnil\n",
    );
}

#[test]
fn loading_a_file_is_rejected_before_any_print() {
    let lib = Prelude::standard().unwrap();
    let s = r#"say 1
my c=std::text::config::load "unused"
say c.sections"#;
    assert!(matches!(
        lib.compile_cps_at(s.into(), None),
        Err(yu_core::effect::nominal::syntax::script::cps::Error::OutsideSubset(_))
    ));
}

#[test]
fn a_primitive_abort_survives_an_unfinished_call() {
    let lib = Prelude::standard().unwrap();
    for (src, reason) in [
        (r#"say: builtin::abort "stop""#, "stop"),
        (
            r#"say: "a".repeat 10000000000000000000000000000000000"#,
            "string too large",
        ),
        (r#"say: std::int::mod 3 0"#, "division by zero"),
        (
            r#"say: std::text::str::index_range "ab" (1..3)"#,
            "string range out of bounds",
        ),
    ] {
        let (script, p) = lib.compile_cps_at(src.into(), None).unwrap();
        let err = script
            .run_with_host(&mut Vec::new(), 32, Host::Preview)
            .unwrap_err();
        assert!(
            matches!(err,yu_core::effect::nominal::syntax::script::RunError::Abort(s) if s.as_ref()==reason),
            "{src}"
        );
        assert_eq!(p.run(32), Err(RuntimeError::Abort(reason.into())), "{src}");
    }
}
