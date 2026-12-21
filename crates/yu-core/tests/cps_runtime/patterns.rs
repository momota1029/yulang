//! A case arm has one guard, even with alternatives and resumption.
use super::*;

#[test]
fn route_by_static_parser_patterns() {
    examples(&["playground/string-match"]);
}
#[test]
fn closed_negative_intervals_and_annotations() {
    check(
        r##"say: case -3: -8..-3 -> 1, _ -> 0
say: case 41: n: float -> n, _ -> 0.0
say: case 2: 1 | 2 as x -> x+40, _ -> 0"##,
        "1\n41.0\n42\n",
    );
}

#[test]
fn parallel_bindings_can_be_reversed() {
    check(
        r##"say: case ("cat", "dog", 2): (x, y, 1) | (y, x, 2) -> (x,y), _ -> ("","")
say: case (1, 2): (x, _) | (_, x) if {say x; x==2} -> x, _ -> 0"##,
        "(dog, cat)\n1\n0\n",
    );
}

#[test]
fn a_type_annotation_converts_just_one_binding() {
    check(
        r##"my ((x:float) as raw) = 3
say (x,raw)
our twice((n as saved):int) = n+saved
say: twice 21"##,
        "(3.0, 3)\n42\n",
    );
}

#[test]
fn a_forward_name_and_its_alias_share_a_value() {
    check(
        r##"my get() = alias
my early = get()
my value as alias = 7
say: (early, value, alias)"##,
        "(7, 7, 7)\n",
    );
}

#[test]
fn a_renamed_default_can_be_used_by_the_next_field() {
    check(
        r##"my {x:a=4, y=a+2} = {}
say (a,y)"##,
        "(4, 6)\n",
    );
}

#[test]
fn each_list_choice_has_the_same_fields() {
    check(
        r##"say: case [9]: [] -> 0, ([x] as full) | ([x,..] as full) -> x+full[0]"##,
        "18\n",
    );
}

#[test]
fn a_committed_prefix_is_followed_by_one_whole_input_check() {
    check(
        r##"use std::text::parse::*
say: case "ab": rule {"a" | "ab"} -> 1, _ -> 0
my same s = case s:
    ~"GET :key" | ~"POST :key" as all -> (key,all)
    _ -> ("","")
say: same "POST color""##,
        "0\n(color, POST color)\n",
    );
}

#[test]
fn resumed_guards_see_the_selected_bindings() {
    let a = check(
        r#"act pick:
    our get: () -> int
my both(action: [pick] _) = catch action:
    pick::get(), k -> k 0 + k 2
    v -> v
say: both:
    case (1, 2):
        (x,_) | (_,x) if x == pick::get() -> x
        _ -> 10"#,
        "20\n",
    );
    let b = check(
        r#"act pick:
    our get: () -> bool
my both(a:[pick] _) = catch a:
    pick::get(), k -> (k true) + (k false)
    v -> v
say: both:
    case "go home":
        ~"go :key" if pick::get() -> key
        _ -> "!""#,
        "home!\n",
    );
    for t in [a, b] {
        assert_eq!((t.captures, t.resumes), (1, 2))
    }
}
