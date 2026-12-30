//! §8. The standard source owns the option constructors, control
//! flow and conversions. Resolving a module never runs its other code.
use super::*;

#[test]
fn an_unread_function_does_not_open_its_qualified_library_dependencies() {
    check("my unused x = std::int::mod x 3\nsay 1", "1\n");
    check(
        r#"my keys n seed =
    if n == 0: seed
    else: keys (n-1) (std::int::mod (std::int::div seed 3) 5)
my inc x = x+1
say: inc 9"#,
        "10\n",
    );
}

#[test]
fn reading_a_function_as_a_value_keeps_its_dependencies() {
    check("my rem x = std::int::mod x 3\nmy f = rem\nsay: f 7", "1\n");
    check(
        "my go x = if x==0: 7 else: again1 (x-1)\nmy again1 x=go x\nmy run=go\nsay: run 8",
        "7\n",
    );
}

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
fn a_private_helper_keeps_its_module_after_the_checker_is_gone() {
    let source = r#"my read_section c name = 42
my c = std::text::config::parse "[key]\na=b"
say c.sections
say (read_section c "key")"#;
    let expected =
        "[section { name: , entries: [] }, section { name: key, entries: [(a, b)] }]\n42\n";
    let program = {
        let lib = Prelude::standard().unwrap();
        diff(&lib, source, None, Some(expected));
        lib.compile_cps_program_at(source.into(), None).unwrap()
    };
    for _ in 0..2 {
        assert_eq!(program.run(65_536).unwrap(), expected.as_bytes());
    }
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

#[test]
fn a_fold_preserves_every_occurrence_in_the_declared_order() {
    check(
        r##"struct duo 'a { left: 'a, right: 'a } with:
    impl Fold:
        type item = 'a
        our p.fold z f = f (f (f z p.right) p.left) p.right
my xs = duo {left:1,right:2}
say: (each xs).list"##,
        "[2, 1, 2]\n",
    );
}

#[test]
fn a_fold_can_branch_at_each_of_three_projections() {
    check(
        r##"struct duo 'a { left: 'a, right: 'a } with:
    impl Fold:
        type item = 'a
        our p.fold z f = f (f (f z p.right) p.left) p.right
my xs = duo {left:1,right:2}
my step s x = if nondet::branch(): s+x else: s-x
say: (xs.fold 0 step).list"##,
        "[5, 1, 3, -1, 1, -3, -1, -5]\n",
    );
}

#[test]
fn fold_defaults_and_local_fields_are_selected_per_occurrence() {
    check(
        r##"my each x = x+100
say: ([1,2].each.list, (3..5).each.list, each 1, {each:true,}.each)"##,
        "([1, 2], [3, 4, 5], 101, true)\n",
    );
}

#[test]
fn a_local_operation_parent_can_also_define_list() {
    check(
        r##"act nd:
    our pick: () -> bool
    our list(x:[nd] _) = catch x:
        pick(), k -> nd::list(k false) + nd::list(k true)
        v -> [v]
say: (nd::pick()).list"##,
        "[false, true]\n",
    );
}

#[test]
fn a_chained_effect_method_receives_forwarded_requests() {
    check(
        r##"act ask:
    our run(x:[ask] _) = catch x:
        choose true, k -> k 7
    our finish(x:[_] _) = catch x:
        choose b, _ -> 8
    our choose: bool -> int
say: (ask::choose true).run.finish
say: (ask::choose false).run.finish"##,
        "7\n8\n",
    );
}

#[test]
fn an_index_role_controls_recursive_brackets() {
    check(
        r##"role Index 'c 'k:
    type value
    our c.index: 'k -> value
struct counter {n:int} with:
    impl Index int:
        type value=int
        our p.index i=if i == 0: p.n else: p[i-1]
my go c i=c.index i
say: go (counter {n:7}) 10000"##,
        "7\n",
    );
}

#[test]
fn postfix_and_prefix_conditionals_use_the_prelude_tags() {
    check(
        r##"my after b x = x if b
my before b x = if b: x
say: (before false 9, after true 2)
say: (after false 9, before true 2)"##,
        "(nil, just 2)\n(nil, just 2)\n",
    );
}

#[test]
fn select_the_body_separately_after_each_resumption() {
    check(
        r##"act ask:
    our pick: () -> bool
my f () = {say 42; 1} if ask::pick()
say: catch f():
    ask::pick(), k -> {say(k false); k true}"##,
        "nil\n42\njust 1\n",
    );
}

#[test]
fn arithmetic_methods_can_be_passed_partially() {
    check(
        r##"my partial x=x.add
say: (partial 2 3, 9.sub 2, 4.mul 3, 1.div 2)"##,
        "(5, 7, 12, 1/2)\n",
    );
}

#[test]
fn only_saturated_identity_forwarders_can_skip_the_call_windows() {
    let t = check(
        r##"my length s = builtin::str_len s
my count s = length s
say (count "é猫")
my length s = 7
say (length "é猫")"##,
        "2\n7\n",
    );
    assert_eq!(t.primitives, 1);
    assert_eq!(t.calls, 2);
    check(
        r##"my test s p = builtin::str_starts_with s p
my a = test "a"
say (a "b")
say (test "é" "e")
say (test "abe" "a")"##,
        "false\nfalse\ntrue\n",
    );
    check(
        r##"my note s = {say s; s}
my ends s t = builtin::str_ends_with s t
say (ends (note "ab") (note "b"))"##,
        "ab\nb\ntrue\n",
    );
}

#[test]
fn a_saturated_strict_chain_passes_one_window_to_an_arbitrary_body() {
    let t = check(
        r#"my last x y = {say (x,y); x-y}
my unwrap x y = last x y
my relay x y = unwrap x y
say (relay 7 3)"#,
        "(7, 3)\n4\n",
    );
    assert_eq!((t.calls, t.strict_calls), (1, 1));
    let t = check(
        r#"act flip:
    our next: () -> bool
my run x y = if flip::next(): x else: y
my relay x y = run x y
say: catch relay "a" "b":
    flip::next(), k -> k true + k false"#,
        "ab\n",
    );
    assert_eq!(t.resumes, 2);
    assert!(t.strict_calls > 0);
    let t = check(
        r#"my at x f = f x
my wrap x f = at x f
say: wrap 7 (\n -> n+1)"#,
        "8\n",
    );
    assert_eq!(t.strict_calls, 0);
    check(
        r#"my body x y = (x,y)
my f x y = body x y
my pair = f 4
say (pair 5)
say: f 7 8"#,
        "(4, 5)\n(7, 8)\n",
    );
}

#[test]
fn decimal_results_use_the_same_syntax_on_either_side_of_machine_width() {
    check(
        r#"my parse s = builtin::str_decimal s
my print_num s =
    my (ok,n) = parse s
    say (ok,n)
print_num "+00042"
print_num "-9223372036854775808"
print_num "9223372036854775808"
print_num "123456789012345678901x"
print_num "+-1"
print_num "1_2"
print_num "３"
say (parse "00000000000000000000002")"#,
        "(true, 42)\n(true, -9223372036854775808)\n(true, 9223372036854775808)\n(false, 0)\n(false, 0)\n(false, 0)\n(false, 0)\n(true, 2)\n",
    );
}

#[test]
fn compound_assignment_reads_before_rhs_and_reuses_the_location() {
    check(
        r#"my $x = 2
&x +=
    &x = 30
    4
say $x
&x *= 2 + 1
&x -= 3
say $x
my $v = 9.0
&v /= 2.0
say $v
my $p = {a:{x:2,}, y:3}
my &r = &p
&r.a.x *= {&p.a.x = 9; &p.y = 8; 5}
say: ($p.a.x, $p.y)
my $calls = 0
my $xs = [2, 3]
my key () =
    &calls += 1
    0
&xs[key()] += {&xs[0] = 100; &xs[1] = 9; 4}
say: ($calls, $xs)
my $s = "abc"
&s[1..<2] += "!"
say $s"#,
        "6\n15\n4.5\n(10, 8)\n(1, [6, 9])\nab!c\n",
    );
}

#[test]
fn fold_map_keeps_repeated_projections_and_effect_order() {
    check(
        r#"struct duo 'a {left:'a,right:'a} with:
    impl Fold:
        type item = 'a
        our p.fold z f = f (f (f z p.right) p.left) p.right
my go xs f = xs.map f
my $s = 0
my record i =
    &s = 10*$s+i
    i+3
say: go (duo {left:1,right:2}) record
say $s
say: go (4..<4) record
say $s
say: go (1..<4) record
say $s
say: go [1,2,3] record"#,
        "[5, 4, 5]\n212\n[]\n212\n[4, 5, 6]\n212123\n[4, 5, 6]\n",
    );
}

#[test]
fn fold_map_supports_nested_results_empty_ranges_and_resumption() {
    check(
        r#"my pairs n = (2..<n).map: \x -> [x,x+1]
say: pairs 4
say: pairs 2
say: ((1..2).map: \i -> if nondet::branch(): i else: 0-i).list"#,
        "[[2, 3], [3, 4]]\n[]\n[[1, 2], [1, -2], [-1, 2], [-1, -2]]\n",
    );
}

#[test]
fn compound_assignment_uses_the_selected_method_and_reference_run() {
    check(
        r#"struct scalar {v:int} with:
    our a.add b = scalar {v:a.v+b.v}
my $x = scalar {v:3}
&x += scalar {v:4}
say $x.v
my $cell = 3
my &r = ref {run: \f -> &cell = f $cell}
&r += {&cell = 20; 4}
say $cell"#,
        "7\n7\n",
    );
}

#[test]
fn float_methods_share_argument_order_constants_and_binary64_results() {
    check(
        r#"my x = float::pi
my trig (t:float) = (t.sin,t.cos,t.tan)
say: x
say: trig 0.0
say: (x/2.0).sin
say: x.cos
say: (1.0).atan2 0.0 == x/2.0
say: (0.0).atan2 (-1.0) == x
say: (2.0).pow 3.0
say: (3.0).pow 2
say: (4.0).sqrt
say: (-1.0).sqrt
say: (-1.0).ln
say: (0.0).ln
say: (0.0).exp
say: (1.0).ln
say: (-7.5).abs"#,
        "3.141592653589793115997963468544185161590576171875\n\
         (0.0, 1.0, 0.0)\n1.0\n-1.0\ntrue\ntrue\n8.0\n9.0\n2.0\nNaN\nNaN\n-inf\n1.0\n0.0\n7.5\n",
    );
}

#[test]
fn float_powers_follow_the_bundled_rules_for_signed_zero_and_infinity() {
    check(
        r#"my infinity = 1.0/0.0
say: (-0.0).pow 3.0
say: (-1.0).pow infinity
say: (-infinity).pow 0.5"#,
        "-0.0\n1.0\ninf\n",
    );
}

#[test]
fn float_rounding_returns_floats_and_breaks_ties_towards_even() {
    check(
        r#"my parts (x:float) = (x.floor,x.ceil,x.round)
for x in [-3.5,-2.5,-0.5,-0.0,0.5,2.5,3.5,1.0/0.0,-1.0/0.0,0.0/0.0]:
    say: parts x
say: (4503599627370495.5).round
say: (-0.0).abs"#,
        "(-4.0, -3.0, -4.0)\n(-3.0, -2.0, -2.0)\n(-1.0, -0.0, -0.0)\n\
         (-0.0, -0.0, -0.0)\n(0.0, 1.0, 0.0)\n(2.0, 3.0, 2.0)\n(3.0, 4.0, 4.0)\n\
         (inf, inf, inf)\n(-inf, -inf, -inf)\n(NaN, NaN, NaN)\n4503599627370496.0\n0.0\n",
    );
}

#[test]
fn float_calls_evaluate_each_argument_once_and_keep_record_field_selection() {
    check(
        r#"my log (x:float) = {say: x; x}
say: (log 2.0).pow (log 3.0)
my record = {pow:17,sqrt:19}
say: (record.pow,record.sqrt)
my sqrt (x:float) = x+12.0
say: (sqrt 4.0,(4.0).sqrt)"#,
        "2.0\n3.0\n8.0\n(17, 19)\n(16.0, 2.0)\n",
    );
}
