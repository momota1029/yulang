//! Decisions made before execution must survive closure conversion.
use super::*;

#[test]
fn the_record_rest_keeps_the_whole_value() {
    check(
        "my {x:a,y:(b,c), ..r} = {x:2,y:(3,4)}\nsay: a+b+c+r.x",
        "11\n",
    );
}

#[test]
fn word_operators_in_named_arguments_are_field_names() {
    check(
        r#"my select {first=1, last=2} n = first + last + n
say: select(3, last=9)
say: select(first=7, 2)
for i in 0..<3:
    say i
    last"#,
        "13\n11\n0\n",
    );
}

#[test]
fn named_arguments_run_in_written_order_including_duplicates() {
    check(
        r#"my f {x=1, y=2} z = x+y+z
f(({say 1; 3}), y=({say 2; 3}), x=({say 3; 4}))
say: f(x=({say 4; 5}), 3, x=({say 5; 6}))"#,
        "1\n2\n3\n4\n5\n10\n",
    );
}

#[test]
fn matching_the_first_argument_commits_its_defaults_once() {
    check(
        r#"my f {x = ({say 1; 2}), y = x+1} z = y+z
my g = f {}
say 9
g 2
g 5
f(({say 3; 2}))
say: f(x=4,5)"#,
        "1\n9\n1\n3\n10\n",
    );
    check("my f {x=1/0, y=x+3} = y\nsay: f {x:2}", "5\n");
}

#[test]
fn do_captures_the_remaining_statements_only_at_its_marker() {
    check(
        r#"my do n = 30
my skip k = 11
my give k = k 7
our ignored() = {my x = [skip do]; say 99; 25}
our forced() = {my x = [give(do)]; say x; x*2}
say: (ignored(), forced())"#,
        "7\n([11], [14])\n",
    );
}

#[test]
fn a_later_element_requirement_reaches_earlier_reads_of_an_alias() {
    check(
        r#"my r = [[3,6]]
say r
my alias = r
my f (x: list (list float)) = x
f alias
say r"#,
        "[[3.0, 6.0]]\n[[3.0, 6.0]]\n",
    );
    check("my xs = [1,2]\nmy ys: list rat = xs\nsay: ys[1]", "2/1\n");
    check("say [1,2.0]\nsay: if true: 1 else: 1 / 2", "[1, 2.0]\n1\n");
}

#[test]
fn a_scalar_observation_prevents_a_shared_list_cast_in_either_order() {
    let header = "my get(xs:list 'a) = xs[0]\nmy need(xs:list float) = xs";
    check(
        &format!("{header}\nsay: need (get [[1],[2]])\nsay: get [3,4]"),
        "[1.0]\n3\n",
    );
    check(
        &format!("{header}\nsay: get [3,4]\nsay: need (get [[1],[2]])"),
        "3\n[1.0]\n",
    );
    check(
        r#"my pick (xs:list 'a) = [1,0].map: \i -> xs[i]
my rows(xs:list (list float)) = pick xs
say: rows [[1],[2]]
say: pick ["u","v"]"#,
        "[[2.0], [1.0]]\n[v, u]\n",
    );
}

#[test]
fn responses_convert_the_selected_tuple_components() {
    check(
        r#"act exchange:
    our ask: (int, str) -> (str, (float, int))
our send x = exchange::ask (x, "saved")
say: catch send 3:
    exchange::ask (a,b), k -> k (b, (a, 7))
    v -> v"#,
        "(saved, (3.0, 7))\n",
    );
}

#[test]
fn text_updates_use_the_resumed_cell_and_grapheme_boundaries() {
    check(
        r#"act ask:
    pub get: () -> str
our edit &doc =
    &doc[1..<2] = ask::get()
my h (x: [ask] _) = catch x:
    ask::get(), k -> k "XY"
my $doc = "abcd"
h: edit &doc
say $doc"#,
        "aXYcd\n",
    );
    check(
        r#"my $doc = "é\r\n😀X"
&doc[0..<1] = "a"
&doc[1..1] = "b"
&doc[2..<2] = "!"
my r = if false: 1..<2 else: 3..
&doc[r] = "z"
say $doc
say (1<..)"#,
        "ab!z\nwithin (excluded 1, unbounded)\n",
    );
}

#[test]
fn a_negative_endpoint_cannot_be_normalized_away() {
    let lib = Prelude::standard().unwrap();
    for range in ["(-1)<..", "0..(-1)", "2..<1", "0..3", "4.."] {
        let src = format!("my $doc = \"abc\"\n&doc[{range}] = \"t\"");
        let (reference, p) = lib.compile_cps_at(src.into(), None).unwrap();
        assert!(reference.run(&mut vec![], 16).is_err());
        assert_eq!(
            p.run(16),
            Err(RuntimeError::Abort("string range out of bounds".into()))
        );
    }
}

#[test]
fn transferring_abstract_arguments_preserves_effects_and_the_outer_handler() {
    let src = r#"act ask:
    our get: () -> int
my both(a:[ask] _) = catch a:
    ask::get(), k -> k 2 + k 3
my swap(x:'a,n:int,a:int,b:int):int =
    if n==0: a + ask::get()
    else: swap((x,x),n-1,b,a)
say: both (swap(0,10001,1,10))"#;
    let (reference, p) = Prelude::standard()
        .unwrap()
        .compile_cps_at(src.into(), None)
        .unwrap();
    assert_eq!(p.run(1), Err(RuntimeError::Depth));
    let mut bytes = Vec::new();
    reference.run(&mut bytes, 2).unwrap();
    let (out, r) = p.observe(2).unwrap();
    assert_eq!(out, b"25\n");
    assert_eq!(out, bytes);
    assert!(r.tails >= 10001 && r.max_returns < 10);
    check(
        r#"my discard(x: 'a, y: int): int = y
my id(x: 'a): 'a = x
say: discard(({say "one"; 7}), id 2)"#,
        "one\n2\n",
    );
}

#[test]
fn incomplete_replies_exhaust_depth_without_a_native_stack_chain() {
    let src = r#"act ask:
    our get: () -> int
    our next_value: () -> int
my ask_more ()=ask::get()
our h(f: () -> [ask] int, x:[ask] _)=catch x:
    ask::get(), k -> h(f, k (f ()))
    ask::next_value(), j -> h(f, j 7)
our g ()=h(ask_more,ask::get())
say: catch g (): ask::next_value(), j -> j 42"#;
    let (reference, p) = Prelude::standard()
        .unwrap()
        .compile_cps_at(src.into(), None)
        .unwrap();
    assert!(reference.run(&mut vec![], 128).is_err());
    assert_eq!(p.run(8192), Err(RuntimeError::Depth));
}

#[test]
fn an_optional_record_can_change_shape_between_calls() {
    check(
        r##"my get {x={say 1; 2}} y = x
my either a = get(a)
say: either {say 3; 4}
say: either {x:true,} 3"##,
        "3\n1\n2\ntrue\n",
    );
}

#[test]
fn inserting_a_record_preserves_the_actual_across_resumed_defaults() {
    check(
        r##"act ask:
    our get: () -> int
my take {x=ask::get()} y = x+y
my either a = take(a)
say: catch either 3:
    ask::get(), k -> k 5 + k 8"##,
        "19\n",
    );
}

#[test]
fn known_omissions_commit_before_the_actual() {
    check(
        r##"my get {x={say 1; 2}} y = x
say: get()
say: get(())
say: get(({say 3; 4}))"##,
        "1\n2\n1\n2\n1\n3\n2\n",
    );
}

#[test]
fn deciding_an_omission_must_not_force_an_effect() {
    let source = r#"my get {x={say 1; 2}} y = x
my either a = get(({say 3; a}))
say: either 3
say: either {x:4,} 3"#;
    assert!(matches!(
        Prelude::standard()
            .unwrap()
            .compile_cps_at(source.into(), None),
        Err(yu_core::effect::nominal::syntax::script::cps::Error::OutsideSubset(_))
    ));
}

#[test]
fn each_resumption_joins_only_its_own_formatted_fragments() {
    check(
        r#"act ask:
    our get: () -> int
my both(a:[ask] _) = catch a:
    ask::get(), k -> k 2 + k 3
my ping s = { say s; s }
say: both "a%{ping 1}b%{ask::get()}c%{ping 4}d""#,
        "1\n4\n4\na1b2c4da1b3c4d\n",
    );
    check(
        r#"my $v = 2
say "%{$v}/%{{ &v = 3; $v }}/%{$v}""#,
        "2/3/3\n",
    );
    let repeated = "%{12}λ".repeat(128);
    check(
        &format!("say \"{repeated}\""),
        &format!("{}\n", "12λ".repeat(128)),
    );
}

#[test]
fn formula_holes_keep_source_order_across_scripts_blocks_and_resumption() {
    check("say ('$x$).mathml", "<mrow><mi>x</mi></mrow>\n");
    let lib = Prelude::standard().unwrap();
    for src in [
        r#"my ping s = { say s; '$x$ }
my formula () = '$\ping("A")^\ping("B")_\ping("C")$
say (formula()).mathml"#,
        r#"my ping s = { say s; '$x$ }
my m = '$$:step
\ping("A") &= 1 \
           &= \ping("B")
$$
say m.mathml"#,
        r#"act ask:
    our get: () -> int
my both(a:[ask] _) = catch a:
    ask::get(), k -> k 2 + k 3
my ping n = { say n; if n==2: '$y$ else: '$x$ }
say: both ('$f(\ping(1),\ping(ask::get()),\ping(4))$).mathml"#,
    ] {
        diff(&lib, src, None, None);
    }
}

#[test]
fn repeated_substrings_use_graphemes_even_across_an_ascii_prefix() {
    check(
        r#"my read (s:str) =
    for i in 31..<35: say: std::text::str::index_range_raw s i (i+1)
my prefix = "a".repeat 31
read: prefix + "xyz!"
read: prefix + "á👩‍🔧🇦🇺!"
read: prefix + "\r\nBあ!"
read: prefix + "xyz!""#,
        "x\ny\nz\n!\ná\n👩‍🔧\n🇦🇺\n!\n\r\n\nB\nあ\n!\nx\ny\nz\n!\n",
    );
}

#[test]
fn partial_tuple_parameters_retain_values_and_default_timing() {
    check(
        r#"my blend (x, y) z = x * 10 + y + z
my shifted = blend ({say 1; (2,3)})
say 9
say: shifted 4
say: shifted 6
say: blend ({say 7; (4,5)}) ({say 8; 0})"#,
        "1\n9\n27\n29\n7\n8\n45\n",
    );
    check(
        r#"my run (x,y) {z=({say 2; x+1})} w = x+y+z+w
my step = run (3,5)
say 1
my first = step {}
say 3
say: first 6
say: first 8"#,
        "1\n2\n3\n18\n20\n",
    );
}

#[test]
fn a_function_passed_in_a_tuple_keeps_its_handler() {
    check(
        r#"act ask:
    our get: () -> int
my read() = ask::get()
my apply (f, x) y = catch f()+x+y:
    ask::get(), k -> k 4
my step = apply (read, 10)
say: catch (step 2):
    ask::get(), k -> k 7
say: catch (apply (read, 20) 2):
    ask::get(), k -> k 9"#,
        "19\n31\n",
    );
}

#[test]
fn tuple_stages_preserve_recursion_and_successive_pairs() {
    check(
        r#"my step (n,s) i = if i == 0: (n, s) else: step (n+1, s+i) (i-1)
my start = step (1,0)
say: start 4
say: start 6
say: step (2,9) 1"#,
        "(5, 10)\n(7, 21)\n(3, 10)\n",
    );
    check(
        r#"my pairs (x,y) (u, v) f = (f x v, f u y)
my add x y = x+y
my combine = pairs (2,3) (4,5)
say: combine add
say: pairs (7,4) (1,9) add"#,
        "(7, 7)\n(16, 5)\n",
    );
}
