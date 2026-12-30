//! §4.6. Each invocation supplies its own callback to the selected run.
use super::*;

#[test]
fn a_builtin_run_can_be_selected_before_its_callback() {
    check(
        r##"my $v = 4
my r = &v
my run = r.run
run (\x -> x*2)
r.update (\x -> x+1)
say: (r.get(), $v)"##,
        "(9, 9)\n",
    );
}

#[test]
fn uncalled_reference_methods_use_the_checked_receiver() {
    for source in [
        "pub reader &r = &r.get",
        "pub reader (r:ref 'e int) = r.get",
        "pub read &r = &r.get()",
        "pub change &r = &r.run",
        "pub change &r = &r.update",
        "pub save () = {my $n = 1; &n.get}",
    ] {
        check(&format!("{source}\nsay 3"), "3\n");
    }
}

#[test]
fn getting_a_reference_method_captures_the_receiver_but_reads_at_call_time() {
    check(
        r#"pub read &r = &r.get
my $n = 1
my first = read &n
&n = 3
say: first()
my r = ref {run: \f -> {say "called"; f 7; say "wrong"}}
my second = read r
say "saved"
say: second()"#,
        "3\nsaved\ncalled\n7\n",
    );
}

#[test]
fn selecting_between_a_cell_and_a_custom_run() {
    check(
        r##"my $cell = 1
my a: ref _ int = &cell
my b: ref _ int = ref {run: \f -> {say: f 4; ()}}
my use_it choose = {
    my selected = if choose: a else: b
    my method = selected.run
    method (\v -> v+2)
    say: selected.get()
}
use_it true
use_it false
say: $cell"##,
        "3\n6\n4\n3\n",
    );
}

#[test]
fn a_read_abandons_the_rest_of_the_run() {
    check(
        r##"my r = ref {run: \f -> {say "begin"; f 4; say "wrong"; f 8; ()}}
say: r.get()"##,
        "begin\n4\n",
    );
}

#[test]
fn each_nested_read_has_its_own_return() {
    check(
        r##"my inner = ref {run: \f -> {f 2; say 11}}
my outer = ref {run: \f -> {f (inner.get()+3); say 12}}
say: outer.get()"##,
        "5\n",
    );
}

#[test]
fn a_run_can_suspend_before_delivering_its_first_value() {
    check(
        r##"act probe:
    our get: () -> int
my r = ref {run: \f -> {f (probe::get()); say "wrong"}}
say: catch r.get():
    probe::get(), k -> k 5 + k 7
    v -> v"##,
        "12\n",
    );
}

#[test]
fn unrelated_record_members_keep_their_own_meanings() {
    check(
        r##"my obj = {get: \_ -> 13,run: \f -> f 17}
say: (obj.get(), obj.run (\x -> x+5))"##,
        "(13, 22)\n",
    );
}

#[test]
fn a_read_does_not_trigger_writeback() {
    check(
        r##"pub go () = {
    my $a = 0
    my &r = ref {run: \f -> {&a = f $a; &a = $a+1}}
    &r = 41
    my seen = $r
    (seen,$a)
}
say: go()"##,
        "(42, 42)\n",
    );
}

#[test]
fn both_directions_of_a_numeric_update_are_converted() {
    check(
        r##"say: {my r: ref _ float = ref {run: \f -> {f 42; ()}}; r.get()}
say: {my $x = 0.0; my r: ref _ float = ref {run: \f -> &x = f 3}; r.update (\_ -> 8); $x}"##,
        "42.0\n8.0\n",
    );
}

#[test]
fn qualified_reference_constructor() {
    check(
        r##"my r = std::prelude::ref {run: \f -> {f 8; ()}}
say: r.get()"##,
        "8\n",
    );
}

#[test]
fn a_patch_captures_its_operands_and_reuses_them() {
    check(
        r##"my $doc = "abcd"
my &alias = ref { run: \f -> &doc = f (f $doc) }
&alias[{say "key"; 1..<2}] = {say "rhs"; "XY"}
say: $doc"##,
        "key\nrhs\naXYYcd\n",
    );
}

#[test]
fn an_unused_patch_still_evaluates_its_operands() {
    check(
        r##"my &skip = ref {run: \_ -> ()}
&skip[99..] = {say "once"; "unused"}
say "done""##,
        "once\ndone\n",
    );
}

#[test]
fn a_field_patch_preserves_the_other_fields() {
    check(
        r##"my go () = {
    my $box = {x:1, y:2}
    my &r = ref {run: \f -> &box = f $box}
    &r.x = {say "patch"; 42}
    ($box.x, $box.y)
}
say: go()"##,
        "patch\n(42, 2)\n",
    );
}

#[test]
fn a_conditional_reference_selects_the_storage_at_run_time() {
    check(
        r##"my choose yes = {
    my $a=1
    my $b=2
    my c: ref _ int = ref {run: \f -> &b = f $b}
    my &r=if yes: &a else: c
    &r=7
    ($a,$b,$r)
}
say: (choose true,choose false)"##,
        "((7, 2, 7), (1, 7, 7))\n",
    );
}

#[test]
fn writeback_follows_each_reply_in_the_saved_context() {
    check(
        r##"act step:
    our next: () -> int
my go () = {
    my $v = 1
    my &r = ref {run: \f -> &v = f $v}
    (&r).update (\x -> x+step::next())
    $v
}
say: catch go():
    step::next(), k -> k 5 + k 9
    y -> y"##,
        "16\n",
    );
}

#[test]
fn missing_the_callback_aborts_the_read() {
    use yu_core::effect::nominal::syntax::script::RunError;
    let reason = "ref.get: run returned without calling the callback";
    let lib = Prelude::standard().unwrap();
    let (s, p) = lib
        .compile_cps_at(
            r#"my r = ref {run: \_ -> ()}
say: r.get()"#
                .into(),
            None,
        )
        .unwrap();
    assert!(
        matches!(s.run_with_host(&mut Vec::new(),32,Host::Preview), Err(RunError::Abort(msg)) if msg.as_ref()==reason)
    );
    assert_eq!(p.run(32), Err(RuntimeError::Abort(reason.into())));
    assert_eq!(
        p.observe(32).unwrap_err(),
        RuntimeError::Abort(reason.into())
    );
}

#[test]
fn repeated_appends_retire_the_cell_only_after_reading_the_item() {
    let r = check(
        r#"my fill n =
    my $xs = []
    for i in 1..n: &xs = $xs + [i]
    (builtin::length $xs, $xs[0], $xs[n-1])
say: fill 512"#,
        "(512, 1, 512)\n",
    );
    assert_eq!(r.copied_items, 0);
    assert_eq!(r.reused_lists, 511);

    check(
        r#"my $xs = [0,1,2]
my before = $xs
&xs = $xs + $xs
my twice = $xs
&xs = [9] + $xs
&xs = $xs + [$xs[0],$xs[6]]
say: (before,twice,$xs)"#,
        "([0, 1, 2], [0, 1, 2, 0, 1, 2], [9, 0, 1, 2, 0, 1, 2, 9, 2])\n",
    );
}

#[test]
fn appends_use_the_evaluated_left_side_across_a_store_or_a_resumption() {
    check(
        r#"my $xs = [1,2]
my change () =
    &xs = [99]
    7
&xs = $xs + [change()]
say $xs
my $rows = [[4,5]]
&rows[0] = $rows[0] + [6]
say $rows"#,
        "[1, 2, 7]\n[[4, 5, 6]]\n",
    );
    let r = check(
        r#"act pick:
    our get: () -> int
my choose(x: [pick] _) = catch x:
    pick::get(), k -> k 3 + k 8
    v -> v
my run () =
    my $xs = [1,2]
    &xs = $xs + [pick::get()]
    &xs = $xs + [9]
    $xs
say: choose: run ()"#,
        "[1, 2, 3, 9, 1, 2, 8, 9]\n",
    );
    assert_eq!(r.resumes, 2);
}

#[test]
fn sequence_centers_support_reads_updates_and_returned_aliases() {
    check(
        "my read (r: ref _ (list float)) = r.get()\nmy $xs: list float = [1.0]\nsay: read &xs",
        "[1.0]\n",
    );
    check(
        r"type pairs = list (int,int)
type items = pairs
my push (r:ref _ items) n = r.update (\v -> v+[(n,n+1)])
my $xs:pairs = []
my a:ref _ _ = &xs
push a 3
say: a.get()",
        "[(3, 4)]\n",
    );
    check(
        r"my keep (r:ref 'e (list (list int))):ref 'e (list (list int))=r
my $xs:list (list int)=[[1,2],[3]]
my alias=keep &xs
alias.update (\x -> x+[[4,5]])
say: alias.get()",
        "[[1, 2], [3], [4, 5]]\n",
    );
}

#[test]
fn a_custom_run_can_supply_a_whole_sequence_to_the_get_escape() {
    check(
        r"my head (r:ref _ (list float))=r.get()[0]
my ref1=ref {run: \f -> {say 3; f [2.0]; say 9; ()}}
say: head ref1",
        "3\n2.0\n",
    );
}
