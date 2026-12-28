//! §3c.1, §4b.1. A single accumulator can hold disjoint item layouts.
//! Check observable values, order, saved prefixes and the static bounds.
use super::*;

#[test]
fn a_map_reads_its_input_once_even_when_the_callback_replaces_it() {
    let src = r#"my $p:list any=[..(1..2),(3,4),false]
my $n = 0
my ys = $p.map: \x -> {&n = $n+1; &p=[]; x}
($n,$p,ys)
ys.map: \x -> [x]"#;
    assert_eq!(
        run(src).0,
        [
            "(4, [], [1, 2, (3, 4), false])",
            "[[1], [2], [(3, 4)], [false]]"
        ]
    );
}

#[test]
fn optional_rows_keep_the_flag_when_copied_filtered_and_defaulted() {
    let src = r#"my $xs:array {x?:any} = [{x:1,}, {}, {x:(2,3),}]
my ys = $xs.map: \r -> r
&xs[0]={}
(ys,$xs)
ys.map: \r -> case r: {x=0} -> x
ys.fold []: \a r -> case r: {x} -> a+[x], _ -> a"#;
    assert_eq!(
        run(src).0,
        [
            "()",
            "([{x: 1}, {}, {x: (2, 3)}], [{}, {}, {x: (2, 3)}])",
            "[1, 0, (2, 3)]",
            "[1, (2, 3)]"
        ]
    );
}

#[test]
fn named_inline_and_wrapped_callbacks_agree_on_nested_results() {
    let src = r#"my pair x=(x,7)
my wrap xs=xs.map: \x -> (x,7)
my $xs:list any = [1,(2,3),false]
wrap $xs
$xs.map pair
$xs.map: \x -> {v:[x],}
$xs.map: \x -> (x,7)"#;
    let pairs = "[(1, 7), ((2, 3), 7), (false, 7)]";
    assert_eq!(
        run(src).0,
        [
            pairs,
            pairs,
            "[{v: [1]}, {v: [(2, 3)]}, {v: [false]}]",
            pairs
        ]
    );
}

#[test]
fn only_an_uncut_prefix_can_be_extended_in_place() {
    let src = r#"my $xs:list any = [1,(2,3),false]
my $history:list (list any) = []
my ys = $xs.fold []: \a v -> {&history = $history+[a]; a+[v,v]}
($history,ys)
$xs.fold []: \a v -> [v]+a
$xs.fold []: \a v -> case a: [] -> [v], [_,..tail] -> tail+[v]"#;
    assert_eq!(
        run(src).0,
        [
            "([[], [1, 1], [1, 1, (2, 3), (2, 3)]], [1, 1, (2, 3), (2, 3), false, false])",
            "[false, (2, 3), 1]",
            "[false]"
        ]
    );
}

#[test]
fn empty_seeds_have_no_phantom_item_or_callback() {
    let src = r#"my $p:list any=[]
my old = $p
$p.map: \x -> {say 1; x}
&p=[7,false]
(old,$p)"#;
    let (roots, out) = run(src);
    assert!(out.is_empty());
    assert_eq!(roots, ["[]", "()", "([], [7, false])"]);
    let rows = r#"my $p:list {x?:any}=[]
my old = $p
$p.fold []: \acc r -> acc+[r]
&p=[{}, {x:[2,3],}]
(old,$p)"#;
    assert_eq!(run(rows).0, ["[]", "()", "([], [{}, {x: [2, 3]}])"]);
}

#[test]
fn a_mapped_any_stays_opaque_beside_a_fixed_writable_sibling() {
    let src = r#"my $p:list any=[1,(2,3)]
my $ys = $p.map: \r -> (r,7)
&ys[0]=(false,8)
$ys[0].1+1"#;
    assert_eq!(run(src).0, ["()", "9"]);
    let via_wrapper = r#"my $p:list any=[1,2]
my wrap xs=xs.map: \x -> (x,7)
my $ys = wrap $p
&ys[0]=((8,9),6)
$ys"#;
    assert_eq!(run(via_wrapper).0, ["()", "[((8, 9), 6), (2, 7)]"]);
    for bad in [
        r#"my $p:list any=[1,(2,3)]
my $ys = $p.map: \r -> (r,7)
&ys[0]=(true,false)"#,
        r#"my $p:list any=[1,(2,3)]
my $ys = $p.map: \r -> (r,7)
$ys[0].0+1"#,
        r#"my $p:list any=[1,2]
my wrap xs=xs.map: \x -> (x,7)
my $ys = wrap $p
&ys[0]=(true,false)"#,
    ] {
        let issue = compile(bad).err().expect(bad);
        assert_eq!(issue.cause, Cause::InconsistentTypes, "{bad}");
    }
    let nested = r#"my $p:list any=[1,2]
my ys = $p.map: \v -> [v]
ys[0][0]+1"#;
    assert_eq!(
        compile(nested).err().expect(nested).cause,
        Cause::Branch(yu_core::recursive::branch::Error::Inconsistent)
    );
}
