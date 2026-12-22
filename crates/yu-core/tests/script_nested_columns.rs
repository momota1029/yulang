#![cfg(feature = "syntax")]
//! Nested immutable sequences use one length column at each list edge.
//! These tests enter through the public checker and run the actual VM.
use yu_core::effect::nominal::syntax::{
    Prelude,
    script::{RunError, Script},
};

fn compile(source: &str) -> Script {
    Prelude::standard()
        .unwrap()
        .compile_script(source.into())
        .unwrap_or_else(|e| panic!("{source}\n{e:?}"))
}

fn run(source: &str) -> Vec<String> {
    compile(source)
        .run(&mut Vec::new(), 64)
        .unwrap_or_else(|e| panic!("{source}\n{e:?}"))
}

#[test]
fn prefixes_are_in_units_of_each_child_including_empty_rows() {
    let src = r#"pub pick(i:int, xs:list (list (list int))) = xs[i]
my xs = [[[1,2],[],[3]],[],[[4],[5,6]]]
[2,0,2,1,1,0].map: \i -> pick i xs
xs[2][1][1]
xs.map: \m -> m.map: \row -> row+[7]
(xs+xs)[3][1]"#;
    assert_eq!(
        run(src),
        [
            "[[[4], [5, 6]], [[1, 2], [], [3]], [[4], [5, 6]], [], [], [[1, 2], [], [3]]]",
            "6",
            "[[[1, 2, 7], [7], [3, 7]], [], [[4, 7], [5, 6, 7]]]",
            "[]",
        ]
    );
}

#[test]
fn arbitrary_depth_and_mixed_product_fields_have_independent_paths() {
    let src = r#"struct reading {label:str, m:list (list float)}
my rows = [reading {label:"a", m:[[1.0,2.0],[]]},reading {label:"b", m:[[3.0]]}]
(rows[1].label,rows[1].m,rows[0].m[1])
my pairs = [([],["a"]),([[2],[3,4]],["q","r"]),([[]],[])]
(pairs[2],pairs[1],pairs[0])
my four = [[[[1,2]],[[3],[4,5]],[]],[[[6,7]]]]
(four[1],four[0][1][1])
my five = [[[[[1]]]], [], [[[[2,3],[4]]]]]
five[2][0][0]"#;
    assert_eq!(
        run(src),
        [
            r#"("b", [[3.0]], [])"#,
            r#"(([[]], []), ([[2], [3, 4]], ["q", "r"]), ([], ["a"]))"#,
            "([[[6, 7]]], [4, 5])",
            "[[2, 3], [4]]",
        ]
    );
}

#[test]
fn annotations_and_siblings_complete_unpinned_empty_leaves_only() {
    let src = r#"my xs:list (list (list int)) = [[],[]]
my ys:array (array (array float)) = [[]]
my zs = [[[[1]]],[[]],[[[],[7]]]]
(xs,ys,zs[1],zs[2])
my $more:list (list (list int)) = []
&more = $more + [[],[[1],[2,3]]]
$more"#;
    assert_eq!(
        run(src),
        [
            "([[], []], [[]], [[]], [[[], [7]]])",
            "()",
            "[[], [[1], [2, 3]]]"
        ]
    );
}

#[test]
fn spread_rest_and_balanced_halves_use_one_row_window() {
    let src = r#"my xs:array (array (array int)) = [[[1],[2,3]],[],[[4],[],[5,6]]]
my ys:array (array (array int)) = [[], ..xs, [[7]]]
case ys: [a,..rest,b] -> (a,rest,b), _ -> ([],[],[])
case std::data::list::view_raw xs:
    std::data::list::list_view::empty -> ([],[])
    std::data::list::list_view::leaf x -> ([],[x])
    std::data::list::list_view::node(a,b) -> (a,b)"#;
    assert_eq!(
        run(src),
        [
            "([], [[[1], [2, 3]], [], [[4], [], [5, 6]]], [[7]])",
            "([[[1], [2, 3]]], [[], [[4], [], [5, 6]]])",
        ]
    );
}

#[test]
fn indexed_replacement_reads_old_boundaries_and_preserves_aliases() {
    let src = r#"my $x:array (array (array int)) = [[[1],[2,3]],[],[[4]]]
my original = $x
&x[1] = [[7,8],[]]
&x[0] = []
&x[2] = $x[1]
($x,original)
my $y = [([[1],[2,3]],[true]),([[4]],[])]
&y[0] = ([],[true,false])
$y"#;
    assert_eq!(
        run(src),
        [
            "()",
            "()",
            "()",
            "([[], [[7, 8], []], [[7, 8], []]], [[[1], [2, 3]], [], [[4]]])",
            "()",
            "[([], [true, false]), ([[4]], [])]",
        ]
    );
}

#[test]
fn incompatible_shapes_and_pinned_elements_stay_rejected() {
    let lib = Prelude::standard().unwrap();
    for src in [
        "my x:list (list (list int)) = [[[1.0]]]\nx",
        "my x:list (list int) = [[1]]\nmy y:list (list float) = [[1.0]]\n[x,y]",
        "my a:list int = []\nmy b:list (list (list int)) = [a]\nb",
        "my x:array (array (array int)) = [[[1]]]\nmy y:list (list (list int)) = x",
        "my $x:list (list (list int)) = [[[1]]]\n&x[0] = [[true]]",
        "my $x = [[[1]]]\n&x[0] = [2]",
        "my x:list (list (list int)) = [[1],[[2]]]\nx",
    ] {
        assert!(lib.compile_script(src.into()).is_err(), "{src}");
    }
}

#[test]
fn bounds_errors_abort_at_the_dimension_being_indexed() {
    for src in [
        "[[[1]],[]][2]",
        "[[[1]],[]][1][0]",
        "[[[1]],[]][0][0][-1]",
        "my $x = [[[1]],[]]\n&x[2] = [[4]]",
    ] {
        assert!(
            matches!(
                compile(src).run(&mut Vec::new(), 64),
                Err(RunError::Abort(_))
            ),
            "{src}"
        );
    }
}

#[test]
fn folds_choose_nested_columns_before_snapshotting_the_empty_seed() {
    let src = r#"my append acc i = acc+[[[i],[],[i+1]]]
my empty = []
(0..<2).fold empty append
(0..<0).fold [] append
my partial = (1..<3).fold []
partial append
(0..<3).fold empty (\a i -> a+[i])
my collect n seed step = (0..<n).fold seed step
my both (a,b) i = (a+[[i]],b+[(i,[i+1])])
collect 2 ([],[]) both
(0..<2).fold [] (\a i -> a+[(i,[[i]])])"#;
    assert_eq!(
        run(src),
        [
            "[[[0], [], [1]], [[1], [], [2]]]",
            "[]",
            "[[[1], [], [2]], [[2], [], [3]]]",
            "[0, 1, 2]",
            "([[0], [1]], [(0, [1]), (1, [2])])",
            "[(0, [[0]]), (1, [[1]])]",
        ]
    );
}

#[test]
fn a_named_tuple_append_preserves_arity_and_nested_element_constraints() {
    let lib = Prelude::standard().unwrap();
    for src in [
        "my add acc i = acc+[(i,[i])]\nadd [(1,[2],3)] 2",
        "my add acc i = acc+[(i,[i])]\nmy xs:list (int,list str) = []\nadd xs 2",
        "my add acc i = acc+[[[i]]]\nmy xs:list int = []\n(0..<3).fold xs add",
        "my add acc i = acc+[[[i]]]\n(0..<3).fold [[1]] add",
    ] {
        assert!(lib.compile_script(src.into()).is_err(), "{src}");
    }
}

#[test]
fn generic_folds_specialize_from_the_item_without_running_it_twice() {
    let source = r#"my flatten ms = ms.fold [] (\acc m -> acc+m)
my copy xs = xs.fold [] (\acc x -> acc+[x])
my wrap xs = xs.fold [] (\acc x -> acc+[(x,[x])])
my observe xs =
    my $count = 0
    my ys = xs.fold []: \acc x ->
        &count = $count+1
        acc+[x]
    ($count,ys)
my empty: list (list int) = []
observe empty
observe [[1]]
observe [[1],[3,4],[]]
flatten [[[1]],[],[[3],[1,2]]]
copy [[[1]],[],[[3],[1,2]]]
copy [1,2]
copy [(true,[2]),(false,[1,3])]
wrap [[1],[2]]
my batches:list (list (list int)) = []
(flatten batches)+[[5]]"#;
    assert_eq!(
        run(source),
        [
            "(0, [])",
            "(1, [[1]])",
            "(3, [[1], [3, 4], []])",
            "[[1], [3], [1, 2]]",
            "[[[1]], [], [[3], [1, 2]]]",
            "[1, 2]",
            "[(true, [2]), (false, [1, 3])]",
            "[([1], [[1]]), ([2], [[2]])]",
            "[[5]]",
        ]
    );
}

#[test]
fn specializing_an_empty_seed_never_reopens_a_pinned_collection() {
    let lib = Prelude::standard().unwrap();
    for body in [
        "my y:array (list int) = copy x",
        "my y:list (array int) = copy x",
        "my y:list (list float) = copy x",
        "my a:list int = []\nmy y = x.fold a (\\b v -> b+[v])",
    ] {
        let src = format!(
            "my copy xs = xs.fold [] (\\a x -> a+[x])\nmy x:list (list int) = [[1],[2]]\n{body}\ny"
        );
        assert!(lib.compile_script(src.clone().into()).is_err(), "{src}");
    }
}

#[test]
fn named_handlers_join_empty_results_at_each_call_site() {
    let src = r#"use std::control::nondet::*
my pairs = nondet::list:
    my x = each [1,2]
    guard (x == 1)
    (x, x+1)
my numbers = nondet::list:
    my x = each [3,4]
    guard (x > 3)
    x
my nested = nondet::list:
    my x = each [5,6]
    guard (x == 6)
    [x,x]
(pairs,numbers,nested)"#;
    assert_eq!(run(src), ["([(1, 2)], [4], [[6, 6]])"]);
}
