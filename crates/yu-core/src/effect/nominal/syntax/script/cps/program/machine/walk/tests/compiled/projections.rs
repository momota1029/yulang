use super::*;

#[test]
fn rebind_a_wide_parent_with_a_compact_child() {
    let r = compiled(MIXED);
    assert_eq!((r.calls, r.misses, r.restarts), (2, 0, 0));
    assert_eq!((r.decoded, r.replayed), (3, 3));
}

#[test]
fn alternating_roots_with_the_same_shape_do_not_share_values() {
    let r = compiled(&format!(
        r#"{TREE}my other = tree::node(tip 30, 70, tip 20)
my run root i =
    my push z v = z*10+v+i
    walk root 0 push
say: run t 1
say: run other 2
say: run t 3
say: run other 4"#
    ));
    assert_eq!((r.calls, r.misses, r.restarts), (4, 0, 0));
    assert_eq!((r.decoded, r.replayed), (14, 14));
}

#[test]
fn a_longer_path_restarts_before_any_updates_are_visible() {
    let r = compiled(&format!(
        r#"{TREE}{REQUEST}my take(x: [out] _, n: int) = catch x:
    out::give v, k -> if n == 0: v else: take(k v, n-1)
    ans -> ans
my run root n =
    my $seen = 0
    my push z v =
        &seen = $seen*10+v
        z + out::give v
    my a = take(walk root 1 push, n)
    a*1000+$seen
say: run t 1
say: run t 4
say: run t 3
say: run t 0"#
    ));
    assert_eq!((r.calls, r.cuts, r.misses, r.restarts), (4, 2, 0, 1));
    assert_eq!(r.resumed, 7);
    assert!(r.replayed > 7);
}

#[test]
fn a_captured_product_can_change_on_the_same_root() {
    let r = compiled(&format!(
        r#"{TREE}my run root i =
    my weights = (i+1, i*i)
    my push z v =
        my (a, b) = weights
        z + a*v+b
    walk root 0 push
say: run t 1
say: run t 7
say: run t 5"#
    ));
    assert_eq!((r.calls, r.misses), (3, 0));
    assert_eq!((r.decoded, r.replayed), (7, 14));
}

#[test]
fn an_external_product_read_in_the_body_cannot_be_replayed() {
    let r = compiled(&format!(
        r#"{TREE}my run root i =
    my weights = (i+1, (i*i, i))
    my push z v =
        my (a, pair) = weights
        my (b, c) = pair
        z + a*v+b+c
    walk root 0 push
say: run t 1
say: run t 7
say: run t 5"#
    ));
    assert_eq!((r.calls, r.misses), (3, 0));
    assert_eq!(r.replayed, 0);
}

#[test]
fn reuse_preserves_order_and_can_follow_a_different_child() {
    let r = compiled(
        r#"enum bin = tip(int, int) | fork(bin, bin)
my visit t n f = case t:
    bin::tip(v,w) -> f (v+w)
    bin::fork(l,r) -> if n == 0: visit l n f else: visit r n f
my scale v = v*10
my t = bin::fork(bin::tip(4,1), bin::tip(9,2))
say: visit t 0 scale
say: visit t 1 scale
say: visit t 1 scale"#,
    );
    assert_eq!((r.calls, r.misses, r.restarts), (3, 0, 1));
    assert_eq!((r.decoded, r.replayed), (4, 2));
}

#[test]
fn a_new_parent_rebinds_scalars_and_requires_every_child() {
    let r = compiled(&format!(
        r#"{TREE}my left = tip 1
my right = tip 3
my other = tip 9
my append z v = z*10+v
my run x v =
    my root = tree::node(left,v,x)
    walk root 0 append
say: run right 2
say: run right 5
say: run other 7
say: run right 8"#
    ));
    assert_eq!((r.calls, r.misses, r.restarts), (4, 0, 0));
    assert_eq!((r.decoded, r.replayed), (14, 14));
}

#[test]
fn a_single_projection_can_replay_the_parent_and_tuple_at_distinct_sites() {
    let r = compiled(
        r#"enum bin = tip(int, int) | fork(bin, bin)
my visit t f = case t:
    bin::tip(_,v) -> f v
    bin::fork(l,_) -> visit l f
my scale v = v*10
my t = bin::fork(bin::tip(4,1), bin::tip(9,2))
say: visit t scale
say: visit t scale"#,
    );
    assert_eq!((r.calls, r.misses, r.restarts), (2, 0, 0));
    assert_eq!((r.decoded, r.replayed), (4, 4));
}
