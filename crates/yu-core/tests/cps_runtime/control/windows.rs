use super::check;

#[test]
fn a_non_tail_helper_can_extend_the_only_copy_of_the_prefix() {
    for body in [
        "(add xs i)+[i+1]",
        "add (add xs i) (i+1)",
        "(xs+[i])+[i+1]",
        "(typed xs i)+[i+1]",
    ] {
        let t = check(
            &format!(
                r#"my add xs i = xs+[i]
my typed(xs:list int, i:int) = xs+[i]
my step xs i = {body}
my a = (0..<128).fold [] step
say: (builtin::length a,a[0],a[1],a[254],a[255])"#
            ),
            "(256, 0, 1, 127, 128)\n",
        );
        assert_eq!(t.copied_items, 0, "{body}");
        assert_eq!(t.reused_lists, 255, "{body}");
    }
}

#[test]
fn a_later_read_or_a_capture_keeps_the_previous_argument() {
    check(
        r#"my add xs i = xs+[i]
my twice a b = (add a 9,b)
my two xs = (twice xs xs, 4)
my old xs = (add xs 5, xs)
my keep xs =
    my before = \i -> xs[i]
    (add xs 8, before 1)
say: two [1,2]
say: old [3,4]
say: keep [5,6]"#,
        "(([1, 2, 9], [1, 2]), 4)\n([3, 4, 5], [3, 4])\n([5, 6, 8], 6)\n",
    );
}

#[test]
fn a_saved_call_result_does_not_steal_the_other_resumptions_prefix() {
    check(
        r#"act ask:
    our get: () -> int
my add xs i = xs+[i]
my work xs = (add xs (ask::get())) + [4]
say: catch work [1,2]:
    ask::get(), k -> k 5 + k 7"#,
        "[1, 2, 5, 4, 1, 2, 7, 4]\n",
    );
}

#[test]
fn an_open_parameter_keeps_the_handler_on_the_direct_call_path() {
    let t = check(
        r#"act ask:
    our get: () -> int
my read i = ask::get()+i
my call(f:int -> [_] int,i:int) = f i
say: catch call(read,2): ask::get(), k -> k 40"#,
        "42\n",
    );
    assert_eq!((t.calls, t.strict_calls, t.resumes), (2, 2, 1));
}

#[test]
fn curried_and_captured_helpers_can_release_their_argument_buffers() {
    for body in [
        "my step xs i =\n    my put = add xs\n    (put i)+[i+1]",
        "my apply f xs i = (f xs i)+[i+1]\nmy step xs i = apply add xs i",
        "my step xs i = (extend xs i)+[i+1]",
    ] {
        let code = format!(
            r#"my add xs i = xs+[i]
my build a =
    my extend xs i = xs+[a+i]
    {}
    (0..<128).fold [] step
my xs = build 0
say: (builtin::length xs,xs[0],xs[1],xs[254],xs[255])"#,
            body.replace('\n', "\n    ")
        );
        let t = check(&code, "(256, 0, 1, 127, 128)\n");
        assert_eq!(t.copied_items, 0, "{body}");
    }
}
