//! §4b.2–3. Storage, shape and rounding must survive suspension.
use super::*;
use yu_core::effect::nominal::syntax::script::RunError;

#[test]
fn exact_orthogonal_regression() {
    examples(&["14_orthogonal_regression"]);
}

#[test]
fn curried_dot_and_user_shadowing() {
    check(
        r#"my f (x:list int)=vec x
my g=dot (f ([1]+[2]))
say (g (vec [2,3]))"#,
        "8\n",
    );
    check(
        r#"my vec x=x
my mat x=x
my dot x=x
say (dot (vec (mat [1])))"#,
        "[1]\n",
    );
}

#[test]
fn rectangular_products_and_pointwise_arithmetic() {
    check(
        r#"my x=vec [1,2,3]
my y=vec [4,5,6]
my a=mat [[1,2,3],[4,5,6]]
my b=mat [[1,2],[3,4],[5,6]]
say (x+y)
say (y-x)
say (dot x y)
say (a*b)
say (a*x)
say (a+a)
say (a-a)"#,
        "vec [5, 7, 9]\nvec [3, 3, 3]\n32\nmat [[22, 28], [49, 64]]\nvec [14, 32]\nmat [[2, 4, 6], [8, 10, 12]]\nmat [[0, 0, 0], [0, 0, 0]]\n",
    );
}

#[test]
fn a_zero_width_retains_the_row_count_and_element_type() {
    check(
        r#"say (mat [])
say (mat [[],[]])
say (vec [])
say (dot (vec []) (vec []))
say ((mat [[],[]])*(vec []))
say ((mat [[],[]])*(mat []))
my a:vec float=vec []
my b:vec rat=vec []
say (dot a a)
say (dot b b)"#,
        "mat []\nmat [[], []]\nvec []\n0\nvec [0, 0]\nmat [[], []]\n0.0\n0/1\n",
    );
}

#[test]
fn one_column_type_per_instantiation() {
    check(
        r#"my f x = vec x
my r: vec float = f [1,2]
my s = f [2,3]
say r
say s"#,
        "vec [1.0, 2.0]\nvec [2, 3]\n",
    );
}

#[test]
fn mixed_elements_do_not_imply_a_conversion_of_the_source() {
    check(
        r#"my a = [1,2.0]
say a
say: vec a
say (mat [[1.0,2],[3,4]])
say a"#,
        "[1, 2.0]\nvec [1.0, 2.0]\nmat [[1.0, 2.0], [3.0, 4.0]]\n[1, 2.0]\n",
    );
}

#[test]
fn a_later_dot_and_addition_determine_an_earlier_vector() {
    check(
        r#"my v=vec [1,2]
my w=vec [1.0,2.0]
say v
say (v+w)
say v
say (dot v w)"#,
        "vec [1.0, 2.0]\nvec [2.0, 4.0]\nvec [1.0, 2.0]\n5.0\n",
    );
}

#[test]
fn exact_and_binary64_products_keep_their_order() {
    check(
        r#"my v = vec [100000000000000000000]
say (dot v v)
say ((mat [[1/3,2/3]])*(vec [6,9]))
say ((mat [[1e20, -1e20,1.0]]) * (vec [1.0,1.0,1.0]))"#,
        "10000000000000000000000000000000000000000\nvec [8/1]\nvec [1.0]\n",
    );
}

#[test]
fn each_resume_reads_the_same_initial_triangle() {
    let t = check(
        r#"act pick:
    our get: () -> int
my r = [[3,6,-3]]
my add = qr_update r
my both(action: [pick] _) = catch action:
    pick::get(), k -> (k 4) + (k 0)
    v -> v
say: both:
    my n = pick::get()
    (add [[n,n*2,0-n]])[0][0]
say r"#,
        "8.0\n[[3.0, 6.0, -3.0]]\n",
    );
    assert_eq!((t.captures, t.resumes), (1, 2));
}

#[test]
fn shape_checks_precede_the_first_access() {
    let lib = Prelude::standard().unwrap();
    for (src, message) in [
        (
            r#"say (mat [[1],[2,3]])"#,
            "matrix rows have different lengths",
        ),
        (r#"say ((vec [1])+(vec [1,2]))"#, "incompatible dimensions"),
        (
            r#"say ((mat [[1,2]])-(mat [[1],[2]]))"#,
            "incompatible dimensions",
        ),
        (r#"say (dot (vec []) (vec [1]))"#, "incompatible dimensions"),
        (
            r#"say ((mat [[1]])*(mat [[1],[2]]))"#,
            "incompatible dimensions",
        ),
        (r#"say ((mat [])*(vec [1]))"#, "incompatible dimensions"),
        (r#"say ((mat [[],[]])+(mat []))"#, "incompatible dimensions"),
        (
            r#"say (qr_update [[1],[2]] [])"#,
            "incompatible QR dimensions",
        ),
        (r#"say (qr_update [] [[]])"#, "incompatible QR dimensions"),
        (
            r#"say (qr_update [[1,2]] [[3],[5,6]])"#,
            "incompatible QR dimensions",
        ),
    ] {
        let (script, p) = lib.compile_cps_at(src.into(), None).unwrap();
        let err = script
            .run_with_host(&mut Vec::new(), 32, Host::Preview)
            .unwrap_err();
        assert!(
            matches!(err,RunError::Abort(s) if s.as_ref()==message),
            "{src}"
        );
        assert_eq!(p.run(32), Err(RuntimeError::Abort(message.into())), "{src}");
    }
}
