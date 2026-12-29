//! §4b.1, §6.5. A stored row retains the declared constructor owner
//! through append, option tags and writes in another statement root.
use super::*;

const DECLARATIONS: &str = "enum B=red int | blue
enum C=red int | blue
type A=opt (opt B)";

fn reject(body: &str) {
    let src = format!("{DECLARATIONS}\n{body}");
    let error = compile(&src).err().expect(&src);
    assert!(
        matches!(
            error.cause,
            Cause::InconsistentTypes
                | Cause::Branch(yu_core::recursive::branch::Error::Inconsistent)
        ),
        "{src}: {error:?}"
    );
}

#[test]
fn an_empty_sequence_has_no_tag_to_convert() {
    let src = format!(
        "{DECLARATIONS}
my f x=[]
my v=f 0
my a:list B=v
my b:list B=v
(a,b)"
    );
    assert_eq!(run(&src).0, ["([], [])"]);
    reject("my f x=[]\nmy v=f 0\nmy a:list B=v\nmy b:list C=v\n(a,b)");
    reject("my v:list B=[]\nv+[C::blue]");
    reject("my v:list (opt B)=[nil]\nmy w:list (opt C)=v\nw");
}

#[test]
fn a_function_reuses_the_stored_row_and_evaluates_each_side_once() {
    let src = r#"enum B=red int | blue
my f (xs:list B) = xs+[B::red {say "more"; 2}]
my v:list B=[B::red {say "first"; 1}]
[..f v,B::blue]"#;
    let (values, printed) = run(src);
    assert_eq!(values, ["[B::red 1, B::red 2, B::blue]"]);
    assert_eq!(printed, "first\nmore\n");
}

#[test]
fn writes_through_captures_keep_the_owner_even_before_the_first_payload() {
    let src = format!(
        "{DECLARATIONS}
my $v:array A=[nil,just nil]
my change x =
    &v[1]=just (just (B::red x))
    ()
my before = $v
my _=change 5
(before,$v)"
    );
    assert_eq!(
        run(&src).0,
        ["([opt::nil, opt::just opt::nil], [opt::nil, opt::just opt::just(B::red 5)])"]
    );
    reject(
        "my $v:array A=[nil,just nil]
my change x =
    &v[1]=just (just (C::red x))
    ()
$v",
    );
    reject("my $v:array B=[B::blue]\nfor i in 1..<4: &v[0]=C::red i\n$v");
}

#[test]
fn indexing_writes_the_current_packet_without_mutating_a_snapshot() {
    let src = format!(
        "{DECLARATIONS}
my $v:array B=[B::blue]
my before = $v
for i in 1..<4: &v[0]=B::red i
($v,before)"
    );
    assert_eq!(run(&src).0, ["()", "([B::red 3], [B::blue])"]);
}
