use super::*;

fn check(src: &str, answer: &str, taken: usize) {
    use crate::effect::nominal::syntax::script::RunTarget;
    Prelude::standard()
        .unwrap()
        .run_selected(src.into(), None, false, true, |target| {
            let RunTarget::Registers(p) = target else {
                panic!("expected the register VM")
            };
            let mut report = Report::default();
            let bytes = execute::<false>(&p.0, 1024, &mut report, None).unwrap();
            assert_eq!(bytes, answer.as_bytes(), "{src}");
            assert_eq!(p.observe(1024).unwrap().0, bytes);
            assert_eq!(report.strict_calls, taken, "{src}");
            let short = execute::<false>(&p.0, 1, &mut Report::default(), None);
            assert_eq!(short.ok(), p.observe(1).ok().map(|pair| pair.0));
            Ok(Vec::new())
        })
        .unwrap();
}

const APPLY: &str = "my select cmp a b = if cmp a b: 1 else: 0\n";

#[test]
fn adjacent_comparisons_preserve_argument_order_and_aliasing() {
    for body in [
        "my lt (x:int) y = x < y\nsay: select lt 3 4",
        "my gt (x:str) y = y > x\nsay: select gt \"α\" \"β\"",
        "my equal x y = x == y\nsay: select equal 3.5 3.5",
        "my lt (x:int) y = x < y\nmy other f = select f 3 4\nsay: other lt",
    ] {
        check(&format!("{APPLY}{body}"), "1\n", 1);
    }
    check(
        &format!(
            "{}my lt (x:int) y = x < y\nsay: select lt 3 3",
            APPLY.replace("cmp a b:", "cmp a a:")
        ),
        "0\n",
        1,
    );
}

#[test]
fn another_instruction_or_a_suspension_uses_the_full_call() {
    check(
        &format!(
            "{}my lt (x:int) y = x < y\nsay: select lt 3 3",
            APPLY.replace("cmp a b:", "cmp a (b+1):")
        ),
        "1\n",
        0,
    );
    check(
        &format!(
            r#"act coin:
    our toss: () -> bool
my both(x: [coin] _) = catch x:
    coin::toss(), k -> both(k true) + both(k false)
my step a =
    my head = if coin::toss(): a else: a+1
    \b -> head < b
{APPLY}say: both: select step 3 4"#
        ),
        "1\n",
        0,
    );
}

#[test]
fn adjacent_steps_keep_prefixes_captures_and_the_tail_destination() {
    check(
        &format!("{APPLY}my build n = \\x y -> x + n < y\nsay: select (build 4) 3 4"),
        "0\n",
        1,
    );

    for (src, answer) in [
        (
            r#"my apply f a b c = f a b c
my tri x y z = x*100+y*10+z
say: apply tri 1 2 3"#,
            "123\n",
        ),
        (
            r#"my run f x = f x 2 3 x
my digits a b c d = 1000*a + 100*b + 10*c + d
say: run digits 7"#,
            "7237\n",
        ),
        (
            r#"my apply f a b = f a b
my tri x y z = x*100+y*10+z
say: apply (tri 9) 2 3"#,
            "923\n",
        ),
        (
            r#"my join f x y = f x y
my append (x:str) (y:str) = y+x
say: join append "λ" "xy""#,
            "xyλ\n",
        ),
    ] {
        check(src, answer, 1);
    }
}

#[test]
fn a_text_loop_can_apply_a_score_to_the_current_word_length() {
    check(
        r#"my add f xs =
    my $s = 0
    for word in xs:
        my k = word.len
        my t = f k 2
        &s += t
    $s
my text = ("the quick brown fox jumps over the lazy dog ".repeat 4).trim
say: add (\k scale -> k*scale+1) (text.split " ")"#,
        "316\n",
        36,
    );
}

#[test]
fn checked_failure_and_effectful_bodies_keep_every_stage() {
    check(
        r#"my apply f a b = f a b
my triple x y = x*3 + y
say: apply triple 4000000000000000000 7"#,
        "12000000000000000007\n",
        0,
    );
    check(
        r#"act coin:
    our toss: () -> bool
my both(x: [coin] _) = catch x:
    coin::toss(), k -> both(k true) + both(k false)
my other f a b = f a b
my step a b = if coin::toss(): a-b else: b+a
say: both: other step 7 3"#,
        "14\n",
        0,
    );
}
