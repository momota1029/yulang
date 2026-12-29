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
fn another_instruction_a_capture_or_a_suspension_uses_the_full_call() {
    check(
        &format!(
            "{}my lt (x:int) y = x < y\nsay: select lt 3 3",
            APPLY.replace("cmp a b:", "cmp a (b+1):")
        ),
        "1\n",
        0,
    );
    check(
        &format!("{APPLY}my build n = \\x y -> x + n < y\nsay: select (build 4) 3 4"),
        "0\n",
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
