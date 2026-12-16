//! Compile a suspended inline sequence using ordinary Y3 functions and roles.
use super::*;
use yu_core::effect::nominal::syntax::yumark::{InlineStep, fold_inline};

const DOC: &str = include_str!("../../../../examples/yumark_inline_tree.yu");
const HTML: (&str, &str) = ("html_parts", "() -> [ask, joined, log, read] str");
const PAPER: (&str, &str) = ("paper_parts", "() -> [ask, read] int");

fn output(src: &str, expected: &str) {
    let mut out = Vec::new();
    compile(src).run(&mut out, 128).unwrap();
    assert_eq!(out, expected.as_bytes());
}

// Test adapter for the three suspended bindings in the example.
// Give each join a binding so that a large tree doesn't have to pass
// through the surface parser as a single nested expression.
fn document(names: &[&str]) -> String {
    let mut code = String::new();
    let mut i = 0;
    let root = fold_inline(names, |step| -> Result<String, ()> {
        match step {
            InlineStep::Leaf(name) => Ok(name.to_string()),
            InlineStep::Join(l, r) => {
                let name = format!("part{i}");
                i += 1;
                code.push_str(&format!("my {name} = branch {l} {r}\n"));
                Ok(name)
            }
        }
    })
    .unwrap()
    .unwrap();
    DOC.replace(
        "my doc = branch a (branch b c)",
        &format!("{code}my doc = {root}"),
    )
}

#[test]
fn odd_remainders_go_right_and_joins_follow_both_children() {
    for src in [DOC, &document(&["a", "b", "c"])] {
        check(src, &[HTML, PAPER]);
        output(
            src,
            "ready\nask\nlog\nread\n(43|C)\n(A|(43|C))\n(A|(43|C))\nask\nread\n44\n",
        );
    }
    let five = document(&["a", "b", "c", "a", "b"]);
    check(&five, &[HTML, PAPER]);
    output(
        &five,
        concat!(
            "ready\nask\nlog\n(A|43)\nread\nask\nlog\n(A|43)\n",
            "(C|(A|43))\n((A|43)|(C|(A|43)))\n((A|43)|(C|(A|43)))\nask\nread\nask\n87\n"
        ),
    );
}

#[test]
fn only_sequences_with_two_or_more_leaves_require_join() {
    let without_join = |src: &str| {
        let (start, rest) = src.split_once("impl JoinInline html html_pair:").unwrap();
        let (_, end) = rest.split_once("my html_pack").unwrap();
        format!("{start}my html_pack{end}")
    };
    let single = without_join(&document(&["b"]));
    check(
        &single,
        &[
            ("html_parts", "() -> [ask, log] str"),
            ("paper_parts", "() -> [ask] int"),
        ],
    );
    output(&single, "ready\nask\nlog\n43\nask\n42\n");
    reject(
        &without_join(&document(&["a", "b"])),
        Cause::Unknown("JoinInline".into()),
    );
}

#[test]
fn a_resumption_repeats_only_the_remaining_work() {
    let (before, _) = DOC.split_once("say \"ready\"").unwrap();
    let src = format!("{before}say (handle (html_parts()))");
    output(
        &src.replace("handle (k 42)", "handle (k 42) + handle (k 3)"),
        "ask\nlog\nread\n(43|C)\n(A|(43|C))\nlog\nread\n(4|C)\n(A|(4|C))\n(A|(43|C))(A|(4|C))\n",
    );
    output(&src.replace("handle (k 42)", "\"stop\""), "ask\nstop\n");
}

fn reject(src: &str, want: Cause) {
    let lib = Prelude::standard().unwrap();
    for err in [
        lib.compile_script(src.into()).err(),
        lib.inspect_script(src.into()).err(),
    ] {
        assert_eq!(err.expect(src).cause, want);
    }
}

#[test]
fn missing_leaf_is_required_at_use_and_declared_rows_bound_both_kinds_of_body() {
    let incomplete = DOC.replace(
        "impl RenderInline paper formula:\n    type effects = []\n    our p.render_inline x = x.n\n",
        "",
    );
    let html_only = incomplete
        .replace("our paper_parts () = doc paper_pack (paper { id:1, })", "")
        .replace("say (handle (paper_parts()))", "");
    check(&html_only, &[HTML]);
    output(
        &html_only,
        "ready\nask\nlog\nread\n(43|C)\n(A|(43|C))\n(A|(43|C))\n",
    );
    reject(&incomplete, Cause::Unknown("RenderInline".into()));
    for declared in ["type effects = [log]", "type effects = [joined]"] {
        reject(
            &DOC.replace(declared, "type effects = []"),
            Cause::InconsistentTypes,
        );
    }
}

#[test]
fn structural_pass_is_linear_in_calls_and_logarithmic_in_depth() {
    for n in [0, 1, 2, 3, 4, 5, 1023, 1024, 1025, 100_000usize] {
        let mut calls = 0;
        let mut next = 0;
        let depth = fold_inline(&(0..n).collect::<Vec<_>>(), |step| -> Result<u32, ()> {
            calls += 1;
            Ok(match step {
                InlineStep::Leaf(&i) => {
                    assert_eq!(i, next);
                    next += 1;
                    0
                }
                InlineStep::Join(l, r) => 1 + l.max(r),
            })
        })
        .unwrap();
        assert_eq!(next, n);
        assert_eq!(calls, n + n.saturating_sub(1));
        assert_eq!(depth, (n > 0).then(|| n.next_power_of_two().ilog2()));
    }
}

#[test]
fn separately_defined_words_share_types_but_keep_their_own_values() {
    let more = concat!(
        "our e = leaf (\\_ -> formula { n:1, })\n",
        "our d = leaf (\\_ -> word { text:\"D\", })\n",
        "my b = leaf",
    );
    let src = document(&["a", "d", "d", "a"])
        .replace("my a = leaf", "our a = leaf")
        .replace("my c = leaf", "our c = leaf")
        .replace("my b = leaf", more)
        .replace("my part", "our part");
    let image = compile(&src);
    let scheme = |name: &str| &image.schemes().iter().find(|(n, _)| n == name).unwrap().1;
    assert!(std::sync::Arc::ptr_eq(scheme("a"), scheme("d")));
    assert!(std::sync::Arc::ptr_eq(scheme("part0"), scheme("part1")));
    // Only the effect differs for c, and only the dictionary key for e.
    for different in ["c", "e"] {
        assert!(!std::sync::Arc::ptr_eq(scheme("a"), scheme(different)));
    }
    let mut out = vec![];
    image.run(&mut out, 128).unwrap();
    assert_eq!(
        out,
        b"ready\n(A|D)\n(D|A)\n((A|D)|(D|A))\n((A|D)|(D|A))\n4\n"
    );
}

#[test]
fn positional_calls_reuse_the_prefix_and_preserve_leaf_values_and_effects() {
    let src = DOC.replace(
        "my doc = branch a (branch b c)",
        r#"my d = leaf (\_ -> word { text:"D", })
our left = branch(a, b)
our right = branch(d, b)
our other = branch(a, c)
my doc = branch(left, right)"#,
    );
    let image = compile(&src);
    let scheme = |name: &str| &image.schemes().iter().find(|(n, _)| n == name).unwrap().1;
    assert!(std::sync::Arc::ptr_eq(scheme("left"), scheme("right")));
    assert!(!std::sync::Arc::ptr_eq(scheme("left"), scheme("other")));
    let mut out = Vec::new();
    image.run(&mut out, 128).unwrap();
    assert_eq!(
        out,
        b"ready\nask\nlog\n(A|43)\nask\nlog\n(D|43)\n((A|43)|(D|43))\n((A|43)|(D|43))\nask\nask\n86\n"
    );
}
