//! §6.3. The method dictionary depends on both inputs. Its return
//! type depends only on the receiver and the named parent output.
use super::*;

const TYPES: &str = "role Format 'f:
    type inline
    type block
";
const METHODS: &str = "role RenderInline 'f 'x:
    where 'f: Format(inline = 'i)
    our f.render_inline: 'x -> 'i
role RenderBlock 'f 'x:
    where Format('f, block = 'b)
    our f.render_block: 'x -> 'b
struct span { content:str }
struct div_box { content:str }
struct html { tag:int }
struct formula { n:int }
struct theorem_ref { n:int }
";
const IMPL: &str = r#"impl RenderInline html formula:
    our f.render_inline x = span { content:"in " + x.n.show, }
impl RenderBlock html formula:
    our f.render_block x = div_box { content:"out " + x.n.show, }
impl RenderInline html theorem_ref:
    our f.render_inline x = span { content:"定理 " + x.n.show, }
"#;
const FORMAT: &str = "impl Format html:
    type block = div_box
    type inline = span
";
const BOTH: &str = "'a -> 'b -> 'c -> ('d, 'd, 'f) where 'a: RenderInline('b), 'a: Format(inline = 'd), 'a: RenderInline('c), 'a: RenderBlock('b), 'a: Format(block = 'f)";

fn run(src: &str, expected: &str) {
    let mut out = Vec::new();
    compile(src).run(&mut out, 128).unwrap();
    assert_eq!(out, expected.as_bytes());
}

#[test]
fn one_slot_per_receiver_and_field_survives_reopening() {
    let src = format!(
        "{METHODS}{TYPES}{IMPL}{FORMAT}struct paper {{ id:int }}
impl Format paper:
    type inline = str
    type block = int
impl RenderBlock paper formula:
    our p.render_block x = x.n
our draw f x = f.render_block x
our both f x y = (f.render_inline x, f.render_inline y, f.render_block x)
our again f x y = both f x y
our separate f g x = (f.render_inline x, g.render_inline x)
my h = html {{ tag:0, }}
my eq = formula {{ n:42, }}
my ref1 = theorem_ref {{ n:1, }}
say (again h eq ref1).0.content
say (again h eq ref1).1.content
say (draw h eq).content
say (draw (paper {{ id:2, }}) eq + 1)"
    );
    check(
        &src,
        &[
            (
                "draw",
                "'a -> 'b -> 'c where 'a: RenderBlock('b), 'a: Format(block = 'c)",
            ),
            ("both", BOTH),
            ("again", BOTH),
            (
                "separate",
                "'a -> 'b -> 'c -> ('d, 'f) where 'a: RenderInline('c), 'a: Format(inline = 'd), 'b: RenderInline('c), 'b: Format(inline = 'f)",
            ),
        ],
    );
    run(&src, "in 42\n定理 1\nout 42\n43\n");
}

#[test]
fn unused_bodies_are_checked_after_collecting_the_receiver_instances() {
    for rhs in [r#""bad""#, r#"div_box { content:"bad", }"#] {
        let src = format!(
            "{TYPES}{METHODS}impl RenderInline html formula:\n    our f.render_inline x = {rhs}\n{FORMAT}1"
        );
        let lib = Prelude::standard().unwrap();
        for error in [
            lib.compile_script(src.as_str().into()).err(),
            lib.inspect_script(src.as_str().into()).err(),
        ] {
            let error = error.expect("an incompatible body cannot be installed");
            assert_eq!(error.cause, Cause::InconsistentTypes);
            assert_eq!(&src[error.range], rhs);
        }
    }
    let source = format!("{TYPES}{METHODS}{IMPL}");
    reject(&format!("{source}1"), Cause::Unknown("Format".into()));
    reject(
        &format!("{source}{FORMAT}{FORMAT}1"),
        Cause::Ambiguous("Format".into()),
    );
    reject(
        &format!(
            "{source}{}1",
            FORMAT.replace("    type block = div_box\n", "")
        ),
        Cause::Unknown("block".into()),
    );
    reject(
        &format!("{TYPES}{}1", METHODS.replace("inline = 'i", "unknown = 'i")),
        Cause::Unknown("unknown".into()),
    );
    reject(
        &format!("{TYPES}{}1", METHODS.replace("inline = 'i", "inline = 'x")),
        Cause::InconsistentTypes,
    );
}

fn reject(src: &str, want: Cause) {
    let lib = Prelude::standard().unwrap();
    for error in [
        lib.compile_script(src.into()).err(),
        lib.inspect_script(src.into()).err(),
    ] {
        assert_eq!(error.expect(src).cause, want);
    }
}

#[test]
fn attached_instances_and_method_effects_are_independent_of_value_projection() {
    let source = "act ask:
    our get: () -> int
role Types 'a:
    type answer
role Read 'f 'x:
    where 'f: Types(answer = 'i)
    type fx
    our f.read_it: 'x -> [fx] 'i
struct k { n:int } with:
    impl Read bool:
        type fx = [ask]
        our f.read_it x = ask::get()
    impl Types:
        type answer = int
our call f x = f.read_it x
say (catch call (k { n:7, }) true: ask::get(), k -> k 6)";
    check(
        source,
        &[(
            "call",
            "'a -> 'b -> ['e] 'c where 'a: Read('b, fx = 'e), 'a: Types(answer = 'c)",
        )],
    );
    run(source, "6\n");
}

#[test]
fn an_explicit_parent_output_binds_the_same_slot_in_either_order() {
    let src = "role Types 'a:
    type answer
role Read 'f 'x:
    where 'f: Types(answer = 'i)
    our f.read_it: 'x -> 'i
struct k { n:int }
impl Types k:
    type answer = int
impl Read k bool:
    our f.read_it x = f.n
our call (f:'a) (x:'b) =
    where 'a: Read('b), 'a: Types(answer = 'c)
    f.read_it x
say (call (k { n:7, }) true)";
    for clauses in [
        "'a: Read('b), 'a: Types(answer = 'c)",
        "Types('a, answer = 'c), Read('a, 'b)",
    ] {
        let program = src.replace("'a: Read('b), 'a: Types(answer = 'c)", clauses);
        check(
            &program,
            &[(
                "call",
                "'a -> 'b -> 'c where 'a: Read('b), 'a: Types(answer = 'c)",
            )],
        );
        run(&program, "7\n");
        run(&program.replace("answer = 'c", "answer = float"), "7\n");
        reject(
            &program.replace("answer = 'c", "answer = str"),
            Cause::InconsistentTypes,
        );
    }
}
