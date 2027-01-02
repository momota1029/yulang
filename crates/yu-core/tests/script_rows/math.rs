use super::*;

const DEMO: &str = include_str!("../../../../examples/yumark_math.yu");
const DRAW: &str = "say ((html {tag:0,}).render (manuscript::get()))\n";

fn header() -> &'static str {
    DEMO.split_once("say \"<!doctype").unwrap().0
}
fn output(src: &str) -> String {
    let mut out = Vec::new();
    compile(src).run(&mut out, 512).unwrap();
    String::from_utf8(out).unwrap()
}

#[test]
fn horizontal_space_keeps_the_unit_and_long_negations_are_single_operators() {
    let ml = output(r#"say ('$a hspace(38mm) <= b hspace(-.5em) c hspace(1pt) d$).mathml"#);
    for (data, width) in [("38000 1", "38mm"), ("-500 2", "-0.5em"), ("1000 0", "1pt")] {
        assert!(
            ml.contains(&format!("<mspace data-hspace='{data}' width='{width}'/>")),
            "{ml}"
        );
    }
    let ml = output(
        r#"say ('$arrow.l.long.not arrow.r.long.not arrow.l.r.long.not arrow.l.double.long.not arrow.r.double.long.not arrow.l.r.double.long.not arrow.r.not$).mathml"#,
    );
    for arrow in '⟵'..='⟺' {
        assert!(ml.contains(&format!("<mo>{arrow}\u{338}</mo>")), "{ml}");
    }
    assert!(ml.contains("<mo>↛</mo>"), "{ml}");
    let lib = Prelude::standard().unwrap();
    for body in [
        "hspace(1)",
        "hspace()",
        "hspace(351mm)",
        "hspace(1pt,2pt)",
        "hspace(1+1em)",
    ] {
        let src = format!("say ('$ {body} $).mathml");
        assert!(lib.compile_script(src.into()).is_err(), "{body}");
    }
}

#[test]
fn control_space_is_not_a_quoted_text_atom() {
    let ml = output(r#"say ('$a space b " " c$).mathml"#);
    assert!(
        ml.contains("<mspace width='0.333333em' class='word'/>"),
        "{ml}"
    );
    assert!(ml.contains("<mtext> </mtext>"), "{ml}");
}

#[test]
fn evaluation_bar_is_scoped_to_lr_and_never_reinterprets_a_pair() {
    let out = output(&format!(
        "{}{DRAW}...\n$lr(frac(d,d t) f(t) |)_(t=0) + x|_0 + abs(y) + lr(|z|) + lr(||w||)$",
        header()
    ));
    assert_eq!(
        out.matches("<mo stretchy='true'>|</mo>").count(),
        1,
        "{out}"
    );
    assert!(
        out.contains("</mrow><mo stretchy='true'>|</mo></mrow><mrow><mi>t</mi>"),
        "{out}"
    );
    assert!(out.contains("<msub><mo>|</mo><mn>0</mn></msub>"), "{out}");
    assert_eq!(
        out.matches("<mo stretchy='true'>‖</mo>").count(),
        2,
        "{out}"
    );
}

#[test]
fn explicit_parentheses_keep_their_script_nucleus_without_a_middle_bar() {
    let ml = output(r#"say ('$lr((x))^2 + (x)^2 + lr(a+b)^2$).mathml"#);
    assert!(
        ml.contains("<msup><mrow><mo fence='true' stretchy='true'>(</mo>"),
        "{ml}"
    );
    assert_eq!(ml.matches("fence='true'").count(), 2, "{ml}");
}

#[test]
fn explicit_square_brackets_keep_their_script_nucleus_without_a_middle_bar() {
    let ml = output(r#"say ('$lr([x])^2 + [x]^2 + fixed([x])^2$).mathml"#);
    assert!(
        ml.contains("<msup><mrow><mo fence='true' stretchy='true'>[</mo>"),
        "{ml}"
    );
    assert_eq!(ml.matches("fence='true'").count(), 2, "{ml}");
}

#[test]
fn short_braces_keep_explicit_fence_classes_even_without_a_middle_bar() {
    let ml = output(
        r#"say ('$lr(brace.l x brace.r)^2 + fixed(brace.l x brace.r)^2 + brace.l x brace.r$).mathml"#,
    );
    assert!(
        ml.contains("<msup><mrow><mo fence='true' stretchy='true'>{</mo>"),
        "{ml}"
    );
    assert!(
        ml.contains("<msup><mrow><mo stretchy='false'>{</mo>"),
        "{ml}"
    );
    assert!(ml.contains("<mo>{</mo><mi>x</mi><mo>}</mo>"), "{ml}");
    assert_eq!(ml.matches("stretchy='true'").count(), 2, "{ml}");
    assert_eq!(ml.matches("stretchy='false'").count(), 2, "{ml}");
}

#[test]
fn explicit_bars_keep_their_script_nucleus_and_leave_abs_and_evaluation_alone() {
    let ml = output(r#"say ('$lr(| x |)^2 + abs(y) + lr(z |)_0$).mathml"#);
    let bar = "<mo fence='true' stretchy='true'>|</mo>";
    assert!(ml.contains(&format!("<msup><mrow>{bar}")), "{ml}");
    assert_eq!(ml.matches(bar).count(), 2, "{ml}");
    assert_eq!(ml.matches("<mo>|</mo>").count(), 2, "{ml}");
    assert_eq!(ml.matches("<mo stretchy='true'>|</mo>").count(), 1, "{ml}");
}

#[test]
fn middle_bars_are_stretchy_separators_scoped_to_their_lr_pair() {
    let ml = output(
        r#"say ('$lr(brace.l x middle(bar) P(x) middle(bar) lr([y middle(bar) z]) brace.r)_i + a mid b + Big(mid)$).mathml"#,
    );
    let bar = "<mo separator='true' stretchy='true' lspace='0em' rspace='0em'>|</mo>";
    assert_eq!(ml.matches(bar).count(), 3, "{ml}");
    assert!(
        ml.contains("<msub><mrow><mo fence='true' stretchy='true'>{</mo>"),
        "{ml}"
    );
    assert!(
        ml.contains("<mo fence='true' stretchy='true'>]</mo>"),
        "{ml}"
    );
    assert!(ml.contains("<mo>∣</mo>"), "{ml}");
    let lib = Prelude::standard().unwrap();
    for body in [
        "middle(bar)",
        "x middle(bar) y",
        "fixed((x middle(bar) y))",
        "fixed(brace.l x middle(bar) y brace.r)",
        "lr(x middle(bar) y)",
        "lr((middle(bar) y))",
        "lr((x middle(bar)))",
        "lr(brace.l x middle(mid) y brace.r)",
        "lr(brace.l x middle(bar,bar) y brace.r)",
    ] {
        let src = format!("say ('$ {body} $).mathml");
        assert!(lib.compile_script(src.into()).is_err(), "{body}");
    }
}

#[test]
fn fixed_and_scalable_norms_can_nest_inside_explicit_scripts() {
    let ml = output(r#"say ('$lr(|| fixed(|| A ||)_2 ||)_p + || B ||$).mathml"#);
    assert_eq!(ml.matches("<mo stretchy='true'>‖</mo>").count(), 2, "{ml}");
    assert_eq!(ml.matches("<mo stretchy='false'>‖</mo>").count(), 2, "{ml}");
    assert_eq!(ml.matches("<mo>‖</mo>").count(), 2, "{ml}");
    assert!(ml.contains("<msub><mrow><mo stretchy='true'>‖"), "{ml}");
}

#[test]
fn single_and_double_delimiters_use_the_paragraph_context() {
    let out = output(DEMO);
    assert_eq!(out.matches("<math ").count(), 4);
    assert_eq!(out.matches("display='block'").count(), 3);
    assert!(out.contains("<p>ベクトルのノルムの二乗 <math "));
    let bar = "<mo stretchy='true'>‖</mo>";
    let mut norms = out.split(bar);
    assert!(norms.next().unwrap().ends_with("<mrow>"));
    assert!(norms.next().unwrap().contains("<mi>x</mi>"));
    assert_eq!(out.matches(bar).count(), 4);
    assert!(out.contains(" を成分で表す。</p><math "));
    assert!(out.contains("</math><p>各成分の二乗を足すと、</p><math "));
    assert!(out.contains("<msubsup><mi>x</mi><mi>i</mi><mn>2</mn></msubsup>"));
    assert!(
        out.contains(
            "</math><p>となる。</p><p>次の二つの関数を例に、等号の位置を揃える。</p><math "
        )
    );
    assert_eq!(out.matches("<mtr>").count(), 2);
    assert_eq!(out.matches("<mtd style='text-align:right").count(), 2);
    assert_eq!(out.matches("<mtd style='text-align:left").count(), 2);
    assert!(out.contains("<mfrac>") && out.contains("<msqrt>"));
    assert_eq!(output(&DEMO.replace('\n', "\r\n")), out);
}

#[test]
fn formulas_have_nominal_inputs_and_results_and_preserve_hole_order() {
    let src = r#"our eq = '$x$
our sq x = '$\x;^2$
my ping s = { say s; '$x$ }
our expr () = '$\ping("A")^\ping("B")_\ping("C")$
say (expr()).mathml"#;
    check(
        src,
        &[
            ("eq", "math"),
            ("sq", "math -> math"),
            ("expr", "() -> [out] math"),
        ],
    );
    assert!(output(src).starts_with("A\nB\nC\n<mrow>"));
    assert_eq!(
        output(
            r#"my $x = 3
say $x
say ('$f(x) < "<&>"$).mathml"#
        ),
        "3\n<mrow><mi>f</mi><mrow><mo>(</mo><mrow><mi>x</mi></mrow><mo>)</mo></mrow><mo>&lt;</mo><mtext>&lt;&amp;&gt;</mtext></mrow>\n"
    );
}

#[test]
fn definitions_run_in_order_once_per_draw_and_are_not_paragraphs() {
    let text = r#"\my first = { say "A"; "a" };
\first; \first;
\my second =
    { say "B"; first + "b" }
\second;"#;
    let src = format!("{}{DRAW}{DRAW}...\n{text}", header());
    assert_eq!(output(&src), "A\nB\n<p>a a</p><p>ab</p>\n".repeat(2));
    let quoted = format!(
        "{}my doc = '{{\n{text}}}\nsay (doc (html {{tag:0,}}))",
        header()
    );
    assert_eq!(output(&quoted), "A\nB\n<p>a a</p><p>ab</p>\n");
    assert_eq!(output(&format!("...\n{text}")), "");
    let literal = format!(
        "{}{DRAW}...\n価格\\$5\n\n\\my word = \"字\";\n\\word;",
        header()
    );
    assert_eq!(output(&literal), "<p>価格$5</p><p>字</p>\n");
}

#[test]
fn check_lexical_scope_and_typed_holes_even_without_a_draw() {
    let lib = Prelude::standard().unwrap();
    for src in [
        "...\n\\x;\n\\my x = 1;",
        "...\n$\\missing$",
        "...\n$unknown(x)$",
        "...\n\\my x = 1;\n$\\x$",
        "...\n\\my norm x = '$lr(|| \\x ||)$;\n$\\norm(42)$",
        "our wrong () = '$sqrt(x$",
        "our wrong () = '$x^$",
        "our wrong () = '$frac(x)$",
        "our wrong () = '$undefined$",
    ] {
        assert!(lib.compile_script(src.into()).is_err(), "{src}");
    }
    assert_eq!(
        output("...\n\\my norm x = '$lr(|| \\x ||)$;\n$norm(42)$"),
        ""
    );
}

#[test]
fn one_composite_formula_needs_only_one_renderer_and_keeps_initializer_effects() {
    let src = format!(
        r#"{}our doc = '{{
\my x = {{ say "init"; '$x$ }};
\my sq z = '$\z;^2$;
$sq(\x)$}}"#,
        header()
    );
    check(
        &src,
        &[(
            "doc",
            "'a -> ['e, out] 'b where 'a: RenderBlock(math, effects = 'e), 'a: Format(block = 'b)",
        )],
    );
    assert_eq!(output(&src), "");
    let out = output(&format!("{src}\nsay (doc (html {{tag:0,}}))"));
    assert!(out.starts_with("init\n<math ") && out.contains("<msup>"));
}

#[test]
fn document_binding_shadows_only_after_its_definition() {
    let src = format!(
        r#"{}my x = "outer"
{DRAW}say x
...
\x;
\my x = "inner";
\my suffix s = x + s;
\suffix("!")"#,
        header()
    );
    assert_eq!(output(&src), "<p>outer</p><p>inner!</p>\nouter\n");
}

#[test]
fn amsmath_arrows_and_argument_punctuation_keep_their_math_roles() {
    let ml = output(r#"say ('$P iff Q implies R impliedby S$).mathml"#);
    for arrow in ["⟺", "⟹", "⟸"] {
        assert!(
            ml.contains(&format!(
                "<mo lspace='0.555556em' rspace='0.555556em'>{arrow}</mo>"
            )),
            "{ml}"
        );
    }
    let ml = output(r#"say ('$frac(a comma b,c) ","$).mathml"#);
    assert!(ml.contains("<mi>a</mi><mo>,</mo><mi>b</mi>"), "{ml}");
    assert!(ml.contains("<mtext>,</mtext>"), "{ml}");
    let ml = output(r#"say ('$a semicolon b ";"$).mathml"#);
    assert!(ml.contains("<mi>a</mi><mo>;</mo><mi>b</mi>"), "{ml}");
    assert!(ml.contains("<mtext>;</mtext>"), "{ml}");
}

#[test]
fn binary_operator_is_a_single_scriptable_row() {
    let ml = output(
        r#"say ('$A bin(triangle.t)_i B, f bin(negthin compose negthin) g, bin(x+y)$).mathml"#,
    );
    assert!(
        ml.contains("<msub><mrow class='bin'><mo>△</mo></mrow><mi>i</mi></msub>"),
        "{ml}"
    );
    let space = "<mspace width='-0.166667em'/>";
    assert!(
        ml.contains(&format!(
            "<mrow class='bin'>{space}<mo>∘</mo>{space}</mrow>"
        )),
        "{ml}"
    );
    assert!(
        ml.contains("<mrow class='bin'><mi>x</mi><mo>+</mo><mi>y</mi></mrow>"),
        "{ml}"
    );
    let lib = Prelude::standard().unwrap();
    for body in ["bin()", "bin(a,b)"] {
        let src = format!("say ('$ {body} $).mathml");
        assert!(lib.compile_script(src.into()).is_err(), "{body}");
    }
}

#[test]
fn a_binary_modulus_is_distinct_from_a_named_operator() {
    let ml = output(r#"say ('$x bmod n, a_(k bmod p), op("mod")n$).mathml"#);
    let binary = "<mo lspace='0.277778em' rspace='0.277778em'>mod</mo>";
    assert_eq!(ml.matches(binary).count(), 2, "{ml}");
    assert!(
        ml.contains("<mo form='prefix' movablelimits='false'>mod</mo>"),
        "{ml}"
    );
}

#[test]
fn dots_follow_the_next_operator_but_explicit_dots_keep_their_height() {
    let ml = output(r#"say ('$x + dots , n dots + z, dots times y, dots >= x, dots$).mathml"#);
    assert_eq!(ml.matches("<mo class='dots'>…</mo>").count(), 2, "{ml}");
    assert_eq!(ml.matches("<mo class='dots'>⋯</mo>").count(), 3, "{ml}");
    let ml = output(r#"say ('$x + dots.h + y, dots.h.c ,z$).mathml"#);
    assert!(
        ml.contains("<mo>…</mo>") && ml.contains("<mo>⋯</mo>"),
        "{ml}"
    );
}

#[test]
fn math_number_sign_and_text_number_sign_are_distinct() {
    let ml = output(r##"say ('$hash T "#"$).mathml"##);
    assert!(ml.contains("<mo>#</mo><mi>T</mi>"), "{ml}");
    assert!(ml.contains("<mtext>#</mtext>"), "{ml}");
}

#[test]
fn named_glyphs_and_ascii_shortcuts_match_their_printed_symbols() {
    let ascii = output(
        r#"say ('$ell^1 subset.eq bb(R) arrow.l.r.double.long alpha * bold(Gamma) bold(italic(X)) <= x <-> y <=> z perp harpoon.tr ast.op.o$).mathml"#,
    );
    let unicode = output(r#"say ('$ℓ^1 ⊆ bb(R) ⟺ α ∗ 𝜞 𝑿 ≤ x ↔ y ⇔ z ⊥ ↾ ⊛$).mathml"#);
    assert_eq!(ascii, unicode);
    assert_eq!(
        output(r#"say ('$𝑿in bb(R) 𝒗angle.l x angle.r$).mathml"#),
        output(r#"say ('$𝑿 ∈ bb(R) 𝒗 ⟨ x ⟩$).mathml"#)
    );
    let named = output(
        r#"say ('$mathcal(F) mathsf(S) mathbb(C) mathtt(a) bold(theta.alt) x<-1 "ell *" $).mathml"#,
    );
    let plain = output(r#"say ('$cal(F) sans(S) bb(C) mono(a) 𝝑 x < -1 "ell *"$).mathml"#);
    assert_eq!(named, plain);
    let effects = output(
        r#"my read s = { say s; '$x$ }
say ('$root(\read("index"),frac(1,\read("body")))$).mathml"#,
    );
    assert!(effects.starts_with("index\nbody\n"));
    assert!(effects.contains("<msqrt>") && effects.contains("<mfrac>"));
}

#[test]
fn perpendicular_and_bottom_share_the_glyph_but_not_the_atom_class() {
    let out = output(r#"say ('$A perp B bot top ⊥$).mathml"#);
    assert!(
        out.contains("<mi>A</mi><mo>⊥</mo><mi>B</mi><mi>⊥</mi><mo>⊤</mo><mo>⊥</mo>"),
        "{out}"
    );
}

#[test]
fn fixed_mid_is_a_relation_bar_at_each_delimiter_size() {
    let s = output(r#"say ('$big(mid) Big(mid) bigg(mid) Bigg(mid) Big(bar)$).mathml"#);
    for em in ["1.2", "1.8", "2.4", "3"] {
        assert!(
            s.contains(&format!("<mo minsize='{em}em' maxsize='{em}em'>∣</mo>")),
            "{s}"
        );
    }
    assert!(
        s.contains("<mo minsize='1.8em' maxsize='1.8em'>|</mo>"),
        "{s}"
    );
}

#[test]
fn math_marks_wrap_one_argument_and_keep_dot_and_explicit_calls() {
    let printed = output(
        r#"my hat n = { say n; '$x$ }
say ('$hat(\hat(1)) dot arrow(v) tilde(y) overline(x+y) underline(x)$).mathml"#,
    );
    assert!(printed.starts_with("1\n<mrow><mover accent='true'><mrow>"));
    for mark in ["\u{302}", "\u{303}", "\u{20d7}"] {
        assert!(printed.contains(&format!("<mo stretchy='false'>{mark}</mo></mover>")));
    }
    assert!(printed.contains("<mo>⋅</mo>"));
    assert!(printed.contains("<mo stretchy='true'>‾</mo></mover>"));
    assert!(printed.contains(
        "<munder accentunder='true'><mrow><mi>x</mi></mrow><mo stretchy='true'>_</mo></munder>"
    ));
}

#[test]
fn split_keeps_the_label_out_of_scope_and_visits_holes_once() {
    let src = r#"my ping s = { say s; '$x$ }
my m = '$$:step
\ping("A") &= 1 \
           &= \ping("B")
$$
say m.mathml"#;
    let out = output(src);
    assert!(out.starts_with("A\nB\n<mtable data-split='step' "), "{out}");
    assert_eq!(out.matches("<mtr>").count(), 2);
    assert!(output(&src.replace(":step", ":")).contains("<mtable data-split='' "));
}

#[test]
fn align_first_outer_relation_per_row_unless_explicit() {
    let source = r#"my ping s = { say s; '$x$ }
say ('$$:step
sum_(i=1)^n \ping("A") = a = b \
= \ping("B") \
f(x=1) != 0 \
a = b &+ c \
x_i \
a in RR \
b <= c \
a >= b \
x -> y \
x => y \
"=" \
a_=
$$).mathml"#;
    let marked = source
        .replace(" = a", " &= a")
        .replace("\n= ", "\n&= ")
        .replace(" != ", " &!= ")
        .replace(" in ", " &in ")
        .replace(" <= ", " &<= ")
        .replace(" >= ", " &>= ")
        .replace("x ->", "x &->")
        .replace("x =>", "x &=>");
    let result = output(source);
    assert_eq!(result, output(&marked));
    assert!(result.starts_with("A\nB\n"));
    assert_eq!(result.matches("text-align:left").count(), 9);
    assert!(!output("say ('$$:one\nx=1\n$$).mathml").contains("text-align:left"));
}

#[test]
fn comments_do_not_draw_split_paragraphs_or_introduce_holes() {
    let draw = |text: &str| output(&format!("{}{DRAW}...\n{text}", header()));
    let original = "前後\n次 // 注\n段\n\n末";
    let body = "前/* \\missing; /* 中 */ */後\n  // $未完\n次 // 注\n段\n /* */\n\n末\n// 最後";
    let expected = draw(&original.replace("// 注", ""));
    assert_eq!(draw(body), expected);
    assert_eq!(
        draw(&body.replace('\n', "\r\n")),
        draw(&original.replace("// 注", "").replace('\n', "\r\n"))
    );
    assert_eq!(
        draw("https://example.org/x"),
        "<p>https://example.org/x</p>\n"
    );
    assert_eq!(draw("前/* 注 */後"), draw("前後"));
    assert_eq!(
        output(r#"say ('$"//" + 1/* ignored */ /2$).mathml"#),
        output(r#"say ('$"//" + 1/2$).mathml"#)
    );
    assert_eq!(
        draw("$$\na /* & */ = 1 \\ // \\missing; $$\n = 2\n$$"),
        draw("$$\na &= 1 \\\n &= 2\n$$")
    );
}

#[test]
fn row_gaps_are_boundaries_in_grouped_formulas() {
    let out = output(
        "say ('$cases(a & x>0, rowgap(0.4em), gathered(c; rowgap(-1mm); d) & x<=0,)$).mathml",
    );
    assert_eq!(out.matches("<mtr").count(), 4, "{out}");
    assert_eq!(out.matches("data-rowgap='400 2'").count(), 1, "{out}");
    assert_eq!(out.matches("data-rowgap='-1000 1'").count(), 1, "{out}");
    assert_eq!(out.matches("<mtd>").count(), 6, "{out}");
    let lib = Prelude::standard().unwrap();
    for body in [
        "cases(rowgap(1),x,y)",
        "cases(x,y,rowgap(1))",
        "gathered(a; rowgap(2); rowgap(-1); b)",
        "gathered(a; rowgap(1ex); b)",
        "gathered(a; rowgap(36mm); b)",
        "aligned(x & =y; rowgap(0); & =z)",
        "split(x & =y; rowgap(11em); & =z)",
        "split(x & =y; rowgap(2pt))",
    ] {
        let src = format!("say ('$$ {body} $$).mathml");
        assert!(lib.compile_script(src.into()).is_err(), "{body}");
    }
}

#[test]
fn cases_and_matrices_keep_nested_cells_and_order() {
    let out = output(
        r#"my ping s = { say s; '$x$ }
say ('$cases(\ping("A") & "a  <&>", bmat(1,2;3,4) & \ping("B"), 0,)$).mathml"#,
    );
    assert!(out.starts_with("A\nB\n"), "{out}");
    assert!(out.contains("<mo>{</mo><mtable columnalign='left'>"));
    assert!(out.contains("<mtext>a  &lt;&amp;&gt;</mtext>"));
    assert!(out.contains("<mo>[</mo><mtable>"));
    assert!(out.contains("<mtd></mtd>"));
    assert_eq!(out.matches("<mtr>").count(), 5);
    let one = output("say ('$cases(1,2,)$).mathml");
    assert_eq!(one.matches("<mtd>").count(), 2);
    for (name, left, right) in [
        ("mat", "(", ")"),
        ("vmat", "|", "|"),
        ("Vmat", "‖", "‖"),
        ("Bmat", "{", "}"),
        ("matrix", "", ""),
    ] {
        let out = output(&format!("say ('${name}(1,2;3,4)$).mathml"));
        assert_eq!(out.matches("<mtd>").count(), 4);
        if left.is_empty() {
            assert!(!out.contains("<mo>"))
        } else {
            assert!(out.contains(&format!("<mo>{left}</mo><mtable>")));
            assert!(out.contains(&format!("</mtable><mo>{right}</mo>")));
        }
    }
}

#[test]
fn paired_small_matrices_retain_their_outer_spacing_class() {
    for (name, l, r) in [
        ("psmallmatrix", "(", ")"),
        ("bsmallmatrix", "[", "]"),
        ("Bsmallmatrix", "{", "}"),
        ("vsmallmatrix", "|", "|"),
        ("Vsmallmatrix", "‖", "‖"),
    ] {
        let out = output(&format!("say ('${name}(a,b; c,d)_x$).mathml"));
        assert!(out.contains(&format!("<mrow class='paired'><mrow><mo fence='true' stretchy='true'>{l}</mo><mtable data-smallmatrix='true'>")), "{out}");
        assert!(
            out.contains(&format!(
                "</mtable><mo fence='true' stretchy='true'>{r}</mo></mrow></mrow>"
            )),
            "{out}"
        );
        assert_eq!(out.matches("<mtd>").count(), 4);
    }
    let ordinary = output("say ('$lr((smallmatrix(a,b; c,d)))$).mathml");
    assert!(!ordinary.contains("class='paired'"), "{ordinary}");
}

#[test]
fn smallmatrix_keeps_local_rows_and_is_distinct_from_script_matrix() {
    let out = output("say ('$smallmatrix(a,b; c,d)$).mathml");
    assert!(out.contains("<mtable data-smallmatrix='true'>"), "{out}");
    assert_eq!(out.matches("<mtr>").count(), 2);
    assert_eq!(out.matches("<mtd>").count(), 4);
    assert!(!out.contains("<mo>"));

    let nested = output(
        "use std::mark::ams::math::*\nsay ('$x + bmat(smallmatrix(a,b; c,d),script(matrix(x,y)))$).mathml",
    );
    assert!(nested.contains("<mrow displaystyle='false' scriptlevel='1'>"));
    assert_eq!(
        nested.matches("<mtable data-smallmatrix='true'>").count(),
        1,
        "{nested}"
    );
    assert_eq!(nested.matches("<mtable>").count(), 2);
    assert_eq!(nested.matches("<mtd>").count(), 8);
}

#[test]
fn multline_is_one_explicit_group_and_does_not_align_relations() {
    let out = output("say ('$$:step\nmultline(a=b,=mat(1,2;3,4),=x)\n$$).mathml");
    assert!(out.starts_with("<mtable data-multline='step'"), "{out}");
    assert_eq!(out.matches("<mtd style=").count(), 3);
    assert!(!out.contains("text-align:left"));
    let lib = Prelude::standard().unwrap();
    for body in [
        "cases()",
        "cases(x,,y)",
        "cases(1&2&3)",
        "cases(&x)",
        "cases(1&)",
        "multline(x)",
        "multline(x,)",
        "multline(x&y,z)",
        r"multline(x \ y,z)",
        "x+multline(a,b)",
    ] {
        let src = format!("say ('$$:\n{body}\n$$).mathml");
        assert!(lib.compile_script(src.into()).is_err(), "{body}");
    }
    for src in [
        "say ('$multline(x,y)$).mathml",
        "say ('$$multline(x,y)$$).mathml",
    ] {
        assert!(lib.compile_script(src.into()).is_err(), "{src}");
    }
}

#[test]
fn named_brace_notes_and_arrow_labels_keep_lexical_order() {
    let printed = output(
        r#"my ping s = { say s; '$x$ }
say ('$underbrace(\ping("base"), text=\ping("note")) xrightarrow(\ping("top"),\ping("bottom")) overbrace(y)$).mathml
say ('$xleftarrow(f) arrow(v)$).mathml"#,
    );
    assert!(
        printed.starts_with("base\nnote\ntop\nbottom\n"),
        "{printed}"
    );
    for ch in ["⏟", "⏞", "→", "←", "\u{20d7}"] {
        assert_eq!(printed.matches(ch).count(), 1);
    }
    let lib = Prelude::standard().unwrap();
    for body in [
        "underbrace()",
        "overbrace(a,x)",
        "underbrace(a,text=)",
        "overbrace(x,label=y)",
        "xrightarrow()",
        "xleftarrow(x,y,z)",
        "op(x)",
        r#"limits("")"#,
    ] {
        assert!(
            lib.compile_script(format!("say ('$ {body}$).mathml").into())
                .is_err(),
            "{body}"
        );
    }
}

#[test]
fn variant_limits_accept_movable_scripts_without_text_arguments() {
    for name in ["varprojlim", "varinjlim", "varlimsup", "varliminf"] {
        let ml = output(&format!("say ('$ {name}_i^n X $).mathml"));
        assert!(
            ml.contains(&format!(
                "<munderover><mo form='prefix' movablelimits='true' class='{name}'>lim</mo>"
            )),
            "{ml}"
        );
        assert!(
            ml.contains("<mi>i</mi><mi>n</mi></munderover><mi>X</mi>"),
            "{ml}"
        );
    }
}

#[test]
fn operator_names_are_escaped_and_limits_are_movable() {
    let printed = output(r#"say ('$op("r<&>")_n limits("arg min")_(x>0)^n$).mathml"#);
    assert!(printed.contains("<msub><mo form='prefix' movablelimits='false'>r&lt;&amp;&gt;</mo>"));
    assert!(printed.contains("<munderover><mo form='prefix' movablelimits='true'>arg min</mo>"));
}

#[test]
fn subequations_preserve_automatic_relation_alignment() {
    let src = "say ('$$::system\nx xrightarrow(f) y \\\na &= b\n$$).mathml";
    let s = output(src);
    assert!(s.starts_with("<mtable data-branches='system' "));
    assert_eq!(s.matches("text-align:left").count(), 2);
    assert!(output(&src.replace("::system", "::")).starts_with("<mtable data-branches='' "));
    let lib = Prelude::standard().unwrap();
    assert!(
        lib.compile_script("say ('$$::group\nmultline(a,b)\n$$).mathml".into())
            .is_err()
    );
}

#[test]
fn gathered_equations_center_each_row_without_splitting_relations() {
    for (start, attr) in [
        ("", "<mtable columnspacing="),
        (":step\n", "<mtable data-split='step'"),
        ("::step\n", "<mtable data-branches='step'"),
    ] {
        let out = output(&format!(
            "say ('$${start}gather(a=b,x+y=mat(1,2;3,4))$$).mathml"
        ));
        assert!(out.starts_with(attr), "{out}");
        assert_eq!(out.matches("text-align:center").count(), 2);
        assert!(!out.contains("text-align:left"));
        assert_eq!(out.matches("<mo>=</mo>").count(), 2);
    }
    let lib = Prelude::standard().unwrap();
    for body in [
        "gather()",
        "gather(x,,y)",
        "gather(a&b,y)",
        r"gather(a \ b,y)",
        "x+gather(a,b)",
    ] {
        let src = format!("say ('$${body}$$).mathml");
        assert!(lib.compile_script(src.into()).is_err(), "{body}");
    }
    assert!(
        lib.compile_script("say ('$gather(a,b)$).mathml".into())
            .is_err()
    );
}

#[test]
fn interval_fences_survive_scripts_fractions_and_application() {
    let out = output(
        r#"my ident x = x
say ('$frac([a,b), (c,d])$).mathml
say ('$x_[a,b)/[c,d]$).mathml
say ('$ident((c,d])$).mathml
say ('$lr(bracket.l a,b paren.r)$).mathml
say ('$lr(paren.l c,d bracket.r)$).mathml"#,
    );
    let left = "<mrow><mo>[</mo><mrow><mi>a</mi><mo>,</mo><mi>b</mi></mrow><mo>)</mo></mrow>";
    let right = "<mrow><mo>(</mo><mrow><mi>c</mi><mo>,</mo><mi>d</mi></mrow><mo>]</mo></mrow>";
    let lines = out.lines().collect::<Vec<_>>();
    assert!(lines[0].contains(left) && lines[0].contains(right), "{out}");
    assert!(
        lines[1].contains(left) && lines[1].contains("<mo>]</mo>"),
        "{out}"
    );
    assert!(lines[2].contains(right), "{out}");
    assert!(lines[3].contains("<mo>[</mo>") && lines[3].contains("<mo>)</mo>"));
    assert!(lines[4].contains("<mo>(</mo>") && lines[4].contains("<mo>]</mo>"));
}

#[test]
fn fixed_spaces_and_left_aligned_stack_keep_their_role_in_sets() {
    let spaces = output("say ('$x med y thick z negthin a$).mathml");
    for em in ["0.222222", "0.277778", "-0.166667"] {
        assert!(
            spaces.contains(&format!("<mspace width='{em}em'/>")),
            "{spaces}"
        );
    }
    let out = output(
        r#"say ('$lr(brace.l x mid stack(x mapsto x slash 2,; x in RR) brace.r) quad a/b wide y$).mathml"#,
    );
    assert!(
        out.contains("<mo fence='true' stretchy='true'>{</mo><mrow><mi>x</mi><mo>∣</mo>"),
        "{out}"
    );
    assert!(out.contains("<mtable columnalign='left'>"));
    assert_eq!(out.matches("<mtr><mtd>").count(), 2);
    assert!(out.contains("<mo>↦</mo><mi>x</mi><mo>/</mo><mn>2</mn><mo>,</mo>"));
    assert!(out.contains("<mo fence='true' stretchy='true'>}</mo>"));
    assert!(out.contains("<mspace width='1em'/><mfrac>"));
    assert!(out.contains("</mfrac><mspace width='2em'/>"));
    let out = output(r#"say ('$gathered(a,b; c,d)$).mathml"#);
    assert!(out.contains("<mtable columnalign='center'>"), "{out}");
    assert_eq!(out.matches("<mtr><mtd>").count(), 2);
    assert_eq!(out.matches("<mtd>").count(), 2);
    assert_eq!(out.matches("<mo>,</mo>").count(), 2);
    let lib = Prelude::standard().unwrap();
    for body in [
        "stack()",
        "stack(x;;y)",
        "stack(a&b;c)",
        "gathered()",
        "gathered(a;b;)",
        "gathered(a&b;c)",
        "frac[a,b]",
        "frac(a,b]",
        "frac (a,b]",
    ] {
        let src = format!("say ('${body}$).mathml");
        assert!(lib.compile_script(src.into()).is_err(), "{body}");
    }
}

#[test]
fn split_owns_one_display_and_keeps_alignment_cells_separate() {
    let out = output("say ('$$:system\nsplit(x+y; & =z; u & =v)\n$$).mathml");
    assert_eq!(out.matches("data-split='system'").count(), 1, "{out}");
    assert_eq!(out.matches("data-ams-split='true'").count(), 1, "{out}");
    assert_eq!(out.matches("<mtd>").count(), 6, "{out}");
    assert_eq!(out.matches("<mtd></mtd>").count(), 2, "{out}");
    let lib = Prelude::standard().unwrap();
    for body in [
        "$split(a & =b; & =c)$",
        "$$ split() $$",
        "$$ split(a & =b;) $$",
        "$$ split(a & =b & =c) $$",
        "$$ split(a &; & =b) $$",
        "$$ a=split(x & =b) $$",
        "$$ split(x & =b)+a $$",
        "$$ frac(split(x & =b),z) $$",
        "$$:g\nsplit(a & =b) & x\n$$",
        "$$::g\nsplit(a & =b)\n$$",
    ] {
        let src = format!("say ('{body}).mathml");
        assert!(lib.compile_script(src.into()).is_err(), "{body}");
    }
}

#[test]
fn upright_words_keep_their_face_and_are_not_operators() {
    let xml = output(r#"say ('$upright(Sep) upright(F)_x upright(sin) "Sep" op("Sep")$).mathml"#);
    for word in ["Sep", "F", "sin"] {
        assert!(
            xml.contains(&format!("<mi mathvariant='normal'>{word}</mi>")),
            "{xml}"
        );
    }
    assert!(
        xml.contains("<mtext>Sep</mtext>") && xml.contains(">Sep</mo>"),
        "{xml}"
    );
}

#[test]
fn sans_styles_an_expression_without_replacing_an_explicit_alphabet() {
    let out = output(r#"say ('$sans(x_i+y+frac(A,2)+cal(P)+bb(R)+op("Cov")) z$).mathml"#);
    assert!(
        out.contains("<mrow class='sans'><msub><mi>𝗑</mi><mi>𝗂</mi></msub><mo>+</mo><mi>𝗒</mi>"),
        "{out}"
    );
    assert!(
        out.contains("<mfrac><mrow><mi>𝖠</mi></mrow><mrow><mi>𝟤</mi></mrow></mfrac>"),
        "{out}"
    );
    assert!(out.contains("<mi>𝒫</mi><mo>+</mo><mi>ℝ</mi>"), "{out}");
    assert!(out.contains(">Cov</mo></mrow><mi>z</mi>"), "{out}");
    assert_eq!(
        output(r#"say ('$mathsf(x_i+y)$).mathml"#),
        output(r#"say ('$sans(x_i+y)$).mathml"#)
    );
    assert!(
        output(r#"say ('$sans(Cov) sans(in)$).mathml"#)
            .contains("<mi>𝖢</mi><mi>𝗈</mi><mi>𝗏</mi></mrow><mrow><mi>𝗂</mi><mi>𝗇</mi>")
    );
    let log = output(
        r#"my read s = { say s; '$cal(P)$ }
say ('$sans(\read("first")+x^\read("second"))$).mathml"#,
    );
    assert!(
        log.starts_with("first\nsecond\n") && log.matches("<mi>𝒫</mi>").count() == 2,
        "{log}"
    );
}

#[test]
fn script_alphabet_spacing_and_accent_widths_are_distinct() {
    let out = output(
        r#"say ('$𝒜 thin scr(A) frak(g) bold(x) bold(2)$).mathml
say ('$hat(x) widehat(x+y) tilde(x) widetilde(x+y) bar(x)$).mathml"#,
    );
    for value in [
        "<mi>𝒜</mi><mspace width='0.166667em'/><mi mathvariant='script'>A</mi>",
        "<mi>𝔤</mi><mi>𝐱</mi><mi>𝟐</mi>",
        "<mo stretchy='false'>\u{302}</mo>",
        "<mo class='wide' stretchy='true'>\u{302}</mo>",
        "<mo stretchy='false'>\u{303}</mo>",
        "<mo class='wide' stretchy='true'>\u{303}</mo>",
        "<mo stretchy='false'>\u{304}</mo>",
    ] {
        assert!(out.contains(value), "{value} missing from {out}");
    }
    let lib = Prelude::standard().unwrap();
    for body in ["scr(a)", "frak(1)", "bold(x+y)", "bar()", "widehat()"] {
        let src = format!("say ('${body}$).mathml");
        assert!(lib.compile_script(src.into()).is_err(), "{body}");
    }
}

#[test]
fn definition_relations_are_adjacent_in_math_only_and_keep_the_display_label() {
    let src = r#"say ('$$:step
x := y \
z =: w
$$).mathml"#;
    let marked = src.replace(":=", "&≔").replace("=:", "&≕");
    let rendered = output(src);
    assert_eq!(rendered, output(&marked));
    assert!(rendered.contains("<mo>≔</mo>") && rendered.contains("<mo>≕</mo>"));
    let separate = output("say ('$x: =y= :z$).mathml");
    assert!(separate.contains("<mo>:</mo><mo>=</mo>"));
    assert!(separate.contains("<mo>=</mo><mo>:</mo>"));
}

#[test]
fn named_partial_math_function_keeps_the_nominal_result_and_string_constraint() {
    let src = r#"use std::mark::ams::math::{*, highlight, inner}
my focus = highlight {pad:2500, heavy:true, display:true}
say ('$focus(inner(x_i,y))$).mathml"#;
    let html = output(src);
    assert!(
        html.contains("<mpadded data-yu='2500 0 0 0 255 246 198 1'>"),
        "{html}"
    );
    assert!(
        html.contains("displaystyle='true'")
            && html.contains("<mo>⟨</mo>")
            && html.contains("<msub>")
    );
}
