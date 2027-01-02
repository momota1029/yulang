use super::*;

fn simple(tex: &str) -> Result<String, String> {
    translate(tex, false, &mut |_| Ok(None)).map(|t| t.text)
}

#[test]
fn roman_letters_preserve_their_math_alphabet() {
    assert_eq!(simple(r"\mathrm{Sep}").unwrap(), "upright(Sep)");
    assert_eq!(simple(r"\mathrm F").unwrap(), "upright(F)");
    assert_eq!(simple(r"\mathrm{sin2}").unwrap(), "upright(sin2)");
    assert_eq!(simple(r"\operatorname{Sep}").unwrap(), r#"op("Sep")"#);
    assert!(simple(r"\mathrm{}").is_err());
}

#[test]
fn evaluation_bar_preserves_the_left_boundary_and_scripts() {
    for close in ["|", r"\rvert", r"\vert"] {
        let tex = format!(r"a+\left. \frac{{d}}{{dt}}f(t)\right {close}_{{t=0}}");
        assert_eq!(simple(&tex).unwrap(), "a+lr(frac(d,d t)f(t) |)_(t=0)");
    }
    assert_eq!(
        simple(r"\left.\left|x\right|+\left.y\right|_a\right|_b^c").unwrap(),
        "lr(lr(| x |)+lr(y |)_a |)_b^c"
    );
    assert_eq!(simple("x|_0").unwrap(), "x|_0");
    assert!(simple(r"\left.x\right)").is_err());
    assert!(simple(r"\left.x|_0").is_err());
}

#[test]
fn uncertain_equality_keeps_its_annotation() {
    assert_eq!(simple(r"\overset{?}{=}").unwrap(), r#"overset("?",=)"#);
}

#[test]
fn scripted_extrema_preserve_the_authors_choice_of_delimiters() {
    for (tex, yu) in [
        (
            r"\{x\mid\inf_{i} a_i<x\}",
            r#"fixed(brace.l x mid limits("inf")_(i)a_i<x brace.r)"#,
        ),
        (
            r"\left\{x\mid\inf_{i} a_i<x\right\}",
            r#"lr(brace.l x mid limits("inf")_(i)a_i<x brace.r)"#,
        ),
        (
            r"\max\{\sup _{i} a_i,b\}+(y)",
            r#"limits("max")fixed(brace.l limits("sup")_(i)a_i,b brace.r)+(y)"#,
        ),
        (
            r"\{\min(a,b)\}",
            r#"fixed(brace.l limits("min")(a,b) brace.r)"#,
        ),
    ] {
        assert_eq!(simple(tex).unwrap(), yu, "{tex}");
    }
}

#[test]
fn short_braces_keep_their_math_class_and_nested_macro_ranges() {
    for (tex, yu) in [
        (r"\{x\}", "fixed(brace.l x brace.r)"),
        (r"\left\{x\right\}", "lr(brace.l x brace.r)"),
        (r"\lbrace x\rbrace_i", "fixed(brace.l x brace.r)_i"),
        (
            r"\max\left\lbrace\{x\rbrace\middle|y\right\}",
            r#"limits("max")lr(brace.l fixed(brace.l x brace.r) middle(bar) y brace.r)"#,
        ),
    ] {
        assert_eq!(simple(tex).unwrap(), yu, "{tex}");
    }
    let tex = r"f\{\A,\left\{\A\right\}\}";
    let out = translate(tex, false, &mut |s| Ok((s == "A").then_some(Target::Value))).unwrap();
    assert_eq!(out.uses.len(), 2);
    for site in out.uses {
        assert_eq!(&tex[site.start..site.end], r"\A");
        assert_eq!(&out.text[site.yu_start..site.yu_end], "A");
    }
}

#[test]
fn plain_tex_fences_around_large_operators_keep_their_size() {
    for op in [
        "sum",
        "prod",
        "coprod",
        "bigwedge",
        "bigvee",
        "bigcap",
        "bigcup",
        "bigodot",
        "bigoplus",
        "bigotimes",
        "biguplus",
        "bigsqcup",
    ] {
        let body = format!(r"\{op}_i X_i");
        let yu = simple(&body).unwrap();
        assert_eq!(
            simple(&format!("({body})")).unwrap(),
            format!("fixed(({yu}))")
        );
        assert_eq!(
            simple(&format!(r"\left({body}\right)")).unwrap(),
            format!("({yu})")
        );
    }
    let body = r"\widehat\bigoplus_{s\geq2}E_s";
    let yu = simple(body).unwrap();
    assert_eq!(
        simple(&format!("({body})(x)")).unwrap(),
        format!("fixed(({yu}))(x)")
    );
    assert_eq!(simple(r"(a\oplus b)").unwrap(), "(a⊕b)");
}

#[test]
fn tall_content_and_attached_scripts_distinguish_ordinary_and_scalable_pairs() {
    for (tex, yu) in [
        (r"f(x)", "f(x)"),
        (r"f(\frac{1}{x})", "f fixed((frac(1,x)))"),
        (r"f\left(\frac{1}{x}\right)", "f lr((frac(1,x)))"),
        (r"m_s\left(x\right)", "m_s lr((x))"),
        (r"m_s(x)", "m_s(x)"),
        (r"m_{i+1}\left(x\right)", "m_(i+1)lr((x))"),
        (r"x+\left(y\right)", "x+(y)"),
        (r"(\binom{n}{k})", "fixed((binom(n,k)))"),
        (r"\left(\binom{n}{k}\right)", "(binom(n,k))"),
        (r"[\dbinom{n}{k}]", "fixed([dbinom(n,k)])"),
        (r"(\tbinom{a}{b})", "fixed((tbinom(a,b)))"),
        (r"({n\choose k})", "fixed((binom(n,k)))"),
        (r"({n\brack k})", "fixed((brack(n,k)))"),
        (r"\{\underline{d}\}", "fixed(brace.l underline(d) brace.r)"),
        (
            r"\left\{\underline{d}\right\}",
            "lr(brace.l underline(d) brace.r)",
        ),
        (r"(\underbrace{x}_{y})", "fixed((underbrace(x,text=y)))"),
        (r"(\overbrace{x}^{y})", "fixed((overbrace(x,text=y)))"),
        (r"[\overset{a}{b}]", "fixed([overset(a,b)])"),
        (r"[\underset{a}{b}]", "fixed([underset(a,b)])"),
        (r"(\boxed{x})", "fixed((boxed(x)))"),
        (r"(\cancel{x})", "fixed((cancel(x)))"),
        (r"(\int x)^2", "fixed((integral x))^2"),
        (r"\left(\int x\right)^2", "lr((integral x))^2"),
        (r"\left(x\right)^{1/2}", "lr((x))^(1 slash 2)"),
        (r"f\left(x\right)_i", "f lr((x))_i"),
        (r"\left[x\right]^2", "lr([x])^2"),
        (r"\left[x\right]'", "lr([x])^′"),
        (r"\left[x\right]²", "lr([x])^2"),
        (r"[x]^2", "[x]^2"),
        (r"s^a\left[\frac{x}{y}\right]^b", "s^a lr([frac(x,y)])^b"),
        (
            r"\left((a_i^{\mathbb K})(b_j^{\mathbb K})\right)",
            "lr(((a_i^(bb(K)))(b_j^(bb(K)))))",
        ),
        (
            r"((a_i^{\mathbb K})(b_j^{\mathbb K}))",
            "fixed(((a_i^(bb(K)))(b_j^(bb(K)))))",
        ),
        (r"(x)^2", "(x)^2"),
        (r"\int(f(x))", "integral (f(x))"),
        (r"[\sqrt{x},y)", "fixed([sqrt(x),y))"),
        (r"\|\frac12\|", "fixed(|| frac(1,2) ||)"),
        (r"\|\cdot\|_p", "|| ⋅ ||_p"),
        (r"N=\Vert\cdot\Vert", "N=|| ⋅ ||"),
        (r"|\cdot|", "|⋅|"),
        (r"\lVert\cdot\rVert_p", "fixed(|| ⋅ ||)_p"),
        (r"\lvert\cdot\rvert", "abs(⋅)"),
        (r"\lvert\frac12\rvert", "fixed(| frac(1,2) |)"),
    ] {
        assert_eq!(simple(tex).unwrap(), yu, "{tex}");
    }
    let t = translate(r"a(\frac{\A}{x})+\A", false, &mut |s| {
        Ok((s == "A").then_some(Target::Value))
    })
    .unwrap();
    assert_eq!(t.uses.len(), 2);
    for u in t.uses {
        assert_eq!(&t.text[u.yu_start..u.yu_end], "A");
    }
}

#[test]
fn a_value_macro_is_an_operand_before_explicit_parentheses() {
    for (tex, target) in [
        (r"\eps\left(x\right)", r"\eps;lr((x))"),
        (r"\eps(x)", r"\eps;(x)"),
        (r"\eps;\left(x\right)", r"\eps;;(x)"),
    ] {
        let result = translate(tex, false, &mut |s| {
            Ok((s == "eps").then_some(Target::Value))
        })
        .unwrap();
        assert_eq!(result.text, target, "{tex}");
    }
}

#[test]
fn ordinary_fences_count_powers_in_constants_without_expanding_their_uses() {
    let mut macros = super::super::macros::Catalog::read(
        r"\newcommand{\Wing}{z^k}
\newcommand{\AliasWing}{\Wing}
\newcommand{\Slope}{w^{-1}}",
    );
    for (tex, expected) in [
        (r"(x^{-1}\Wing)^2", r"fixed((x^(-1)\Wing;))^2"),
        (r"f(x^{-1}\AliasWing)", r"f fixed((x^(-1)\AliasWing;))"),
        (r"(x^2+\Slope)", r"fixed((x^2+\Slope;))"),
        (r"(\Wing+\Slope)", r"fixed((\Wing;+\Slope;))"),
        (r"(x^2+\Wing)", r"(x^2+\Wing;)"),
        (r"\Wing+(x^{-1})", r"\Wing;+(x^(-1))"),
        (r"\left(x^{-1}\Wing\right)^2", r"lr((x^(-1)\Wing;))^2"),
        (r"\left[x^{-1}\Wing\right]", r"lr([x^(-1)\Wing;])"),
    ] {
        let result = macros.translate(tex, &super::super::Labels::new()).unwrap();
        assert_eq!(result.text, expected, "{tex}");
        assert_eq!(result.uses.len(), expected.matches('\\').count(), "{tex}");
        for site in result.uses {
            assert_eq!(&tex[site.start + 1..site.end], site.name, "{tex}");
            assert_eq!(&expected[site.yu_start..site.yu_end], site.name, "{tex}");
        }
    }
}

#[test]
fn only_stretchy_descendants_force_plain_fences_to_stay_fixed() {
    let mut macros = super::super::macros::Catalog::read(
        r"\newcommand{\set}[1]{\left\{#1\right\}}
\newcommand{\Alias}[1]{\set{#1}}
\newcommand{\Point}{\Alias{i}}
\newcommand{\Plain}[1]{\{#1\}}
\newcommand{\abs}[1]{\left|#1\right|}",
    );
    for (tex, expected) in [
        (r"(\left\{x\right\})", "fixed((lr(brace.l x brace.r)))"),
        (r"[\set{x}]", "fixed([set(x)])"),
        (r"(\Alias{i})", "fixed((Alias(i)))"),
        (r"(\Point)", r"fixed((\Point;))"),
        (r"(\abs{x})", "fixed((lr(| x |)))"),
        (r"(\left\|x\right\|)", "fixed((lr(|| x ||)))"),
        (r"(\{x\})", "(fixed(brace.l x brace.r))"),
        (r"(\Plain{x})", "(Plain(x))"),
        (r"\set{x}+f(y)", "set(x)+f(y)"),
        (r"f\left(\set{i}\right)", "f lr((set(i)))"),
    ] {
        let out = macros.translate(tex, &super::super::Labels::new()).unwrap();
        assert_eq!(out.text, expected, "{tex}");
        for site in out.uses {
            assert_eq!(&tex[site.start + 1..site.end], site.name, "{tex}");
            let name = if site.name == "abs" { "lr" } else { &site.name };
            assert_eq!(&out.text[site.yu_start..site.yu_end], name, "{tex}");
        }
    }
}

#[test]
fn a_group_around_literal_parentheses_keeps_their_size_and_spacing() {
    for (tex, yu) in [
        (r"{(x)}y", "fixed((x))y"),
        (r"{[x]}y", "fixed([x])y"),
        (r"f{[x]}g", "f fixed([x])g"),
        (r"{(x)}^{1/2}", "lr((x))^(1 slash 2)"),
        (r"{(x)} _i", "lr((x))_i"),
        (r"{(x)}²", "lr((x))^2"),
        (r"\sin{(x)}", r#"op("sin")lr((x))"#),
        (r"f{ (x,y) }g", "f fixed((x,y))g"),
        (r"{(x)(y)}z", "lr((x)(y))z"),
        (r"{(x)\over y}", "frac((x),y)"),
        (r"{\left(x\right)}y", "lr((x))y"),
        (r"{(\frac12)}y", "lr(fixed((frac(1,2))))y"),
    ] {
        assert_eq!(simple(tex).unwrap(), yu, "{tex}");
    }
    let t = translate(r"{(\A)}{\A}", false, &mut |s| {
        Ok((s == "A").then_some(Target::Value))
    })
    .unwrap();
    assert_eq!(t.text, r"fixed((\A;))lr(\A;)");
    assert_eq!(t.uses.len(), 2);
    for u in t.uses {
        assert_eq!(&t.text[u.yu_start..u.yu_end], "A");
    }
}

#[test]
fn infix_fraction_moves_the_whole_group_and_each_macro_range() {
    for (tex, yu) in [
        (r"1+x\over 1-y", "frac(1+x,1-y)"),
        (r"{1\over2}+z", "frac(1,2)+z"),
        (r"x^{a\over b}", "x^(frac(a,b))"),
        (r"\frac{a\over b}{c}", "frac(frac(a,b),c)"),
        (r"{n\choose k}", "binom(n,k)"),
        (r"x{\overline a\over b}", "x frac(overline(a),b)"),
    ] {
        assert_eq!(simple(tex).unwrap(), yu, "{tex}");
    }
    for bad in [
        r"\over y",
        r"x\over",
        r"a\over b\over c",
        r"x\choose y\over z",
    ] {
        assert!(simple(bad).is_err(), "{bad}");
    }
    let s = r"\A+{λ{\A\over\A}\over\A}";
    let t = translate(s, false, &mut |name| {
        Ok((name == "A").then_some(Target::Value))
    })
    .unwrap();
    assert_eq!(t.text, r"\A;+frac(λ frac(\A;,\A;),\A;)");
    assert_eq!(t.uses.len(), 4);
    for u in t.uses {
        assert_eq!(&s[u.start..u.end], r"\A");
        assert_eq!(&t.text[u.yu_start..u.yu_end], "A");
    }
}

#[test]
fn double_bars_letters_and_arrow_labels_keep_their_roles() {
    for (tex, yu) in [
        (r"D(P\|Q)+\|x\|", "D(P‖Q)+|| x ||"),
        (r"\sum_i\|x_i\|", "sum_i || x_i ||"),
        (r"\|x\|\|y\|", "|| x || || y ||"),
        (r"\|x,y\|", "fixed(|| x,y ||)"),
        (r"\sum_a\|U_{n,a}\|_2", "sum_a || U_(n,a) ||_2"),
        (r"\sum_a\Vert U_{n,a}\Vert_2", "sum_a || U_(n,a) ||_2"),
        (r"D(P\Vert Q)+\Vert y\Vert", "D(P‖Q)+|| y ||"),
        (r"D(s_*\|\pi)", "D(s_∗‖π)"),
        (r"D(P_i\|Q_j)+D(P\|\gamma)", "D(P_i‖Q_j)+D(P‖γ)"),
        (r"a\|f(x)\|^2", "a || f(x) ||^2"),
        (r"\xrightarrow P0", "xrightarrow(P)0"),
        (r"Q\xrightarrow[i]\mu P", "Q xrightarrow(μ,i)P"),
        (r"Q\xrightarrow[i]{}P", r#"Q xrightarrow("",i)P"#),
        (r"Q\xleftarrow[j] { }P", r#"Q xleftarrow("",j)P"#),
        (r"\Bbbk\gets A\rightrightarrows B", "bb(k)←A⇉B"),
        (r"x\not\Rightarrow y", "x⇏y"),
        ("L²+λ₀−α²³≤∞", "L^2+λ_0-α^23≤∞"),
    ] {
        assert_eq!(simple(tex).unwrap(), yu, "{tex}");
    }
    for tex in [r"\|a", r"\xrightarrow", r"x\not\unknown y", "x²^3"] {
        assert!(simple(tex).is_err(), "{tex}");
    }
}

#[test]
fn negated_long_arrows_keep_length_direction_and_stroke() {
    for (tex, yu) in [
        (r"x\not\longrightarrow y", "x arrow.r.long.not y"),
        (r"x\not \longleftarrow y", "x arrow.l.long.not y"),
        (r"x\not\longleftrightarrow y", "x arrow.l.r.long.not y"),
        (r"x\not\Longrightarrow y", "x arrow.r.double.long.not y"),
        (r"x\not\Longleftarrow y", "x arrow.l.double.long.not y"),
        (
            r"f(x)\not \Longleftrightarrow y",
            "f(x) arrow.l.r.double.long.not y",
        ),
        (r"x\longrightarrow y", "x⟶y"),
        (r"x\not\Rightarrow y", "x⇏y"),
        (r"x\not\in A", "x∉A"),
        (r"x\not=y", "x≠y"),
    ] {
        assert_eq!(simple(tex).as_deref(), Ok(yu), "{tex}");
    }
    assert!(simple(r"x\not\longrightarrowtail y").is_err());
    let mut lookup = |name: &str| Ok((name == "longrightarrow").then_some(Target::Value));
    assert!(translate(r"x\not\longrightarrow y", false, &mut lookup).is_err());
}

#[test]
fn horizontal_space_keeps_explicit_units_and_is_independent_of_row_gap() {
    for (tex, yu) in [
        (
            r"\begin{aligned}x&=a\\[2pt]&\hspace{38mm}\le b\end{aligned}",
            "aligned(x & =a; rowgap(2); & hspace(38mm) ≤b)",
        ),
        (r"x\hspace {-.5em}y", "x hspace(-0.5em) y"),
        (r"f(x)\hspace{2pt}y", "f(x) hspace(2pt) y"),
        (r"\hspace{350mm}a", "hspace(350mm) a"),
        (r"\hspace{-1000pt}a", "hspace(-1000pt) a"),
        (r"\hspace{100em}a", "hspace(100em) a"),
    ] {
        assert_eq!(simple(tex).as_deref(), Ok(yu), "{tex}");
    }
    for tex in [
        r"\hspace*{1pt}x",
        r"\hspace{38}x",
        r"\hspace{\linewidth}x",
        r"\hspace{2pt plus 1pt}x",
        r"\hspace{350.001mm}x",
        r"\hspace{-1000.001pt}x",
        r"\hspace{100.001em}x",
        r"\begin{aligned}x&=a\\[38mm]&=b\end{aligned}",
    ] {
        assert!(simple(tex).is_err(), "{tex}");
    }
}

#[test]
fn translates_math_tokens_without_accidental_names() {
    for (tex, yu) in [
        (r"\arg;", r#"op("arg");"#),
        (r"\frac12=\sqrt{x}", "frac(1,2)=sqrt(x)"),
        ("{x+y}^{i+1}", "lr(x+y)^(i+1)"),
        (r"\mathcal{TB}", "cal(TB)"),
        ("x'_i+y_1z_2", "x^′_i+y_1 z_2"),
        ("x:=y=:z: =w= :v", "x:=y=:z: =w= :v"),
        ("x<=y->z!=>w||x", "x< =y- >z! = >w| |x"),
        (r"\frac{a,b}{c}", "frac(a comma b,c)"),
        (
            r"P\iff Q\implies R\impliedby S",
            "P iff Q implies R impliedby S",
        ),
        (
            r"P\Longleftrightarrow Q\Longrightarrow R\Longleftarrow S",
            "P⟺Q⟹R⟸S",
        ),
        (r"\frac{(a,b)}{x_{i,j}}", "frac((a,b),x_(i,j))"),
        (r"\frac{\frac{x}{y}}{z}", "frac(frac(x,y),z)"),
        (
            r"\left(\overline{x}_{i+1}^{n}\right)",
            "(overline(x)_(i+1)^(n))",
        ),
        (r"\mathcal{L}\colon A\to\mathbb R", "cal(L) colon A→bb(R)"),
        (r"f:X\to Y", "f:X→Y"),
        (r"f\colon X\to Y", "f colon X→Y"),
        (r"X\perp Y", "X perp Y"),
        (r"\emptyset\ne\varnothing", "∅≠emptyset.alt"),
        (r"\varprojlim_i X", "varprojlim_i X"),
        (r"\varinjlim_n X", "varinjlim_n X"),
        (r"\varlimsup_i X", "varlimsup_i X"),
        (r"\varliminf_n X", "varliminf_n X"),
        (r"x_{\varnothing}", "x_(emptyset.alt)"),
        (r"a\bot b", "a bot b"),
        (r"\bot\perp\top", "bot perp⊤"),
        (r"f\colon(X,d)\to Y", "f colon (X,d)→Y"),
        (
            r"\sup_{i\in I}\operatorname{op}_1",
            r#"limits("sup")_(i∈I)op("op")_1"#,
        ),
        (r"in\mu\varphi x\circ y\coloneqq\infty", "i n μ φ x∘y:=∞"),
        (r"a\eqqcolon b: =c= :d", "a=:b: =c= :d"),
        (r"\{x\mid x\in A\}", "fixed(brace.l x mid x∈A brace.r)"),
        ("a/b", "a slash b"),
        (
            r"a/(b+c)\quad(x\mapsto x)\qquad y",
            "a slash (b+c)quad (x mapsto x)wide y",
        ),
        (r"\frac{[0,1)}{(a,b]}", "frac([0,1),(a,b])"),
        (r"\left[0,\infty\right)", "[0,∞)"),
        (r"\substack{a\\b}", "substack(a; b)"),
        (r"\begin{array}{c}a\\b\end{array}", r#"array("c"; a; b)"#),
        (
            r"\begin{array}{cc}a&b;\\c&d\end{array}",
            r#"array("cc"; a & b semicolon; c & d)"#,
        ),
        (r"\substack{a;b\\c}", "substack(a semicolon b; c)"),
        (r"\substack{a;b}", "substack(a semicolon b)"),
        (r"\begin{array}{l}x;y\end{array}", "stack(x semicolon y)"),
        (
            r"\begin{gathered}x;y\\z\end{gathered}",
            "gathered(x semicolon y; z)",
        ),
        (
            r"\begin{bmatrix}a;b&c\\d&e\end{bmatrix}",
            "bmat(a semicolon b,c; d,e)",
        ),
        (
            r"\begin{array}{@{}lcc@{}}a&b&c\\[-1mm]u&\multicolumn{2}{c}{v+w}\\[-0.2em]t&1&2\end{array}",
            r#"array("@lcc@"; a & b & c; rowgap(-1mm); u & colspan(2; v+w); rowgap(-0.2em); t & 1 & 2)"#,
        ),
        (
            r"\begin{array}{l|cr}\hline &x&y\\[2pt]\hline a&b&c\\\hline \end{array}",
            r#"array("l|cr"; hline;  & x & y; rowgap(2); hline; a & b & c; hline)"#,
        ),
        (r"\begin{subarray}{c}a\\b\end{subarray}", "substack(a; b)"),
        (r"\begin{subarray}{l}a\\b\end{subarray}", "subarray(a; b)"),
        (
            r"\left\{x\mid\begin{array}{l}x>0,\\x\in A\end{array}\right\}",
            "lr(brace.l x mid stack(x>0,; x∈A) brace.r)",
        ),
        ("x\\ \\mid\\\r\ny", "x space mid space y"),
        (r"a\ b\ \ c", "a space b space space c"),
    ] {
        assert_eq!(simple(tex).as_deref(), Ok(yu), "{tex}");
    }
}

#[test]
fn usage_ranges_track_control_words_and_identifiers_only() {
    let s = r"  \mu x\F{#1\A}+\A";
    let t = translate(s, true, &mut |name| {
        Ok(match name {
            "F" => Some(super::Target::Unary),
            "A" => Some(super::Target::Value),
            _ => None,
        })
    })
    .unwrap();
    assert_eq!(t.text, r"μ x FFn(\arg;\A;)+\A;");
    assert_eq!(t.uses.len(), 3);
    for (u, name) in t.uses.iter().zip(["F", "A", "A"]) {
        assert_eq!(u.name, name);
        assert_eq!(&s[u.start..u.end], format!("\\{name}"));
        assert_eq!(
            &t.text[u.yu_start..u.yu_end],
            if name == "F" { "FFn" } else { name }
        );
    }
    let failure = translate(r"x_{\broken}", false, &mut |_| {
        Err("unsupported syntax".into())
    });
    assert_eq!(failure.unwrap_err(), "unsupported syntax");
    let overridden = translate(r"\mu", false, &mut |_| Ok(Some(super::Target::Value))).unwrap();
    assert_eq!(overridden.text, r"\mu;");
    assert_eq!(
        translate(r"\in", false, &mut |_| Err("cycle".into())).unwrap_err(),
        "cycle"
    );
}

#[test]
fn nested_arguments_are_rendered_as_math_and_not_host_expressions() {
    let body = translate("{#1}^2", true, &mut |_| Ok(None)).unwrap();
    assert_eq!(body.text, r"lr(\arg;)^2");
    let mut lookup = |name: &str| Ok((name == "sq").then_some(super::Target::Unary));
    let call = translate(r"x\sq{\sq{f(a,b)}}", false, &mut lookup).unwrap();
    assert_eq!(call.text, "x sq(sq(f(a,b)))");
    let pair = translate(r"\sq{x,y}", false, &mut lookup).unwrap();
    assert_eq!(pair.text, "sq(x comma y)");
    for invalid in [r"\sq{x,y", r"\sq{x", r"\sq()", r#"\sq{"x"}"#, r"\sq{#1}"] {
        assert!(translate(invalid, false, &mut lookup).is_err());
    }
}

#[test]
fn unsupported_formulas_fail_as_a_unit() {
    for s in [
        "",
        "x^^2",
        "x'^2",
        r#"x\"y"#,
        r#"\operatorname{a"b}"#,
        r"\unknownarg;",
        "x^",
        "x_{}",
        "x_i_j",
        "(x]",
        "[(x,y))",
        "[x",
        r"\left[x\right)",
        r"\left(x,y]",
        r"\frac{a}{[x)}",
        r"\begin{array}{c|c}x\end{array}",
        r"\begin{array}{c}x\\[1ex]y\end{array}",
        r"\begin{array}{c}x\\[500pt]y\end{array}",
        r"\begin{array}{c||c}a&b\end{array}",
        r"\begin{array}{cc}a&\multicolumn{2}{c}{x}\end{array}",
        r"\begin{array}{@{abc}cc}a&b\end{array}",
        r"\begin{array}{l}x&y\end{array}",
        r"\begin{array}{l}x\\[1ex]y\end{array}",
        r"\begin{array}{l}x\\\end{array}",
        r"\substack{a\\}",
        r"\substack{a\\[2pt]b}",
        r"\begin{subarray}{r}a\\b\end{subarray}",
        "x#1",
        "a\n$b$",
        r"\frac{a,b}",
        r"\frac1",
        r"\operatorname{a%x}",
        r"\operatorname{a\cmd}",
        r"\mathcal{Ab}",
        r"\left(x)",
        r"(x\right)",
        r"\left(x",
        r"\unknown{x}",
        r"\sqrt[2]{x}",
    ] {
        assert!(simple(s).is_err(), "{s}");
    }
    assert_eq!(
        simple(r"\begin{array}").unwrap_err(),
        "unsupported environment: array"
    );
    assert_eq!(simple(&"a".repeat(4097)).unwrap_err(), "math limit");
    assert_eq!(simple(&"(".repeat(99)).unwrap_err(), "math limit");
}

#[test]
fn operators_and_vertical_pairs_keep_scripts_and_delimiters() {
    for (tex, expected) in [
        (
            r"\sum_{i=1}^n x_i+\prod_i x_i",
            "sum_(i=1)^n x_i+product_i x_i",
        ),
        (
            r"\int_0^1\log(x)\sin x",
            r#"integral_0^1 op("log")(x)op("sin")x"#,
        ),
        (r"\ell_1,\ldots,\ell_n", "ℓ_1,…,ℓ_n"),
        (r"\ell_1,\dots,\ell_n", "ℓ_1,dots,ℓ_n"),
        (r"1+\dots+n", "1+dots+n"),
        (r"\lVert x-\lvert y\rvert\rVert", "fixed(|| x-abs(y) ||)"),
        (r"\left\langle x,y\right\rangle", "lr(⟨x,y⟩)"),
        (r"\left|x\right|", "lr(| x |)"),
        (r"\left\lvert x\right\rvert^2", "lr(| x |)^2"),
        (r"\left\vert x\right\vert", "lr(| x |)"),
        (r"\lvert x\rvert", "abs(x)"),
        (r"\lfloor x\rfloor", "lr(⌊x⌋)"),
    ] {
        assert_eq!(simple(tex).unwrap(), expected, "{tex}");
    }
    for invalid in [
        r"\lVert x\rvert",
        r"\left\langle x\rangle",
        r"\lvert x\rvertx",
        r"\left|x\right\Vert",
    ] {
        assert!(simple(invalid).is_err(), "{invalid}");
    }
    let hidden = translate(r"\lVert x\rVert", false, &mut |name| {
        Ok((name == "rVert").then_some(super::Target::Value))
    });
    assert!(hidden.is_err());
}

#[test]
fn scripted_ordinary_norms_keep_the_space_before_a_large_operator() {
    for (tex, yu) in [
        (r"\|\sum_i |x_i|^2\|_p", "|| sum_i|x_i|^2 ||_p"),
        (r"\Vert\prod_j |y_j|\Vert ^2", "|| product_j|y_j| ||^2"),
        (r"\|\sum_i x_i\|_p", "|| sum_i x_i ||_p"),
        (r"\|\sum_i x_i\|", "fixed(|| sum_i x_i ||)"),
        (r"\|\sum_i x_i,y\|_p", "fixed(|| sum_i x_i,y ||)_p"),
        (
            r"\lVert\sum_i |x_i|^2\rVert_p",
            "fixed(|| sum_i|x_i|^2 ||)_p",
        ),
        (
            r"\left\|\sum_i |x_i|^2\right\|_p",
            "lr(|| sum_i|x_i|^2 ||)_p",
        ),
    ] {
        assert_eq!(simple(tex).unwrap(), yu, "{tex}");
    }
}

#[test]
fn ordinary_norm_scripts_preserve_operator_glue_and_nested_macro_positions() {
    let source = r"\A+\sum_i\|\A_i\|^2+\A";
    let out = translate(source, false, &mut |name| {
        Ok((name == "A").then_some(Target::Value))
    })
    .unwrap();
    assert_eq!(out.text, r"\A;+sum_i || \A;_i ||^2+\A;");
    assert_eq!(out.uses.len(), 3);
    for site in out.uses {
        assert_eq!(&source[site.start..site.end], r"\A");
        assert_eq!(&out.text[site.yu_start..site.yu_end], "A");
    }
    let body = translate(r"\|#1\|_{K,E}", true, &mut |_| Ok(None)).unwrap();
    assert_eq!(body.text, r"|| \arg; ||_(K,E)");
}

#[test]
fn operator_words_recover_math_spacing_and_limit_placement() {
    assert_eq!(
        simple(r"\operatorname*{ess\,sup}_m").unwrap(),
        r#"limits("ess sup")_m"#
    );
    assert_eq!(
        simple(r"\operatorname{arg\,min}").unwrap(),
        r#"op("arg min")"#
    );
    assert_eq!(
        simple(r"\operatorname*{rank}").unwrap(),
        r#"limits("rank")"#
    );
    assert!(simple(r"\operatorname*{ess\,\cmd}").is_err());
}

#[test]
fn middle_separators_stay_in_their_own_scalable_pair() {
    for (tex, expected) in [
        (
            r"\left\{x\middle|P(x)\right\}",
            "lr(brace.l x middle(bar) P(x) brace.r)",
        ),
        (
            r"\left(a\middle \vert b\middle|c\right)_i",
            "lr((a middle(bar) b middle(bar) c))_i",
        ),
        (r"\left|a\middle|b\right|", "lr(| a middle(bar) b |)"),
        // A scalable inner group also triggers automatic sizing on
        // export. Preserve the ordinary outer parentheses explicitly.
        (
            r"(b+\left[x\middle|y\right])",
            "fixed((b+lr([x middle(bar) y])))",
        ),
        (r"\left\{x\mid y\right\}", "lr(brace.l x mid y brace.r)"),
    ] {
        let out = translate(tex, false, &mut |_| Ok(None)).unwrap();
        assert_eq!(out.text, expected, "{tex}");
        assert!(!out.normalized_size, "{tex}");
    }
    let source = r"\left(\A\middle|\left|\A\middle|\A\right|\right)";
    let out = translate(source, false, &mut |name| {
        Ok((name == "A").then_some(Target::Value))
    })
    .unwrap();
    assert_eq!(out.uses.len(), 3);
    for site in out.uses {
        assert_eq!(&source[site.start..site.end], r"\A");
        assert_eq!(&out.text[site.yu_start..site.yu_end], "A");
    }
    for bad in [
        r"a\middle|b",
        r"\left\{x\middle.y\right\}",
        r"\left(\middle|y\right)",
        r"\left(x\middle|\right)",
        r"\left(x\middle|\middle|y\right)",
    ] {
        assert!(simple(bad).is_err(), "{bad}");
    }
}

#[test]
fn fixed_absolute_values_keep_explicit_inner_sizes() {
    for size in ["big", "Big", "bigg", "Bigg"] {
        let body = format!("{size}(paren.l) x {size}(paren.r)");
        let expected = format!("fixed(| {body} |)");
        for pair in [
            format!(r"\{size}l(x\{size}r)"),
            format!(r"\{size}(x\{size})"),
            format!(r"\mathopen{{\{size}(}}x\mathclose{{\{size})}}"),
        ] {
            assert_eq!(simple(&format!(r"\lvert{pair}\rvert")).unwrap(), expected);
            assert_eq!(
                simple(&format!(r"\left|{pair}\right|")).unwrap(),
                format!("lr(| {body} |)")
            );
            let tex = format!(r"\abs{{{pair}}}+\abs{{x}}");
            let out = translate(&tex, false, &mut |name| {
                Ok((name == "abs").then_some(Target::FixedAbs([0, 1])))
            })
            .unwrap();
            assert_eq!(out.text, format!("{expected}+abs(x)"));
            assert!(!out.normalized_size);
            assert_eq!(
                out.uses
                    .iter()
                    .map(|site| &out.text[site.yu_start..site.yu_end])
                    .collect::<Vec<_>>(),
                ["fixed", "abs"]
            );
        }
    }
    assert_eq!(
        simple(r"\lvert x\Bigm|y\rvert").unwrap(),
        "fixed(| x Big(mid) y |)"
    );
    assert_eq!(
        simple(r"\lvert\text{big(x)}\rvert").unwrap(),
        r#"abs("big(x)")"#
    );
    assert!(simple(r"\lvert\bigl(x\Bigr)\rvert").is_err());
    assert!(simple(r"\mathopen{\big(x}").is_err());
    assert!(simple(r"\mathclose{\big(}").is_err());
}

#[test]
fn sized_middle_bars_keep_their_relation_class() {
    for size in ["big", "Big", "bigg", "Bigg"] {
        for tex in [
            format!(r"\{size}m|"),
            format!(r"\mathrel{{ \{size}\vert }}"),
        ] {
            assert_eq!(simple(&tex).unwrap(), format!("{size}(mid)"));
        }
    }
    assert!(simple(r"\mathrel{\Big|x}").is_err());
    assert!(simple(r"\Bigm\|").is_err());
}

#[test]
fn thin_space_and_paired_norms_keep_scripts_and_delimiter_sizes() {
    for (tex, expected, normalized) in [
        (r"\|x\|_p\,y", "|| x ||_p thin y", false),
        (r"\|x\| ^2", "|| x ||^2", false),
        (r"\lVert x\rVert_p", "fixed(|| x ||)_p", false),
        (r"\left\lVert x\right\rVert_p", "lr(|| x ||)_p", false),
        (r"\left\Vert x\right\Vert_p", "lr(|| x ||)_p", false),
        (r"\left\|x\right\|^2", "lr(|| x ||)^2", false),
        (r"\|\frac12\|_2", "fixed(|| frac(1,2) ||)_2", false),
        (r"\left\|\lvert x\rvert\right\|", "lr(|| abs(x) ||)", false),
        (r"\bigl\|v\bigr\|", "lr(|| v ||)", true),
        (r"\Bigl[\biggl(x\biggr),a\Bigr)", "[(x),a)", true),
        (r"\Biggl\langle x,y\Biggr\rangle", "lr(⟨x,y⟩)", true),
        (
            r"\bigl\{x\mid y\bigr\}",
            "lr(brace.l x mid y brace.r)",
            true,
        ),
        (r"\biggl|x\biggr|", "abs(x)", true),
        (r"\,(\# A)", "thin (hash A)", false),
        (r"\#T+\#_i", "hash T+hash_i", false),
    ] {
        let out = translate(tex, false, &mut |_| Ok(None)).unwrap();
        assert_eq!(out.text, expected, "{tex}");
        assert_eq!(out.normalized_size, normalized, "{tex}");
    }
    for invalid in [
        r"\|x",
        r"\|\|",
        r"\|x\rVert",
        r"\bigl(x\Bigr)",
        r"\Bigl(x)",
        r"\bigl(x\bigr]",
        r"\Bigl\|x\Bigr|",
        r"\left\|x\|",
    ] {
        assert!(simple(invalid).is_err(), "{invalid}");
    }
    assert_eq!(
        simple(r"x\,a\:b\;c\!d\>e").unwrap(),
        "x thin a med b thick c negthin d med e"
    );
    assert_eq!(
        simple(r"\thinspace\medspace\thickspace\negthinspace").unwrap(),
        "thin med thick negthin"
    );
    assert_eq!(
        simple(r"\?x").unwrap_err(),
        r"unsupported control symbol: \?"
    );
    assert_eq!(simple(r"\|x").unwrap_err(), r"missing delimiter: \|");
    assert_eq!(simple("x^^2").unwrap_err(), "invalid argument: ^");
}

#[test]
fn alphabet_arguments_keep_literal_words_and_scoped_sans_expressions() {
    for (tex, expected) in [
        (r"\mathfrak{g}\mathbf{X}_i", "frak(g)bold(X)_i"),
        (r"\mathbf{a2}+\mathscr{AB}", "bold(a2)+scr(AB)"),
        (r"\mathsf{Az9}", "sans(Az9)"),
        (r"\mathsf{alpha}", "sans(alpha)"),
        (r"\mathsf{\alpha}", "sans(lr(α))"),
        (r"\mathsf\Gamma", "sans(lr(Γ))"),
        (r"\mathsf{\alpha\beta}", "sans(lr(α β))"),
        (r"\mathsf{\sum}", "sans(lr(sum))"),
        (r"\mathsf{\sin}", "sans(op(\"sin\"))"),
        (r"\mathsf\sin", "sans(op(\"sin\"))"),
        (r"\mathsf{x,y}", "sans(x,y)"),
        (r"\mathsf{x_i+y+\mathcal{P}}", "sans(x_i+y+cal(P))"),
        (r"\mathsf{\frac{a}{2}+b}z", "sans(frac(a,2)+b)z"),
        (r"\boldsymbol{\alpha}+\boldsymbol\Gamma", "𝜶+𝜞"),
        (r"\boldsymbol{\epsilon}+\boldsymbol{\varphi}", "𝝐+𝝋"),
        (r"\boldsymbol{Az0}", "lr(𝑨 𝒛 𝟎)"),
        (
            r"\bar x+\widehat{x+y}+\widetilde{a_i}",
            "bar(x)+widehat(x+y)+widetilde(a_i)",
        ),
        (
            r"\downarrow\triangle\uparrow\longmapsto\Longrightarrow\Longleftarrow\rtimes\odot\diamond\dashv",
            "↓△↑⟼⟹⟸⋊⊙⋄⊣",
        ),
    ] {
        assert_eq!(simple(tex).as_deref(), Ok(expected), "{tex}");
    }
    for invalid in [
        r"\mathscr{x}",
        r"\mathfrak{0}",
        r"\boldsymbol{\triangle}",
        r"\boldsymbol{\alpha X}",
        r"\mathbf{x+y}",
        r"\mathbf{\alpha}",
        r"\mathbf{#1}",
        r"\mathfrak{x_1}",
        r"\mathsf{}",
        r"\mathsf{a+{b}",
        r"\mathsf{\unknown}",
        r"\widehat{}",
    ] {
        assert!(simple(invalid).is_err(), "{invalid}");
    }
}

#[test]
fn ams_grid_cells_preserve_literal_commas_and_nested_groups() {
    for (tex, expected) in [
        (
            r"\left.\begin{aligned}x &\leq a, \\ y &= b\end{aligned}\right\}",
            "rcases(x & ≤a,; y & =b)",
        ),
        (
            r"\left . \begin{array}{l}p\\ q\end{array} \right \rbrace",
            "rcases(p; q)",
        ),
        (
            r"\begin{aligned}x&=y\\ t&=z\end{aligned}",
            "aligned(x & =y; t & =z)",
        ),
        (r"\begin{split}x&=y\\&=z\end{split}", "split(x & =y; & =z)"),
        (
            r"\begin{split}x&=y\\[-2pt]&=z\end{split}",
            "split(x & =y; rowgap(-2); & =z)",
        ),
        (
            r"\begin{aligned}x&=y\\[-.1em]&=z\end{aligned}",
            "aligned(x & =y; rowgap(-0.1em); & =z)",
        ),
        (
            r"\begin{cases}x&x>0\\[.4em]0&x\le 0\end{cases}",
            "cases(x & x>0, rowgap(0.4em), 0 & x≤0)",
        ),
        (
            r"\begin{gathered}x,y\\[1mm]z\end{gathered}",
            "gathered(x,y; rowgap(1mm); z)",
        ),
        (r"\begin{split}x+y\\ &\leq z\end{split}", "split(x+y; & ≤z)"),
        (
            r"w=\begin{split}x&=a\\&=b\end{split}",
            "w=aligned(x & =a; & =b)",
        ),
        (r"\begin{rcases}a\\ b\end{rcases}", "rcases(a; b)"),
        (r"\begin{pmatrix}a;\end{pmatrix}", "mat(a semicolon)"),
        (
            r"\begin{smallmatrix}a&b\\c&d\end{smallmatrix}",
            "smallmatrix(a,b; c,d)",
        ),
        (
            r"\begin{psmallmatrix}a&\frac12\\x,y&d\end{psmallmatrix}",
            "psmallmatrix(a,frac(1,2); x comma y,d)",
        ),
        (
            r"\begin{matrix}\begin{bsmallmatrix}a\\b\end{bsmallmatrix}&c\end{matrix}",
            "matrix(bsmallmatrix(a; b),c)",
        ),
        (
            r"\begin{Bsmallmatrix}x\end{Bsmallmatrix}",
            "Bsmallmatrix(x)",
        ),
        (
            r"\begin{vsmallmatrix}x\end{vsmallmatrix}",
            "vsmallmatrix(x)",
        ),
        (
            r"\begin{Vsmallmatrix}x\end{Vsmallmatrix}",
            "Vsmallmatrix(x)",
        ),
        (
            r"\begin{bmatrix}x,y&-1\\z&\frac12\\\end{bmatrix}",
            "bmat(x comma y,-1; z,frac(1,2))",
        ),
        (
            r"\begin{cases}x&x>0\\0&x\leq0\end{cases}",
            "cases(x & x>0, 0 & x≤0)",
        ),
        (
            r"\begin{matrix}\begin{pmatrix}a\\b\end{pmatrix}&c\end{matrix}",
            "matrix(mat(a; b),c)",
        ),
        (r"\vec v\rightsquigarrow\mathtt{X}", "arrow(v)⇝mono(X)"),
    ] {
        assert_eq!(simple(tex).as_deref(), Ok(expected), "{tex}");
    }
    for tex in [
        r"\begin{matrix}x&y\\z\end{matrix}",
        r"\begin{smallmatrix}x&y\\z\end{smallmatrix}",
        r"\begin{smallmatrix}x\end{matrix}",
        r"\begin{matrix}x\\[2pt]y\end{matrix}",
        r"\begin{matrix}x\end{bmatrix}",
        r"\begin{cases}a&b&c\end{cases}",
        r"\begin{aligned}a\\b\end{aligned}",
        r"\begin{aligned}[l]x&=y\end{aligned}",
        r"\begin{cases}x\\[11em]y\end{cases}",
        r"\begin{cases}x\\[1pt]\end{cases}",
        r"\begin{split}x&=y\\[1ex]&=z\end{split}",
        r"\begin{gathered}a&b\\c\end{gathered}",
        r"\begin{gathered}[t]x\\y\end{gathered}",
        r"\begin{split}a&b&c\end{split}",
        r"\begin{split}a&\\&=b\end{split}",
        r"\left.\begin{aligned}x &=a\\ y\end{aligned}\right\}",
        r"\left.\begin{array}{l}x\\y\end{array}\right)",
        r"\left.\begin{array}{l}x&y\end{array}\right\}",
    ] {
        assert!(simple(tex).is_err(), "{tex}");
    }
}

#[test]
fn binary_operator_keeps_its_whole_argument_and_distinguishes_plain_triangle() {
    for (tex, expected) in [
        (r"A\mathbin\triangle B", "A bin(△) B"),
        (r"A\mathbin{\triangle}B", "A bin(△) B"),
        (r"\mu\mathbin{\llcorner}A", "μ bin(⌞) A"),
        (r"f\mathbin{\!\circ\!}g", "f bin(negthin∘negthin) g"),
        (r"A\bigtriangleup B", "A bin(△) B"),
        (r"A\varbigtriangleup B", "A bin(△) B"),
        (r"\mathbin{a+b}_k", "bin(a+b)_k"),
        (r"A\triangle B", "A△B"),
    ] {
        assert_eq!(simple(tex).unwrap(), expected, "{tex}");
    }
    for tex in [r"\mathbin", r"\mathbin{}", r"\mathbin{\unknown}"] {
        assert!(simple(tex).is_err(), "{tex}");
    }
}

#[test]
fn gaussian_coefficients_and_congruences_keep_their_arguments_and_imports() {
    for (tex, expected) in [
        (r"x\bmod n", "x bmod n"),
        (r"(x+1)\bmod(n+1)", "(x+1) bmod (n+1)"),
        (r"x\bmod\mathbb{Z}^m", "x bmod bb(Z)^m"),
        (r"x\operatorname{mod} n", r#"x op("mod")n"#),
    ] {
        let body = translate(tex, false, &mut |_| Ok(None)).unwrap();
        assert_eq!(body.text, expected, "{tex}");
        assert!(body.ams.is_empty());
    }
    for (tex, value, name) in [
        (r"{n\brack k}_q", "brack(n,k)_q", "brack"),
        (r"\pmod{p^2}", "pmod(p^2)", "pmod"),
        (r"\pod m", "pod(m)", "pod"),
        (r"\mod n", "modulo(n)", "modulo"),
    ] {
        let body = translate(tex, false, &mut |_| Ok(None)).unwrap();
        assert_eq!(body.text, value);
        assert_eq!(body.ams.into_iter().collect::<Vec<_>>(), [name]);
    }
    for tex in [
        r"x\pmod",
        r"{a\brack b\brack c}",
        r"\brack n",
        r"\bracket{a}",
    ] {
        assert!(simple(tex).is_err(), "{tex}");
    }
}

#[test]
fn ams_calls_are_fixed_arity_and_only_imported_when_emitted() {
    for name in [
        "binom", "dbinom", "tbinom", "dfrac", "tfrac", "overset", "underset",
    ] {
        let tex = format!("\\{name}{{x}}{{y}}_i");
        let body = translate(&tex, false, &mut |_| Ok(None)).unwrap();
        assert_eq!(body.text, format!("{name}(x,y)_i"));
        assert_eq!(body.ams.into_iter().collect::<Vec<_>>(), [name]);
        assert!(simple(&format!("\\{name}{{x}}")).is_err());
        assert_eq!(
            simple(&format!("\\{name}{{x,y}}z")).unwrap(),
            format!("{name}(x comma y,z)"),
        );
        assert!(simple(&format!("\\{name}{{x,y}}")).is_err());
    }
}
