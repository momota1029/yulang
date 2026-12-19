use super::formula;

#[test]
fn all_measured_symbols_have_a_tex_spelling() {
    for c in super::super::super::measure::SYMBOLS.chars() {
        let xml = match c {
            '⏞' => "<mover accent='true'><mi>a</mi><mo>⏞</mo></mover>".into(),
            '⏟' => "<munder accentunder='true'><mi>a</mi><mo>⏟</mo></munder>".into(),
            '<' => "<mo>&lt;</mo>".into(),
            _ => format!("<mo>{c}</mo>"),
        };
        assert!(formula(&xml).unwrap().is_ascii(), "{c}");
    }
    assert_eq!(
        formula("<mi>𝒜</mi><mi>ℂ</mi><mi>𝖹</mi><mi>α</mi><mi>x</mi>").unwrap(),
        r"\mathcal{A} \mathbb{C} \mathsf{Z} \alpha x"
    );
}

#[test]
fn named_limits_and_upper_first_scripts_share_the_same_base() {
    let op = "<mo form='prefix' movablelimits='true'>max</mo>";
    let upper = format!("<munder><mover>{op}<mi>n</mi></mover><mi>i</mi></munder>");
    let both = format!("<munderover>{op}<mi>i</mi><mi>n</mi></munderover>");
    assert_eq!(formula(&upper), formula(&both));
    assert_eq!(
        formula(&upper).unwrap(),
        r"\operatorname*{\text{max}}_{i}^{n}"
    );
    assert_eq!(
        formula("<msub><msup><mo>∑</mo><mi>k</mi></msup><mn>0</mn></msub>").unwrap(),
        r"\sum_{0}^{k}"
    );
}

#[test]
fn styles_preserve_fractions_and_binomial_coefficients() {
    let frac = "<mfrac><mi>a</mi><msqrt><mi>b</mi></msqrt></mfrac>";
    let binom = "<mo>(</mo><mfrac linethickness='0'><mi>n</mi><mi>k</mi></mfrac><mo>)</mo>";
    for (style, prefix) in [("true", "d"), ("false", "t")] {
        let row = |s| {
            formula(&format!(
                "<mrow displaystyle='{style}' scriptlevel='0'>{s}</mrow>"
            ))
            .unwrap()
        };
        assert_eq!(row(frac), format!("\\{prefix}frac{{a}}{{\\sqrt{{b}}}}"));
        assert_eq!(row(binom), format!("\\{prefix}binom{{n}}{{k}}"));
    }
    assert_eq!(formula(binom).unwrap(), r"\binom{n}{k}");
    assert_eq!(
        formula(&format!("<mo>‖</mo>{frac}<mo>‖</mo>")).unwrap(),
        r"\left\Vert \frac{a}{\sqrt{b}} \right\Vert"
    );
}

#[test]
fn accents_and_notes_use_tex_argument_order() {
    assert_eq!(
        formula("<mover accent='true'><mi>x</mi><mo stretchy='false'>\u{302}</mo></mover>")
            .unwrap(),
        r"\hat{x}"
    );
    let arrow = "<mover accent='false'><mo stretchy='true'>←</mo><mi>a</mi></mover>";
    assert_eq!(
        formula(&format!(
            "<munder accentunder='false'>{arrow}<mi>b</mi></munder>"
        ))
        .unwrap(),
        r"\xleftarrow[{b}]{a}"
    );
    let brace =
        "<munder accentunder='true'><mi>x</mi><mo class='brace' stretchy='true'>⏟</mo></munder>";
    assert_eq!(
        formula(&format!(
            "<munder accentunder='false'>{brace}<mi>n</mi></munder>"
        ))
        .unwrap(),
        r"\underbrace{x}_{n}"
    );
    assert_eq!(
        formula("<mover accent='false'><mo>=</mo><mi>i</mi></mover>").unwrap(),
        r"\overset{i}{=}"
    );
}

#[test]
fn matrix_alignment_is_local_to_each_table() {
    let row = "<mtr><mtd><mi>x</mi></mtd><mtd></mtd></mtr>";
    let inner = format!("<mtable>{row}</mtable>");
    let outer = format!("<mtable><mtr><mtd>{inner}</mtd></mtr></mtable>");
    assert_eq!(
        formula(&format!("<mo>[</mo>{outer}<mo>]</mo>")).unwrap(),
        r"\begin{bmatrix}{\begin{matrix}{x} & {}\end{matrix}}\end{bmatrix}"
    );
    let cases = format!("<mo>{{</mo><mtable columnalign='left'>{row}</mtable>");
    assert_eq!(
        formula(&cases).unwrap(),
        r"\begin{cases}{x} & {}\end{cases}"
    );
    assert!(
        formula(&format!("<mtable>{row}<mtr><mtd></mtd></mtr></mtable>"))
            .unwrap_err()
            .contains("unequal")
    );
}

#[test]
fn xml_and_tex_control_characters_never_become_user_commands() {
    let tex = formula("<mtext>20%&amp;{a}</mtext><mo>&lt;</mo><mo>&amp;</mo>").unwrap();
    assert_eq!(tex, r"\text{20\%\&\{a\}} < \&");
    let op = formula(r"<mo form='prefix' movablelimits='false'>\input{x}</mo>").unwrap();
    assert!(!op.contains(r"\input"));
    for xml in [
        "<mi>x",
        "<mfrac><mi>x</mi></mfrac>",
        "<mi><mo>+</mo></mi>",
        "<mrow style='bad'/>",
        "<custom/>",
        r"\bad",
        "<mtd/>",
        "<mo>☃</mo>",
        "<mn>-\\cmd</mn>",
        "<mover accent='true'><mi>x</mi><mo>+</mo></mover>",
    ] {
        assert!(formula(xml).is_err(), "{xml}");
    }
}
