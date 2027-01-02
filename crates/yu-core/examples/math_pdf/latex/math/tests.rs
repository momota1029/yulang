use super::formula;

#[test]
fn variant_limits_export_their_own_ams_operators() {
    for name in ["varprojlim", "varinjlim", "varlimsup", "varliminf"] {
        let op = format!("<mo form='prefix' movablelimits='true' class='{name}'>lim</mo>");
        let marked = format!("<munder>{op}<mi>n</mi></munder>");
        assert_eq!(formula(&marked).unwrap(), format!("\\{name}_{{n}}"));
        assert!(formula(&op.replace(">lim<", ">sup<")).is_err());
        assert!(formula(&op.replace("true", "false")).is_err());
        assert!(formula(&op.replace(name, "other")).is_err());
    }
}

#[test]
fn only_automatic_ellipses_follow_the_next_operator() {
    for (glyph, explicit) in [("…", r"\ldots"), ("⋯", r"\cdots")] {
        let marked = format!("<mo class='dots'>{glyph}</mo>");
        assert_eq!(formula(&marked).unwrap(), r"\dots");
        assert_eq!(formula(&format!("<mo>{glyph}</mo>")).unwrap(), explicit);
    }
    assert!(formula("<mo class='dots'>+</mo>").is_err());
}

#[test]
fn amsmath_implications_are_distinct_from_long_relation_arrows() {
    for (arrow, ams, plain) in [
        ("⟺", r"\iff", r"\Longleftrightarrow"),
        ("⟹", r"\implies", r"\Longrightarrow"),
        ("⟸", r"\impliedby", r"\Longleftarrow"),
    ] {
        let marked = format!("<mo lspace='0.555556em' rspace='0.555556em'>{arrow}</mo>");
        assert_eq!(formula(&marked).unwrap(), ams);
        assert_eq!(formula(&format!("<mo>{arrow}</mo>")).unwrap(), plain);
        assert!(formula(&marked.replace(arrow, "=")).is_err());
        assert!(formula(&marked.replacen("0.555556em", "1em", 1)).is_err());
    }
}

#[test]
fn binary_operator_exports_as_mathbin_even_with_a_script() {
    let atom = "<mrow class='bin'><mo>△</mo></mrow>";
    assert_eq!(
        formula(&format!("<mi>A</mi>{atom}<mi>B</mi>")).unwrap(),
        r"A \mathbin{\triangle} B"
    );
    for base in [atom.to_owned(), format!("<mrow>{atom}</mrow>")] {
        assert_eq!(
            formula(&format!("<msub>{base}<mi>i</mi></msub>")).unwrap(),
            r"\mathbin{\triangle}_{i}"
        );
    }
    assert_eq!(
        formula("<mrow class='bin'><mo>⌞</mo></mrow>").unwrap(),
        r"\mathbin{\llcorner}"
    );
    let space = "<mspace width='-0.166667em'/>";
    assert_eq!(
        formula(&format!(
            "<mrow class='bin'>{space}<mo>∘</mo>{space}</mrow>"
        ))
        .unwrap(),
        r"\mathbin{\! \circ \!}"
    );
    assert!(formula("<mrow class='bin'></mrow>").is_err());
    assert!(formula(&atom.replace("class=", "displaystyle='true' class=")).is_err());
}

#[test]
fn binary_modulus_keeps_its_class_and_kerning() {
    let bin = "<mo lspace='0.277778em' rspace='0.277778em'>mod</mo>";
    let row = format!("<mrow><mi>x</mi>{bin}<mi>n</mi></mrow>");
    assert_eq!(formula(&row).unwrap(), r"x \bmod n");
    let op = "<mo form='prefix' movablelimits='false'>mod</mo>";
    assert_eq!(formula(op).unwrap(), r"\operatorname{mod}");
    assert!(formula(&bin.replace("mod", "rem")).is_err());
    assert!(formula(&bin.replace("0.277778", "0.555556")).is_err());
    assert!(formula(&bin.replacen("0.277778", "0", 1)).is_err());
}

#[test]
fn upright_words_remain_math_even_for_operator_names() {
    for word in ["Sep", "sin", "F", "GL2"] {
        assert_eq!(
            formula(&format!("<mi mathvariant='normal'>{word}</mi>")).unwrap(),
            format!(r"\mathrm{{{word}}}")
        );
    }
    assert!(formula("<mi mathvariant='normal'>x}</mi>").is_err());
    assert_eq!(formula("<mtext>Sep</mtext>").unwrap(), r"\text{Sep}");
}

#[test]
fn operator_words_keep_thin_spaces_but_labels_stay_text() {
    let op = |name, limits| {
        formula(&format!(
            "<mo form='prefix' movablelimits='{limits}'>{name}</mo>"
        ))
        .unwrap()
    };
    assert_eq!(op("ess sup", true), r"\operatorname*{ess\,sup}");
    assert_eq!(op("arg min", false), r"\operatorname{arg\,min}");
    assert_eq!(op("lim sup", true), r"\limsup");
    assert_eq!(op("case 1", false), r"\operatorname{\text{case 1}}");
}

#[test]
fn scripts_on_a_single_operator_preserve_its_class() {
    let op = "<mo form='prefix' movablelimits='false'>Ent</mo>";
    let expr = |body: &str| {
        formula(&format!(
            "<msubsup><mrow>{body}</mrow><mi>u</mi><mn>2</mn></msubsup>"
        ))
        .unwrap()
    };
    assert_eq!(expr(op), r"\operatorname{Ent}_{u}^{2}");
    assert_eq!(
        expr(&format!("<mi>t</mi>{op}")),
        r"{t \operatorname{Ent}}_{u}^{2}"
    );
}

#[test]
fn a_sized_relation_bar_is_distinct_from_an_ordinary_bar() {
    for (em, size) in [
        ("1.2", "big"),
        ("1.8", "Big"),
        ("2.4", "bigg"),
        ("3", "Bigg"),
    ] {
        let bar = |symbol| {
            formula(&format!(
                "<mo minsize='{em}em' maxsize='{em}em'>{symbol}</mo>"
            ))
            .unwrap()
        };
        assert_eq!(bar('∣'), format!(r"\{size}m|"));
        assert_eq!(bar('|'), format!(r"\{size}|"));
    }
}

#[test]
fn evaluation_bar_scales_only_its_group_and_keeps_the_scripts() {
    let row = "<mrow><mrow><mfrac><mi>a</mi><mi>b</mi></mfrac></mrow>\
               <mo stretchy='true'>|</mo></mrow>";
    let input = format!("<mi>x</mi><mo>+</mo><msubsup>{row}<mn>0</mn><mi>T</mi></msubsup>");
    assert_eq!(
        formula(&input).unwrap(),
        r"x + \left.\frac{a}{b}\right|_{0}^{T}"
    );
    assert_eq!(
        formula("<mi>x</mi><msub><mo>|</mo><mn>0</mn></msub>").unwrap(),
        "x |_{0}"
    );
}

#[test]
fn emptyset_variants_and_inference_rules_keep_their_mathml_roles() {
    let alt = "<mo class='varnothing'>∅</mo>";
    assert_eq!(formula("<mo>∅</mo>").unwrap(), r"\emptyset");
    assert_eq!(formula(alt).unwrap(), r"\varnothing");
    assert!(formula(&alt.replace('∅', "A")).is_err());
    let rule = format!(
        "<mrow class='infer'><mfrac><mrow><mtable class='premises'><mtr>\
         <mtd><mi>P</mi></mtd><mtd><mi>Q</mi></mtd></mtr></mtable></mrow>\
         <mrow>{alt}</mrow></mfrac><mtext>Pair, first</mtext></mrow>"
    );
    assert_eq!(
        formula(&rule).unwrap(),
        r"\inferrule*[Right={Pair, first}]{P \\ Q}{\varnothing}"
    );
    let isolated = format!("<mrow>{rule}<mspace width='2em'/>{rule}</mrow>");
    let doc = super::Document::parse(&isolated).unwrap();
    assert!(super::is_mathpar(doc.root_element()));
    let mixed = format!("<mrow>{rule}<mo>+</mo><mi>X</mi></mrow>");
    let doc = super::Document::parse(&mixed).unwrap();
    assert!(!super::is_mathpar(doc.root_element()));
    assert!(formula("<mrow class='infer'><mfrac><mi>P</mi></mfrac></mrow>").is_err());
    assert!(formula("<mtable class='premises'><mtr/></mtable>").is_err());
}

#[test]
fn affiliation_numbers_have_no_spurious_text_atom() {
    let mark = "<msup><mtext/><mn>1</mn></msup>";
    assert_eq!(formula(mark).unwrap(), "^{1}");
    assert!(
        formula(&format!("<mi>x</mi>{mark}"))
            .unwrap()
            .ends_with("{}^{1}")
    );
    assert_eq!(
        formula("<msup><mtext>A</mtext><mn>2</mn></msup>").unwrap(),
        r"\text{A}^{2}"
    );
}

#[test]
fn explicit_horizontal_space_and_negated_long_arrows() {
    for (data, width) in [("38000 1", "38mm"), ("-500 2", "-0.5em"), ("1000 0", "1pt")] {
        let ml = format!("<mspace data-hspace='{data}' width='{width}'/>");
        assert_eq!(formula(&ml).unwrap(), format!(r"\hspace{{{width}}}"));
    }
    for bad in ["38000 2", "38001 1", "38000 1 0"] {
        assert!(formula(&format!("<mspace data-hspace='{bad}' width='38mm'/>")).is_err());
    }
    for (c, cmd) in ('⟵'..='⟺').zip([
        "longleftarrow",
        "longrightarrow",
        "longleftrightarrow",
        "Longleftarrow",
        "Longrightarrow",
        "Longleftrightarrow",
    ]) {
        assert_eq!(
            formula(&format!("<mo>{c}\u{338}</mo>")).unwrap(),
            format!(r"\not\{cmd}")
        );
    }
    assert!(formula("<mo>↦\u{338}</mo>").is_err());
}

#[test]
fn all_measured_symbols_have_a_tex_spelling() {
    for c in super::super::super::measure::SYMBOLS.chars() {
        let xml = match c {
            '⏞' => "<mover accent='true'><mi>a</mi><mo>⏞</mo></mover>".into(),
            '⏟' => "<munder accentunder='true'><mi>a</mi><mo>⏟</mo></munder>".into(),
            '<' => "<mo>&lt;</mo>".into(),
            '&' => "<mo>&amp;</mo>".into(),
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
fn a_grouped_equivalence_relation_in_a_quotient_keeps_its_braces() {
    let sim = "<msub><mo>∼</mo><mi>i</mi></msub>";
    let grouped = format!("<mrow><mi>X</mi><mo>/</mo><mrow>{sim}</mrow></mrow>");
    let relation = format!("<mrow><mi>X</mi>{sim}<mi>Y</mi></mrow>");
    assert_eq!(formula(&grouped).unwrap(), r"X / {\sim_{i}}");
    assert_eq!(formula(&relation).unwrap(), r"X \sim_{i} Y");
}

#[test]
fn explicit_ams_colon_spacing_overrides_context() {
    let punct = "<mo lspace='0.111111em' rspace='0.333333em'>:</mo>";
    let relation = "<mo form='infix'>:</mo>";
    let map = format!("<mi>f</mi>{relation}<mi>X</mi><mo>→</mo><mi>Y</mi>");
    assert_eq!(formula(&map).unwrap(), r"f : X \to Y");
    let tight = format!("<mrow><mi>x</mi><mrow>{relation}</mrow><mi>T</mi></mrow>");
    assert_eq!(formula(&tight).unwrap(), r"x {:} T");
    let sub = format!("<msub><mi>U</mi><mrow><mi>a</mi>{punct}<mi>b</mi></mrow></msub>");
    assert_eq!(formula(&sub).unwrap(), r"U_{a \colon b}");
    assert!(formula(&punct.replace("0.111111", "0.5")).is_err());
    assert!(formula(&relation.replace(':', "+")).is_err());
}

#[test]
fn a_mapping_colon_is_distinct_from_a_set_condition_or_an_index_range() {
    let map = "<mi>f</mi><mo>:</mo><mi>X</mi><mo>→</mo><mi>Y</mi>";
    assert_eq!(formula(map).unwrap(), r"f \colon X \to Y");
    let body = "<mi>x</mi><mo>:</mo><mi>x</mi><mo>∈</mo><mi>S</mi>";
    for set in [
        format!("<mrow><mo>{{</mo>{body}<mo>}}</mo></mrow>"),
        format!(
            "<mrow><mo stretchy='false'>{{</mo><mrow>{body}</mrow><mo stretchy='false'>}}</mo></mrow>"
        ),
    ] {
        let source = formula(&set).unwrap();
        assert!(source.contains(r"x : x \in S"), "{source}");
    }
    let range = "<mrow><mn>1</mn><mo>:</mo><mi>k</mi></mrow>";
    let sub = format!("<msub><mi>U</mi>{range}</msub>");
    assert_eq!(formula(&sub).unwrap(), "U_{1 : k}");
    assert_eq!(
        formula("<mi>x</mi><mo>∣</mo><mi>y</mi>").unwrap(),
        r"x \mid y"
    );
    assert_eq!(
        formula("<mi>p</mi><mo>≔</mo><mn>1</mn>").unwrap(),
        r"p \coloneqq 1"
    );
}

#[test]
fn congruence_suffixes_keep_their_commands_and_grouped_arguments() {
    let start = "<mspace width='0.444444em'/><mrow><mo stretchy='false'>(</mo>";
    let word = "<mtext>mod</mtext><mspace width='0.333333em'/>";
    let arg = "<mrow><msup><mi>n</mi><mn>2</mn></msup></mrow>";
    let end = "<mo stretchy='false'>)</mo></mrow>";
    for (body, command) in [
        (format!("{start}{word}{arg}{end}"), "pmod"),
        (format!("{start}{arg}{end}"), "pod"),
        (format!("<mspace width='0.666667em'/>{word}{arg}"), "mod"),
    ] {
        assert_eq!(
            formula(&format!("<mi>x</mi><mrow>{body}</mrow>")).unwrap(),
            format!(r"x \{command}{{n^{{2}}}}")
        );
    }
    let other = word.replace("mod", "text");
    let plain = formula(&format!("<mrow>{start}{other}{arg}{end}</mrow>")).unwrap();
    assert!(plain.contains(r"\text{text}"));
}

#[test]
fn control_space_round_trips_separately_from_text_and_math_kerns() {
    let word = "<mspace width='0.333333em' class='word'/>";
    let around = |gap: &str| formula(&format!("<mi>a</mi>{gap}<mi>b</mi>"));
    assert_eq!(around(word).unwrap(), r"a \ b");
    assert_eq!(around("<mtext> </mtext>").unwrap(), r"a \text{ } b");
    assert_eq!(
        around("<mspace width='0.333333em'/>").unwrap(),
        r"a \mkern6mu b"
    );
    assert!(around(&word.replace("word", "other")).is_err());
}

#[test]
fn fixed_spaces_and_mapsto_use_delimited_tex_commands() {
    let row =
        "<mrow><mi>x</mi><mspace width='1em'/><mo>↦</mo><mspace width='2em'/><mi>y</mi></mrow>";
    assert_eq!(formula(row).unwrap(), r"x \quad \mapsto \qquad y");
    for (em, control) in [
        ("0.222222", r"\:"),
        ("0.277778", r"\;"),
        ("-0.166667", r"\!"),
    ] {
        assert_eq!(
            formula(&format!("<mspace width='{em}em'/>"))
                .unwrap()
                .trim(),
            control
        );
    }
    for bad in [
        "<mspace/>",
        "<mspace width='3em'/>",
        "<mspace width='1em' style='bad'/>",
        "<mspace width='1em'><mi>x</mi></mspace>",
        "<mspace width='2em'> </mspace>",
    ] {
        assert!(formula(bad).is_err(), "{bad}");
    }
}

#[test]
fn function_arguments_do_not_acquire_an_inner_atom_gap() {
    let group = "<mrow><mo>(</mo><mi>x</mi><mo>)</mo></mrow>";
    let call = format!("<mrow><mi>f</mi>{group}</mrow>");
    assert_eq!(formula(&call).unwrap(), "f(x)");
    assert_eq!(formula(group).unwrap(), "(x)");
    let hat =
        "<mover accent='true'><mrow><mi>f</mi></mrow><mo stretchy='true'>\u{302}</mo></mover>";
    assert_eq!(
        formula(&format!("<mo>{{</mo>{hat}<mo>}}</mo>")).unwrap(),
        r"\{\widehat{f}\}"
    );
    let fraction = hat.replace("<mi>f</mi>", "<mfrac><mi>x</mi><mi>y</mi></mfrac>");
    assert!(
        formula(&format!("<mo>{{</mo>{fraction}<mo>}}</mo>"))
            .unwrap()
            .contains(r"\left\{")
    );
    let tall = call.replace("<mi>x</mi>", "<mfrac><mi>x</mi><mi>y</mi></mfrac>");
    assert_eq!(
        formula(&tall).unwrap(),
        r"f \mathopen{}\left( \frac{x}{y} \right)"
    );
}

#[test]
fn a_prime_next_to_a_compound_power_keeps_ordinary_parentheses() {
    let row = concat!(
        "<mi>M</mi><mrow><mo>(</mo>",
        "<msubsup><mi>Γ</mi><mn>0</mn><mrow><msub><mo>×</mo><mn>1</mn></msub>",
        "<mo>∞</mo></mrow></msubsup>",
        "<mrow><mo>(</mo><msup><mi>K</mi><mo>′</mo></msup><mo>)</mo></mrow><mo>)</mo></mrow>"
    );
    let plain = formula(row).unwrap();
    assert!(
        plain.contains(r"\prime") && !plain.contains(r"\left"),
        "{plain}"
    );
    let power = formula(&row.replace("<mo>′</mo>", "<mn>2</mn>")).unwrap();
    assert!(power.contains(r"\left("), "{power}");
    let explicit = formula(&row.replacen("<mo>(</mo>", "<mo stretchy='true'>(</mo>", 1)).unwrap();
    assert!(explicit.contains(r"\left("), "{explicit}");
}

#[test]
fn ordinary_fences_allow_line_breaks_and_terminate_control_words() {
    let set = "<mo>{</mo><mi>x</mi><mo>∈</mo><mi>X</mi><mo>}</mo>";
    assert_eq!(formula(set).unwrap(), r"\{x \in X\}");
    assert_eq!(
        formula("<mo>⟨</mo><mi>x</mi><mo>⟩</mo>").unwrap(),
        r"\langle x\rangle"
    );
    assert_eq!(
        formula("<mo>‖</mo><mi>x</mi><mo>‖</mo>").unwrap(),
        r"\lVert x\rVert"
    );
    assert_eq!(
        formula("<mo form='prefix'>Lip</mo>").unwrap(),
        r"\operatorname{Lip}"
    );
}

#[test]
fn literal_bars_preserve_spacing_before_named_operators() {
    let op = "<mo form='prefix' movablelimits='false'>arctan</mo>";
    let bars = format!("<mo>|</mo>{op}<mi>u</mi><mo>|</mo>");
    assert_eq!(formula(&bars).unwrap(), r"|\arctan u|");
    assert_eq!(
        formula(&bars.replace('|', "‖")).unwrap(),
        r"\Vert\arctan u\Vert"
    );
    let sub = format!("<msub>{op}<mi>i</mi></msub>");
    assert_eq!(
        formula(&bars.replace(op, &sub)).unwrap(),
        r"|\arctan_{i} u|"
    );
    let fixed = bars.replace("<mo>|", "<mo stretchy='false'>|");
    assert_eq!(formula(&fixed).unwrap(), r"\lvert\arctan u\rvert");
    let stretchy = fixed.replace("stretchy='false'", "stretchy='true'");
    assert_eq!(formula(&stretchy).unwrap(), r"\left| \arctan u \right|");
}

#[test]
fn separate_absolute_values_and_ordinary_accents_can_break_at_relations() {
    let row = "<mo>|</mo><mi>x</mi><mo>|</mo><mo>≤</mo><msqrt><mi>n</mi></msqrt><mo>|</mo><mi>y</mi><mo>|</mo>";
    assert_eq!(
        formula(row).unwrap(),
        r"\lvert x\rvert \leq \sqrt{n} \lvert y\rvert"
    );
    assert_eq!(
        formula(&row.replace('|', "‖")).unwrap(),
        r"\lVert x\rVert \leq \sqrt{n} \lVert y\rVert"
    );
    let root = "<msqrt><mi>n</mi></msqrt>";
    assert_eq!(
        formula(&row.replace("<mi>x</mi>", root)).unwrap(),
        r"\left| \sqrt{n} \right| \leq \sqrt{n} \lvert y\rvert"
    );
    let accent = "<mover accent='true'><mi>x</mi><mo stretchy='false'>\u{304}</mo></mover>";
    assert_eq!(
        formula(&format!("<mo>(</mo><mi>x</mi><mo>−</mo>{accent}<mo>)</mo>")).unwrap(),
        r"(x - \bar{x})"
    );
    let nested = "<mo>|</mo><mi>x</mi><mo>+</mo><mo>|</mo><mi>y</mi><mo>|</mo><mo>|</mo>";
    assert_eq!(formula(nested).unwrap(), r"\lvert x + | y |\rvert");
}

#[test]
fn a_script_on_an_ordinary_bar_ends_that_norm_before_the_next_one() {
    for (tag, scripts, suffix) in [
        ("msub", "<mi>p</mi>", "_{p}"),
        ("msup", "<mn>2</mn>", "^{2}"),
        ("msubsup", "<mi>i</mi><mn>2</mn>", "_{i}^{2}"),
    ] {
        let row = format!(
            "<mo>‖</mo><mi>S</mi><{tag}><mo>‖</mo>{scripts}</{tag}>\
             <mo>=</mo><msqrt><mi>p</mi></msqrt><mo>‖</mo><mi>T</mi><mo>‖</mo>"
        );
        assert_eq!(
            formula(&row).unwrap(),
            format!(r"\Vert S \Vert{suffix} = \sqrt{{p}} \lVert T\rVert")
        );
        assert_eq!(
            formula(&row.replace('‖', "|")).unwrap(),
            format!(r"| S |{suffix} = \sqrt{{p}} \lvert T\rvert")
        );
    }
    let before = "<mo>‖</mo><mi>A</mi><mo>‖</mo><mo>+</mo>";
    let mid = "<mo>‖</mo><mi>B</mi><msub><mo>‖</mo><mi>i</mi></msub><mo>≤</mo>";
    let after = "<mo>‖</mo><mfrac><mi>x</mi><mi>y</mi></mfrac><mo>‖</mo>";
    assert_eq!(
        formula(&format!("{before}{mid}{after}")).unwrap(),
        r"\lVert A\rVert + \Vert B \Vert_{i} \leq \left\Vert \frac{x}{y} \right\Vert"
    );
    // A deliberate outer pair still encloses its entire argument.
    let outer = "<mo stretchy='true'>‖</mo><mi>S</mi><msup><mo>‖</mo><mn>2</mn></msup>\
                 <mo>=</mo><mo>‖</mo><mi>T</mi><mo stretchy='true'>‖</mo>";
    assert_eq!(
        formula(outer).unwrap(),
        r"\left\|S \Vert^{2} = \Vert T\right\|"
    );
}

#[test]
fn explicit_parentheses_remain_scalable_around_a_short_base() {
    let left = "<mo fence='true' stretchy='true'>(</mo>";
    let right = "<mo fence='true' stretchy='true'>)</mo>";
    let pair = format!("<mrow>{left}<mrow><mi>x</mi></mrow>{right}</mrow>");
    let power = format!("<msup>{pair}<mn>2</mn></msup>");
    assert_eq!(formula(&power).unwrap(), r"\left(x\right)^{2}");
    assert_eq!(
        formula(&format!("<mi>f</mi>{pair}")).unwrap(),
        r"f \left(x\right)"
    );
}

#[test]
fn scripted_square_brackets_remain_inner_after_an_ordinary_atom() {
    let left = "<mo fence='true' stretchy='true'>[</mo>";
    let right = "<mo fence='true' stretchy='true'>]</mo>";
    let pair = format!("<mrow>{left}<mrow><mi>x</mi></mrow>{right}</mrow>");
    let power = format!("<mi>s</mi><msup>{pair}<mn>2</mn></msup>");
    assert_eq!(formula(&power).unwrap(), r"s \left[ x \right]^{2}");
}

#[test]
fn explicit_absolute_values_keep_both_bars_in_a_short_script_base() {
    let bar = "<mo fence='true' stretchy='true'>|</mo>";
    let pair = format!("<mrow>{bar}<mrow><mi>x</mi></mrow>{bar}</mrow>");
    let power = format!("<msup>{pair}<mn>2</mn></msup>");
    assert_eq!(formula(&power).unwrap(), r"\left|x\right|^{2}");
}

#[test]
fn braces_retain_their_spacing_and_height_policy_even_for_a_single_letter() {
    for (attr, tex) in [
        ("fence='true' stretchy='true'", r"\left\{x\right\}^{2}"),
        ("stretchy='false'", r"\{x\}^{2}"),
    ] {
        let pair =
            format!("<mrow><mo {attr}>{{</mo><mrow><mi>x</mi></mrow><mo {attr}>}}</mo></mrow>");
        let power = format!("<msup>{pair}<mn>2</mn></msup>");
        assert_eq!(formula(&power).unwrap(), tex);
    }
}

#[test]
fn middle_bars_and_their_scripts_belong_to_one_scalable_pair() {
    let a = "<mo fence='true' stretchy='true'>{</mo>";
    let b = "<mo fence='true' stretchy='true'>}</mo>";
    let bar = "<mo separator='true' stretchy='true' lspace='0em' rspace='0em'>|</mo>";
    let row = |v| format!("<mrow><mi>{v}</mi></mrow>");
    let body = format!("{}{bar}{}{bar}{}", row("x"), row("y"), row("z"));
    let base = format!("<mrow>{a}{body}{b}</mrow>");
    let source = format!("<msub>{base}<mi>i</mi></msub>");
    assert_eq!(
        formula(&source).unwrap(),
        r"\left\{ x \middle| y \middle| z \right\}_{i}"
    );
    assert!(formula(&source.replace(bar, "")).is_err());
    assert!(formula(&source.replace(&row("y"), "")).is_err());
}

#[test]
fn explicit_scalable_norms_keep_their_class_and_script_nucleus() {
    for (body, tex) in [
        ("<mi>x</mi>", "x"),
        ("<mfrac><mi>x</mi><mi>y</mi></mfrac>", r"\frac{x}{y}"),
    ] {
        let bar = "<mo stretchy='true'>‖</mo>";
        let row = format!("<msub><mrow>{bar}<mrow>{body}</mrow>{bar}</mrow><mi>p</mi></msub>");
        assert_eq!(
            formula(&row).unwrap(),
            format!(r"\left\|{tex}\right\|_{{p}}")
        );
        let fixed = row.replace("'true'", "'false'");
        let gap = if tex.starts_with('\\') { "" } else { " " };
        assert_eq!(
            formula(&fixed).unwrap(),
            format!(r"\lVert{gap}{tex}\rVert_{{p}}")
        );
    }
}

#[test]
fn scripts_attach_to_ordinary_delimiters_without_reboxing_the_content() {
    let inner = "<msub><mi>T</mi><mi>i</mi></msub><mi>f</mi>";
    let render = |base: &str| {
        formula(&format!(
            "<msubsup><mrow>{base}</mrow><mn>2</mn><mn>2</mn></msubsup>"
        ))
        .unwrap()
    };
    assert_eq!(
        render(&format!("<mo>‖</mo>{inner}<mo>‖</mo>")),
        r"\lVert T_{i} f\rVert_{2}^{2}"
    );
    assert_eq!(
        render(&format!("<mo>(</mo>{inner}<mo>)</mo>")),
        r"(T_{i} f)_{2}^{2}"
    );
    assert_eq!(render(inner), r"{T_{i} f}_{2}^{2}");
    assert!(
        render("<mo>(</mo><mfrac><mi>a</mi><mi>b</mi></mfrac><mo>)</mo>").starts_with(r"{\left(")
    );
}

#[test]
fn half_open_intervals_keep_both_fences() {
    for (left, right) in [("[", ")"), ("(", "]")] {
        let row =
            format!("<mrow><mo>{left}</mo><mn>0</mn><mo>,</mo><mn>1</mn><mo>{right}</mo></mrow>");
        assert_eq!(formula(&row).unwrap(), format!(r"{left}0, 1{right}"));
    }
}

#[test]
fn named_limits_and_upper_first_scripts_share_the_same_base() {
    let op = "<mo form='prefix' movablelimits='true'>max</mo>";
    let upper = format!("<munder><mover>{op}<mi>n</mi></mover><mi>i</mi></munder>");
    let both = format!("<munderover>{op}<mi>i</mi><mi>n</mi></munderover>");
    assert_eq!(formula(&upper), formula(&both));
    assert_eq!(formula(&upper).unwrap(), r"\max_{i}^{n}");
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
    let square = "<mo>[</mo><mfrac linethickness='0'><mi>n</mi><mi>k</mi></mfrac><mo>]</mo>";
    assert_eq!(formula(square).unwrap(), r"\genfrac{[}{]}{0pt}{}{n}{k}");
    assert_eq!(
        formula(&format!("<msub><mrow>{square}</mrow><mi>q</mi></msub>")).unwrap(),
        r"{\genfrac{[}{]}{0pt}{}{n}{k}}_{q}"
    );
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
    assert_eq!(
        formula("<munder accentunder='false'><mo stretchy='true'>→</mo><mi>n</mi></munder>")
            .unwrap(),
        r"\xrightarrow[{n}]{}"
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
fn display_tables_break_between_rows_without_splitting_inline_math() {
    let table = concat!(
        "<mtable columnalign='left'>",
        "<mtr><mtd><mi>a</mi></mtd></mtr>",
        "<mtr><mtd><mi>b</mi></mtd></mtr>",
        "</mtable>"
    );
    let cases = format!("<mo>{{</mo>{table}");
    assert_eq!(
        super::display_cell(&cases).unwrap(),
        r"\begin{cases}
{a} \\
{b}
\end{cases}"
    );
    assert_eq!(
        formula(&cases).unwrap(),
        r"\begin{cases}{a} \\ {b}\end{cases}"
    );
    let matrix = format!(
        "<mo>(</mo>{}<mo>)</mo>",
        table.replace(" columnalign='left'", "")
    );
    assert_eq!(
        super::display_cell(&matrix).unwrap(),
        r"\begin{pmatrix}
{a} \\
{b}
\end{pmatrix}"
    );
    let subscript = table.replace("'left'", "'center' scriptlevel='1'");
    assert_eq!(
        super::display_cell(&subscript).unwrap(),
        r"\substack{{a} \\ {b}}"
    );
}

#[test]
fn left_aligned_stack_exports_as_an_array_and_only_a_bare_table_forms_cases() {
    let table = concat!(
        "<mtable columnalign='left'>",
        "<mtr><mtd><mrow><mi>a</mi></mrow></mtd></mtr>",
        "<mtr><mtd><mrow><mi>b</mi></mrow></mtd></mtr>",
        "</mtable>"
    );
    let stack = format!("<mrow>{table}</mrow>");
    let array = r"\begin{array}{l}{a} \\ {b}\end{array}";
    assert_eq!(formula(&stack).unwrap(), array);
    assert_eq!(
        formula(&stack.replace("'left'", "'center' scriptlevel='1'")).unwrap(),
        r"\substack{{a} \\ {b}}"
    );
    assert_eq!(
        formula(&stack.replace("'left'", "'left' scriptlevel='1'")).unwrap(),
        r"\begin{subarray}{l}{a} \\ {b}\end{subarray}"
    );
    assert_eq!(
        formula(&stack.replace("'left'", "'center'")).unwrap(),
        r"\begin{gathered}{a} \\ {b}\end{gathered}"
    );
    assert_eq!(
        formula(&format!("<mrow><mo>{{</mo>{stack}</mrow>")).unwrap(),
        format!(r"\{{ {array}")
    );
    assert_eq!(
        formula(&format!("<mrow><mo>{{</mo>{table}</mrow>")).unwrap(),
        r"\begin{cases}{a} \\ {b}\end{cases}"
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
fn smallmatrix_keeps_its_own_environment_and_outer_delimiters() {
    let table = concat!(
        "<mtable data-smallmatrix='true'>",
        "<mtr><mtd><mi>a</mi></mtd><mtd><mi>b</mi></mtd></mtr>",
        "<mtr><mtd><mi>c</mi></mtd><mtd><mi>d</mi></mtd></mtr></mtable>"
    );
    let small = r"\begin{smallmatrix}{a} & {b} \\ {c} & {d}\end{smallmatrix}";
    assert_eq!(formula(table).unwrap(), small);
    for (l, r) in [("(", ")"), ("[", "]")] {
        assert_eq!(
            formula(&format!("<mo>{l}</mo>{table}<mo>{r}</mo>")).unwrap(),
            format!(r"\left{l} {small} \right{r}")
        );
        let fixed = format!("<mo stretchy='false'>{l}</mo>{table}<mo stretchy='false'>{r}</mo>");
        assert_eq!(formula(&fixed).unwrap(), format!("{l}{small}{r}"));
    }
    let nested = format!("<mtable><mtr><mtd>{table}</mtd></mtr></mtable>");
    assert_eq!(
        formula(&format!("<mi>x</mi><mo>+</mo>{nested}")).unwrap(),
        format!(r"x + \begin{{matrix}}{{{small}}}\end{{matrix}}")
    );
    assert!(formula(&table.replace("true", "false")).is_err());
    assert!(formula(&table.replace("true", "true' scriptlevel='1")).is_err());
}

#[test]
fn paired_smallmatrix_requires_a_matching_pair_and_a_small_table() {
    let table = "<mtable data-smallmatrix='true'><mtr><mtd><mi>a</mi></mtd></mtr></mtable>";
    let pair = format!(
        "<mrow class='paired'><mrow><mo fence='true' stretchy='true'>(</mo>{table}<mo fence='true' stretchy='true'>)</mo></mrow></mrow>"
    );
    for malformed in [
        pair.replace(" data-smallmatrix='true'", ""),
        pair.replace(">)</mo>", ">]</mo>"),
        pair.replace(table, "<mi>x</mi>"),
        pair.replace(" fence='true'", ""),
        pair.replace("class='paired'", "class='paired' scriptlevel='1'"),
    ] {
        assert!(formula(&malformed).is_err(), "{malformed}");
    }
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

#[test]
fn stack_annotations_preserve_math_color_and_zero_width() {
    let formula_for = |settings: &str| {
        formula(&format!(
            "<mover data-yu='{settings}'><mi>x</mi><mi>n</mi></mover>"
        ))
    };
    let output = formula_for("100 1 1 20 90 200").unwrap();
    assert_eq!(
        output,
        r"\stackon[0.1em]{$\textstyle x$}{\makebox[0pt]{\color[RGB]{20,90,200}$\scriptstyle n$}}"
    );
    assert_eq!(
        formula_for("300 0 0 0 0 0").unwrap(),
        r"\stackon[0.3em]{$\textstyle x$}{$\scriptstyle n$}"
    );
    for invalid in [
        "",
        "4001 0 0 0 0 0",
        "0 2 0 0 0 0",
        "0 1 1 0 256 0",
        "0 0 1 0 0 0 extra",
    ] {
        assert!(formula_for(invalid).is_err());
    }
}

#[test]
fn alphabet_calls_keep_their_own_argument_boundaries() {
    // cal(DM) and cal(D) cal(M) have different row nesting.
    let dm = "<mi>𝒟</mi><mi>ℳ</mi>";
    let word = format!("<mrow>{dm}</mrow>");
    assert_eq!(
        formula(&format!("<mrow>{word}</mrow>")).unwrap(),
        r"\mathcal{DM}"
    );
    assert_eq!(formula(&word).unwrap(), r"\mathcal{D} \mathcal{M}");
    let fraction = format!("<mfrac><mrow>{word}</mrow>{word}</mfrac>");
    assert_eq!(
        formula(&fraction).unwrap(),
        r"\frac{\mathcal{DM}}{\mathcal{D} \mathcal{M}}"
    );
    let sub = format!("<msub>{word}<mn>2</mn></msub>");
    assert_eq!(formula(&sub).unwrap(), r"{\mathcal{DM}}_{2}");
    let grouped = format!("<mrow><mo>(</mo>{word}<mo>)</mo></mrow>");
    assert_eq!(formula(&grouped).unwrap(), r"(\mathcal{D} \mathcal{M})");
}

#[test]
fn grouped_math_alphabets_share_only_a_single_latin_face() {
    for (letters, name) in [
        ("𝖢𝗈𝗏", r"\mathsf{Cov}"),
        ("𝔰𝔬", r"\mathfrak{so}"),
        ("ℂ𝔻", r"\mathbb{CD}"),
        ("𝙰𝟸", r"\mathtt{A2}"),
        ("𝐇𝐞𝐥𝐥𝐨", r"\mathbf{Hello}"),
        ("𝐵ℎ", r"\mathit{Bh}"),
        ("𝒜𝖡", r"\mathcal{A} \mathsf{B}"),
        ("𝜶𝜷", r"\boldsymbol{\alpha} \boldsymbol{\beta}"),
    ] {
        let letters = letters
            .chars()
            .map(|c| format!("<mi>{c}</mi>"))
            .collect::<String>();
        let xml = format!("<mrow><mrow>{letters}</mrow></mrow>");
        assert_eq!(super::display_cell(&xml).unwrap(), name);
    }
    let scr = "<mi mathvariant='script'>A</mi><mi mathvariant='script'>B</mi>";
    let xml = format!("<mrow><mrow>{scr}</mrow></mrow>");
    assert_eq!(formula(&xml).unwrap(), r"\mathscr{AB}");
    assert!(formula(&xml.replace(">A<", ">a<")).is_err());
    assert!(formula(&xml.replace(">A<", ">AB<")).is_err());
}
