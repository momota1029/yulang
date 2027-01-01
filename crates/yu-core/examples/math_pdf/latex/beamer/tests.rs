use super::super::{SlideLine, Tex, export, placed};
use std::fmt::Write;

fn convert(parts: &[(&str, &str)]) -> Tex {
    let mut input = String::new();
    for (kind, data) in parts {
        writeln!(input, "{kind} 1 \n\n|{data}").unwrap();
    }
    export(&input)
}

const FLOW: &str = "ipa-sansmath 11000 12000 512 0 left flow width 402520 55126 236606 c 0 0 0 l";

fn at(x: f32, y: f32, start: usize, end: usize) -> SlideLine {
    SlideLine {
        x,
        baseline: y,
        width: 76.5,
        start,
        end,
        em: 10.91,
        ..Default::default()
    }
}

#[test]
fn editable_title_and_section_have_no_placed_furniture() {
    let input = concat!(
        "slide-start 3000 screen\n10 10 0 0 0 normal second Boadilla seagull dot ptex\n|frame\n",
        "slide-title-end 0 \n\n|\nslide-source 0 center\n\n|\ncover-start 0 \n\n|\n",
        "cover-field 0 cover\nShort] title\n|title\nparagraph 0 \n\n|\ntext 0 \n\n|A & B\n",
        "cover-field 0 cover\n\n|subtitle\nparagraph 0 \n\n|\ntext 0 \n\n|Part one\n",
        "cover-field 1000 cover\n\n|subtitle\nparagraph 0 \n\n|\ntext 0 \n\n|Part two\n",
        "cover-end 0 \n\n|\nslide-end 0 \n\n|\n",
        "slide-start 3000 screen\n10 10 0 0 0 normal second Boadilla seagull dot ptex\n|frame\n",
        "slide-section 0 \nNotes\n|Notes & examples\nslide-title-end 0 \n\n|\n",
        "slide-source 0 center\n\n|\nsection-page 0 \n\n|\nslide-end 0 \n\n|\n",
    );
    let tex = export(input).unwrap();
    let (head, body) = tex.split_once(r"\begin{document}").unwrap();
    assert!(head.contains(r"\title[{Short] title}]{A \& B}"));
    assert!(head.contains("\\subtitle{Part one\\\\[1ex]\n  Part two}"));
    assert!(head.contains(r"\date{}"));
    assert!(body.contains(r"\titlepage") && body.contains(r"\insertsectionhead"));
    assert!(body.contains(r"\section[Notes]{Notes \& examples}"));
    assert!(!tex.contains(r"\yuAt"));
    for broken in ["input", "begin", "title\\end"] {
        assert!(export(&input.replace("|title\n", &format!("|{broken}\n"))).is_err());
    }
}

#[test]
fn beamer_uses_live_author_year_fields_and_description_labels() {
    let input = concat!(
        "slide-start 1 \n\n|\nslide-title-end 1 \n\n|\nslide-flow 0 center\n\n|0.95\n",
        "text 0 \n\n|See \nref 0 tex-bib\nbib-book\n|byline\ntext 0 \n\n| and \n",
        "text 0 citep\n\n|[\nref 0 tex-bib\nbib-book\n|\ntext 0 citep\n\n|]\n",
        "list-start 0 \n\n|description\nlist-spacing 0 itemsep-mm\n300\n|normal\n",
        "list-label 0 explicit\n\n|[Title]\ntext 0 \n\n|Details.\nlist-end 0 \n\n|\n",
        "references-start 0 author-year-square\n0\n|Writer(2024)\nparagraph 0 \n\n|\n",
        "text 0 \n\n|[\ncaption 0 tex-bib\nbib-book\n|Writer(2024)\ntext 0 \n\n|] \n",
        "text 0 \n\n|A book.\nreferences-end 0 \n\n|\nslide-end 0 \n\n|\n"
    );
    let tex = export(input).unwrap();
    for part in [
        r"\usepackage[round]{natbib}",
        r"\bibpunct{[}{]}{,}{a}{}{,}",
        r"[\citeauthor{book}]",
        r"\citep{book}",
        r"\begin{description}",
        r"\setlength{\itemsep}{0.3mm}",
        r"\item[{[Title]}]",
        r"\bibitem[Writer(2024)]{book}",
    ] {
        assert!(tex.contains(part), "missing {part} in {tex}");
    }
    assert!(!tex.contains(r"\setbeamertemplate{bibliography item}[text]"));
    let round = export(&input.replace("author-year-square", "author-year")).unwrap();
    assert!(!round.contains(r"\bibpunct"));
    // The output of a byline starts with '[' although its source
    // span is a reference. It must not become an optional list label.
    let byline = input.replace(
        "list-label 0 explicit\n\n|[Title]\n",
        "list-label 0 \n\n|\nref 0 tex-bib\nbib-book\n|byline\n",
    );
    let tex = export(&byline).unwrap();
    assert!(
        tex.contains(r"\item {}[\citeauthor{book}]Details."),
        "{tex}"
    );
}

#[test]
fn beamer_columns_do_not_share_display_paragraph_state() {
    let input = concat!(
        "slide-start 1 \n\n|\nslide-title-end 1 \n\n|\nslide-source 0 center\n\n|\n",
        "column-group 0 T\n0\n|text\ncolumn-ratio 0 \n\n|32768\n",
        "paragraph 0 \n\n|\ndisplay 1 \n\n|<mi>x</mi>\n",
        "column-ratio 0 \n\n|32768\nparagraph 0 \n\n|\ntext 0 \n\n|Heading\n",
        "skip 5978 skip\nmedskip\n|\nparagraph 0 \n\n|\ntext 0 \n\n|Body\n",
        "columns-end 0 \n\n|\nparagraph 0 \n\n|\ntext 0 \n\n|Outside\nslide-end 1 \n\n|\n"
    );
    let tex = export(input).unwrap();
    let lines = tex.lines().map(str::trim).collect::<Vec<_>>().join("\n");
    assert!(lines.contains("Heading\n\\medskip\n\nBody"), "{tex}");
    assert!(lines.contains("\\end{columns}\nOutside"), "{tex}");
    for (key, command) in [("m", r"\centering"), ("e", r"\raggedleft")] {
        let aligned = input.replace(
            "paragraph 0 \n\n|\ntext 0 \n\n|Heading",
            &format!("justification 0 \n\n|{key}\nparagraph 0 \n\n|\ntext 0 \n\n|Heading"),
        );
        let tex = export(&aligned).unwrap();
        let lines = tex.lines().map(str::trim).collect::<Vec<_>>().join("\n");
        assert!(
            lines.contains(&format!("{command}\nHeading\n\\medskip\n\nBody")),
            "{tex}"
        );
    }
    let explicit = export(&input.replace(
        "columns-end 0 \n\n|\n",
        "columns-end 0 \n\n|\nnew-par 0 \n\n|\n",
    ))
    .unwrap();
    let lines = explicit
        .lines()
        .map(str::trim)
        .collect::<Vec<_>>()
        .join("\n");
    assert!(lines.contains("\\end{columns}\n\nOutside"), "{explicit}");
}

#[test]
fn break_settings_cannot_inject_frame_options_and_fraction_is_bounded() {
    let input = concat!(
        "slide-start 1 \n\n|\nslide-title-end 1 \n\n|\n",
        "slide-flow 0 top\nplain\n|0.88\ntext 0 \n\n|First\nslide-break 1 \n\n|\ntext 0 \n\n|Last\nslide-end 1 \n\n|\n"
    );
    let tex = export(input).unwrap();
    assert!(tex.contains(r"\begin{frame}[allowframebreaks=0.88,t,plain]"));
    assert!(tex.contains(r"\framebreak"));
    for invalid in ["0", "-0.3", "1.05", "NaN", "0.9,b", "1]"] {
        assert!(export(&input.replace("0.88", invalid)).is_err());
    }
}

#[test]
fn paragraphs_in_a_panel_use_their_own_baselines_and_fall_back_together() {
    let input = format!(
        concat!(
            "slide-start 1 \n\n|\nslide-title-end 1 \n\n|\n",
            "place-start 1 \n\n|25 0 403 255 false\n",
            "paragraph 1 layout\nslide-v1 {}\n|\ntext 1 \n\n|Title\n",
            "paragraph 1 layout\nslide-v1 {}\n|\ntext 1 \n\n|Detail\n",
            "place-end 1 \n\n|\nslide-end 1 \n\n|\n"
        ),
        FLOW, FLOW
    );
    let first = at(31., 73., 0, 5);
    let last = at(32., 90., 0, 6);
    let tex = placed(&input, &[(FLOW, &[first.clone()]), (FLOW, &[last])]).unwrap();
    assert!(tex.contains(r"\yuAt{31.000}{73.000}"), "{tex}");
    assert!(tex.contains(r"\yuAt{32.000}{90.000}"), "{tex}");
    let fallback = placed(&input, &[(FLOW, &[first]), (FLOW, &[])]).unwrap();
    assert!(!fallback.contains(r"\yuAt{31.000}"));
    assert!(fallback.contains("Title") && fallback.contains("Detail"));
}

#[test]
fn slide_figures_use_the_measured_row_and_validate_the_filename() {
    let source = format!(
        "slide-start 1 \n\n|\nslide-title-end 1 \n\n|\ngraphic 1 layout\nslide-v1 {FLOW}\n|60 0 0 0 0 chart.png\nparagraph 1 layout\nslide-v1 {FLOW}\n|\ntext 1 \n\n|Caption\nslide-end 1 \n\n|\n"
    );
    let mut figure = at(34., 115., 0, 3);
    figure.depth = 1.5;
    let lines = [figure, at(51., 134., 0, 7)];
    let tags = [(FLOW, &lines[..1]), (FLOW, &lines[1..])];
    let tex = placed(&source, &tags).unwrap();
    let (above, below) = tex
        .split_once(r"\includegraphics[width=76.500bp]{chart.png}")
        .unwrap();
    assert!(above.contains(r"\yuAt{34.000}{116.500}"), "{above}");
    assert!(
        below.contains(r"\yuAt{51.000}{134.000}") && below.contains("Caption"),
        "{below}"
    );
    assert!(placed(&source.replace("chart.png", "../chart.png"), &tags).is_err());
    assert!(placed(&source.replace("chart.png", "bad{file}.png"), &tags).is_err());
}

#[test]
fn measured_rows_consume_hard_breaks_only_in_the_gap_between_lines() {
    let input = format!(
        "slide-start 1 \n\n|\nslide-title-end 1 \n\n|\nparagraph 1 layout\nslide-v1 {FLOW}\n|\ntext 1 \n\n|春夏\nline-break 1 \n\n|\ntext 1 \n\n|秋冬\nslide-end 1 \n\n|\n"
    );
    let lines = [at(23.5, 88.2, 0, 6), at(23.5, 102.8, 7, 13)];
    let tex = placed(&input, &[(FLOW, &lines)]).unwrap();
    assert!(tex.contains(r"\yuAt{23.500}{88.200}"), "{tex}");
    assert!(tex.contains(r"\yuAt{23.500}{102.800}"));
    for text in ["春夏", "秋冬"] {
        assert_eq!(tex.matches(text).count(), 1);
    }
    let spaced = input.replace("line-break 1 \n\n|", "line-break 1 \n\n|2 pt");
    let safe = placed(&spaced, &[(FLOW, &lines)]).unwrap();
    assert!(!safe.contains(r"\yuAt{23.500}"));
    assert!(safe.contains(r"\\[2pt]"), "{safe}");
    for bad in [
        vec![at(23.5, 88.2, 0, 13)],
        vec![at(23.5, 88.2, 0, 6), at(23.5, 102.8, 6, 13)],
    ] {
        let safe = placed(&input, &[(FLOW, &bad)]).unwrap();
        assert!(!safe.contains(r"\yuAt{23.500}"));
        assert!(safe.contains(r"\newline"), "{safe}");
    }
}

#[test]
fn measured_rows_cut_only_at_utf8_boundaries_and_never_drop_text() {
    let input = format!(
        "slide-start 1 \n\n|\nslide-title-end 1 \n\n|\nparagraph 1 layout\nslide-v1 {FLOW}\n|\nslide-style 11 \n\n|91 80 4\ntext 1 \n\n|春夏 秋冬\nslide-end 1 \n\n|\n"
    );
    let lines = [at(23.5, 88.2, 0, 6), at(23.5, 102.8, 7, 13)];
    let tex = placed(&input, &[(FLOW, &lines)]).unwrap();
    assert!(tex.contains(r"\yuAt{23.500}{88.200}{76.500}"));
    assert!(tex.contains(r"\yuAt{23.500}{102.800}{76.500}"));
    assert!(tex.contains(r"\color[RGB]{91,80,4}春夏"));
    assert!(tex.contains(r"\color[RGB]{91,80,4}秋冬"));
    for (end, start) in [(3, 7), (5, 5), (6, 3), (7, 10)] {
        let bad = [at(23.5, 88.2, 0, end), at(23.5, 102.8, start, 13)];
        let safe = placed(&input, &[(FLOW, &bad)]).unwrap();
        assert!(safe.contains("春夏 秋冬"), "{safe}");
        assert!(!safe.contains(r"\yuAt{23.500}"));
    }
    for tags in [
        vec![("other", &lines[..])],
        vec![(FLOW, &lines[..]), (FLOW, &lines[..])],
    ] {
        let safe = placed(&input, &tags).unwrap();
        assert!(safe.contains("春夏 秋冬"));
        assert!(safe.contains(r"\def\yuInset{56bp}"));
    }
}

#[test]
fn styled_runs_stay_in_their_panel_across_lines_and_measured_boxes() {
    let input = format!(
        "slide-start 1 \n\n|\nslide-title-end 1 \n\n|\nparagraph 1 layout\nslide-v1 {FLOW}\n|\n\
         text 1 \n\n|前\ninline-rule 0 rule\nstrong\n|\ninline-rule 0 rule\nemph\n|\n\
         text 1 \n\n|春夏 秋冬\ninline-rule 0 rule\nend\n|\n\
         text 1 \n\n|。\ninline-rule 0 rule\nend\n|\ntext 1 \n\n|後\nslide-end 1 \n\n|\n"
    );
    let mut first = at(20., 85., 0, 9);
    first.anchors = vec![(3, 9.), (6, 18.)];
    let lines = [first, at(20., 96., 10, 22)];
    let tex = placed(&input, &[(FLOW, &lines)]).unwrap();
    let (_, body) = tex.split_once(r"\begin{document}").unwrap();
    let (top, bottom) = body.split_once(r"\yuAt{20.000}{96.000}").unwrap();
    assert!(top.contains(r"\yuAt{20.000}{85.000}"));
    assert!(top.contains(r"\textbf{\emph{春}}") && top.contains(r"\textbf{\emph{夏}}"));
    assert!(bottom.contains(r"\textbf{\emph{秋冬}}"));
    assert!(bottom.contains(r"\textbf{。}"));
    assert_eq!(body.matches("後").count(), 1);
    assert!(!body.contains(r"\yuParagraph{") && !body.contains(r"\textbf{後}"));
    for line in body.lines().filter(|s| s.contains(r"\yuAt{")) {
        assert_eq!(line.matches('{').count(), line.matches('}').count());
    }
}

#[test]
fn a_wrapped_path_keeps_its_font_and_measured_baselines() {
    let input = format!(
        "slide-start 1 \n\n|\nslide-title-end 1 \n\n|\nparagraph 1 layout\nslide-v1 {FLOW}\n|\ntext 1 literal\n\n|src/式_1.py\nslide-end 1 \n\n|\n"
    );
    let lines = [at(25., 62., 0, 4), at(25., 76., 4, "src/式_1.py".len())];
    let tex = placed(&input, &[(FLOW, &lines)]).unwrap();
    assert!(tex.contains(r"\yuAt{25.000}{62.000}"));
    assert!(tex.contains(r"\yuAt{25.000}{76.000}"));
    assert!(tex.contains(r"\texttt{src/}"));
    assert!(tex.contains(r"\texttt{式\_1.py}"));
    let bad = [at(25., 62., 0, 5), at(25., 76., 5, "src/式_1.py".len())];
    let safe = placed(&input, &[(FLOW, &bad)]).unwrap();
    assert!(safe.contains(r"\texttt{src/式\_1.py}"));
}

#[test]
fn a_wrapped_typewriter_paragraph_stays_on_its_measured_rows() {
    let input = format!(
        "slide-start 1 \n\n|\nslide-title-end 1 \n\n|\nparagraph 1 layout\nslide-v1 {FLOW}\n|\ntext 1 typewriter\n\n|paper_ref --test 資料\nslide-end 1 \n\n|\n"
    );
    let lines = [
        at(25., 92., 0, 9),
        at(25., 104., 10, "--test 資料".len() + 10),
    ];
    let tex = placed(&input, &[(FLOW, &lines)]).unwrap();
    let body = tex.split_once(r"\begin{document}").unwrap().1;
    assert!(!body.contains(r"\yuParagraph{"), "{body}");
    let (one, two) = body.split_once(r"\yuAt{25.000}{104.000}").unwrap();
    assert!(one.contains(r"\yuAt{25.000}{92.000}"));
    assert!(one.contains(r"\texttt{paper\_ref}"));
    assert!(two.contains(r"\texttt{-{}-test 資料}"));
    assert!(!body.contains(r"\nolinkurl"));
}

#[test]
fn operators_inside_one_inline_do_not_displace_the_following_run() {
    let input = format!(
        "slide-start 1 \n\n|\nslide-title-end 1 \n\n|\nparagraph 1 layout\nslide-v1 {FLOW}\n|\ntext 1 \n\n|式\ninline 1 \n\n|<mrow><mi>x</mi><mo>+</mo><mi>y</mi></mrow>\ntext 1 \n\n|を使う\nslide-end 1 \n\n|\n"
    );
    let mut line = at(20., 62., 0, 21);
    line.inline_cuts = vec![6, 9];
    line.anchors = vec![(3, 11.), (6, 19.), (9, 27.), (12, 35.)];
    let tex = placed(&input, &[(FLOW, &[line])]).unwrap();
    assert!(tex.contains(r"\makebox[24.000bp][l]"), "{tex}");
    assert_eq!(tex.matches("を使う").count(), 1);
}

#[test]
fn measured_break_inside_a_formula_keeps_both_sides_and_the_next_run() {
    let input = format!(
        "slide-start 1 \n\n|\nslide-title-end 1 \n\n|\nparagraph 1 layout\nslide-v1 {FLOW}\n|\ninline 1 \n\n|<mrow><mi>x</mi><mo>=</mo><msup><mi>y</mi><mn>2</mn></msup></mrow>\ntext 1 \n\n|です\nslide-end 1 \n\n|\n"
    );
    let mut line = at(20., 62., 0, 6);
    line.inline_cuts = vec![3, 6];
    let second = at(30., 74., 6, 15);
    let tex = placed(&input, &[(FLOW, &[line.clone(), second])]).unwrap();
    assert!(tex.contains(r"\yuAt{20.000}{62.000}"), "{tex}");
    assert!(tex.contains(r"\yuAt{30.000}{74.000}"), "{tex}");
    assert_eq!(tex.matches("x =").count(), 1);
    assert_eq!(tex.matches("y^{2}").count(), 1);
    assert_eq!(tex.matches("です").count(), 1);
    let quotient = input.replace("</msup>", "</msup><mo>/</mo><mi>d</mi>");
    let divided = placed(&quotient, &[(FLOW, &[line.clone(), at(30., 74., 6, 15)])]).unwrap();
    assert!(divided.contains(r"\yuAt{30.000}{74.000}"), "{divided}");
    assert_eq!(divided.matches("y^{2} / d").count(), 1);
    line.end = 3;
    let before = placed(&input, &[(FLOW, &[line.clone(), at(30., 74., 3, 15)])]).unwrap();
    assert!(before.contains(r"\yuAt{30.000}{74.000}"));
    assert_eq!(before.matches("= y^{2}").count(), 1);
    // A cut inside a slot must retain the original unsplit expression.
    line.end = 4;
    let fallback = placed(&input, &[(FLOW, &[line, at(30., 74., 4, 15)])]).unwrap();
    assert!(!fallback.contains(r"\yuAt{20.000}"));
    assert!(fallback.contains("x = y^{2}"));
}

#[test]
fn colors_panels_and_strip_keep_their_order_across_pauses() {
    use yu_core::typeset::pdf::mixed::SlideLayer;
    let footer = "ipa 8000 9500 512 250697 left strip -480";
    let input = format!(
        concat!(
            "slide-start 1 \n\n|\nslide-title-end 1 \n\n|\n",
            "statement-end 1 layout\nslide-fill 14 26 32 top 1900 90 80 70 progress 1 2 13 23 33\n|\n",
            "paragraph 1 layout\nslide-v1 {}\n|\nslide-style 11 \n\n|40 202 206\ntext 1 \n\n|First\n",
            "slide-pause 1 \n\n|\nparagraph 1 layout\nslide-v1 {}\n|\ntext 1 \n\n|Later\n",
            "place-start 1 \n\n|25 0 403 255 false\nparagraph 1 layout\nslide-v1 {}\n|\n",
            "text 1 \n\n|Footer & 1/2\nplace-end 1 \n\n|\nslide-end 1 \n\n|\n"
        ),
        FLOW, FLOW, footer
    );
    let mut first = at(30., 62., 0, 5);
    first.layer = Some(SlideLayer {
        x: 25.,
        y: 51.,
        width: 100.,
        height: 16.,
        radii: [4., 0.],
        ink: [4, 9, 3],
        transition: Some([33, 44, 55]),
    });
    let tex = placed(
        &input,
        &[
            (FLOW, &[first]),
            (FLOW, &[at(30., 90., 0, 5)]),
            (footer, &[at(25.512, 250.697, 0, 12)]),
        ],
    )
    .unwrap();
    assert!(tex.contains(r"\yuPaint{360.00000}{1.90000}{13,23,33}"));
    assert_eq!(tex.matches(r"\yuBand{25.000}").count(), 16);
    assert!(tex.find(r"\yuPanelFill{25.000}").unwrap() < tex.find("First").unwrap());
    let step = tex.split_once(r"\only<2->{%").unwrap().1;
    let (revealed, running) = step.split_once("\n  }%").unwrap();
    assert!(revealed.contains("Later") && !revealed.contains("Footer"));
    assert!(running.contains(r"Footer \& 1/2"));
}

#[test]
fn positioned_export_checks_untrusted_markup_and_ams_labels() {
    let input = format!(
        concat!(
            "slide-start 1 \n\n|\nslide-title-end 1 \n\n|\nparagraph 1 layout\nslide-v1 {}\n|\n",
            "slide-style 11 \n\n|20 80 70\ntext 1 \n\n|\\input{{evil}} & 50%\n",
            "display 1 layout\nslide-v1 {}\n|<mrow><mi>x</mi><label>ok</label></mrow>\n",
            "slide-end 1 \n\n|\n"
        ),
        FLOW, FLOW
    );
    let mut display = at(20., 88., 0, 3);
    display.display = Some([12., 82., 412.]);
    let tex = placed(
        &input,
        &[(FLOW, &[at(20., 62., 0, 18)]), (FLOW, &[display])],
    )
    .unwrap();
    assert!(!tex.contains(r"\input{evil}"));
    assert!(tex.contains(r"\textbackslash{}input\{evil\} \& 50\%"));
    assert_eq!(tex.matches(r"\label{ok}").count(), 1);
    assert!(tex.contains(r"\begin{equation}"));
    assert!(export(&input.replace("20 80 70", r"20 80 70 \input{evil}")).is_err());
    assert!(export(&input.replace("20 80 70", "20 80 256")).is_err());
}

#[test]
fn semantic_frames_keep_text_math_and_graphics_editable() {
    let tex = convert(&[
        ("slide-start", ""),
        ("paragraph", ""),
        ("text", "式 & 図"),
        ("slide-title-end", ""),
        ("place-start", "420 90 240 180 true"),
        ("sketch", "5000 3200 52 35 2600 3200 200 290 400 1230 2850"),
        ("place-end", ""),
        ("paragraph", ""),
        ("text", "点"),
        ("inline", "<mi>x</mi>"),
        ("display", "<mi>y</mi>"),
        ("slide-end", ""),
        ("slide-start", ""),
        ("text", "Overlay"),
        ("slide-title-end", ""),
        ("place-start", "32 72 100 30 false"),
        ("paragraph", ""),
        ("text", r"\end{frame}"),
        ("place-end", ""),
        ("slide-end", ""),
    ])
    .unwrap();
    assert!(tex.starts_with("% !TeX program = xelatex\n\\documentclass[aspectratio=169]{beamer}"));
    assert!(tex.contains(r"\geometry{paperwidth=720bp,paperheight=405bp}"));
    assert_eq!(tex.matches(r"\begin{frame}").count(), 2);
    assert_eq!(tex.matches(r"\end{frame}").count(), 2);
    assert!(tex.contains(r"\frametitle{式 \& 図}"));
    assert!(tex.contains(r"\yuParagraph{点$ x $}"));
    assert!(tex.contains(r"\begin{equation*}"));
    assert!(tex.contains(r"\begin{tikzpicture}"));
    assert!(tex.contains(r"\begin{textblock*}{240bp}(420bp,90bp)"));
    assert!(tex.contains(r"\yuWindow{66}{270}{0}{388}"));
    assert_eq!(tex.matches(r"\yuWindow{").count(), 1);
    assert!(tex.contains(r"\begin{textblock*}{100bp}(32bp,72bp)"));
    assert!(tex.contains(r"\textbackslash{}end\{frame\}"));
}

#[test]
fn citations_share_an_index_across_frames() {
    let tex = convert(&[
        ("slide-start", ""),
        ("slide-title-end", ""),
        ("citation", "item"),
        ("slide-end", ""),
        ("slide-start", ""),
        ("slide-title-end", ""),
        ("catalogue", ""),
        ("work", "item\t[1]\tTitle"),
        ("slide-end", ""),
    ])
    .unwrap();
    assert!(tex.starts_with("% !TeX program = pdflatex"));
    assert!(tex.contains(r"\cite{"));
    assert!(tex.contains(r"\bibitem{"));
    assert_eq!(tex.matches(r"\begin{thebibliography}").count(), 1);
}

#[test]
fn invalid_slides_fail_without_silently_dropping_content() {
    for parts in [
        vec![("text", "Outside"), ("slide-start", "")],
        vec![("slide-start", ""), ("slide-end", "")],
        vec![("slide-start", ""), ("slide-title-end", "")],
    ] {
        assert!(convert(&parts).is_err());
    }
    for part in [
        ("place-start", "0 0 10 10 true"),
        ("place-end", ""),
        ("slide-start", ""),
        ("paragraph", "front"),
        ("section", "Title"),
        ("defer", "code"),
    ] {
        assert!(
            convert(&[
                ("slide-start", ""),
                ("slide-title-end", ""),
                part,
                ("slide-end", "")
            ])
            .is_err(),
            "{part:?}"
        );
    }
}

#[test]
fn pauses_inside_structured_lists_keep_one_environment_and_counter() {
    let input = concat!(
        "slide-start 1 \n\n|\nslide-title-end 1 \n\n|\nslide-source 0 center\n\n|\n",
        "list-start 0 \n\n|numbers\nparagraph 0 \n\n|\n",
        "list-label 0 \n\n|1.\ntext 0 \n\n|Red\nslide-pause 0 \n\n|\n",
        "paragraph 0 \n\n|\nlist-label 0 \n\n|2.\ntext 0 \n\n|Blue\n",
        "list-end 0 \n\n|\nslide-end 1 \n\n|\n"
    );
    let tex = export(input).unwrap();
    let (_, body) = tex.split_once(r"\begin{document}").unwrap();
    let lines = body.lines().map(str::trim).collect::<Vec<_>>().join("\n");
    assert!(
        lines.contains("\\begin{enumerate}\n\\item Red\n\\pause\n\\item Blue\n\\end{enumerate}"),
        "{tex}"
    );
    assert!(!body.contains(r"\yuAt") && !body.contains(r"\only"));
    let pause = "slide-pause 0 \n\n|\n";
    for broken in [
        input.replace("slide-source 0 center\n\n|", "slide-flow 0 center\n\n|0.95"),
        input.replace(pause, &pause.repeat(2)),
        input.replace("list-start 0", &format!("{pause}list-start 0")),
        input.replace("list-end 0", &format!("{pause}list-end 0")),
    ] {
        assert!(export(&broken).unwrap_err().contains("pause"));
    }
}

#[test]
fn pauses_share_one_frame_and_reserve_future_panels() {
    let tex = convert(&[
        ("slide-start", ""),
        ("paragraph", ""),
        ("text", "Steps"),
        ("slide-title-end", ""),
        ("text", "One"),
        ("slide-pause", ""),
        ("place-start", "420 100 200 100 true"),
        ("text", "Two"),
        ("place-end", ""),
        ("slide-pause", ""),
        ("text", "Three"),
        ("slide-end", ""),
    ])
    .unwrap();
    assert_eq!(tex.matches(r"\begin{frame}").count(), 1);
    // In the frame, the second step encloses a positioned text
    // block. The third is nested inside the main text block.
    assert!(
        tex.contains("\n  \\only<2->{%\n    \\begin{textblock*}")
            && tex.contains("\n    \\end{textblock*}\n  }%"),
        "{tex}"
    );
    assert!(
        tex.contains("\n    \\only<3->{%\n      \\yuParagraph{Three}\n    }%"),
        "{tex}"
    );
    assert!(tex.find("\\yuWindow{76}").unwrap() < tex.find("\\yuParagraph{One}").unwrap());
    for body in [
        vec![
            ("place-start", "10 10 80 80 true"),
            ("text", "One"),
            ("slide-pause", ""),
            ("text", "Two"),
            ("place-end", ""),
        ],
        vec![("slide-pause", ""), ("text", "One")],
        vec![("text", "One"), ("slide-pause", "")],
        vec![
            ("text", "One"),
            ("slide-pause", ""),
            ("slide-pause", ""),
            ("text", "Two"),
        ],
    ] {
        let mut parts = vec![("slide-start", ""), ("slide-title-end", "")];
        parts.extend(body);
        parts.push(("slide-end", ""));
        assert!(convert(&parts).unwrap_err().contains("pause"));
    }
}

#[test]
fn placed_image_keeps_a_relative_filename_and_fits_inside_the_panel() {
    let image = |name: &str| {
        convert(&[
            ("slide-start", ""),
            ("slide-title-end", ""),
            ("place-start", "42 55 240 180 false"),
            ("enter", ""),
            ("slide-image", name),
            ("leave", ""),
            ("place-end", ""),
            ("slide-end", ""),
        ])
    };
    let tex = image("図 1_A.png").unwrap();
    assert!(tex.contains(r"\begin{textblock*}{240bp}(42bp,55bp)"));
    assert!(
        tex.contains(r"\includegraphics[width=240bp,height=180bp,keepaspectratio]{図 1_A.png}")
    );
    assert!(image("a.b.JPEG").is_ok());
    for bad in [
        "../a.png",
        ".hidden.jpg",
        "a.png}%",
        r"x\input{a}.png",
        "x.eps",
    ] {
        assert!(image(bad).is_err(), "{bad}");
    }
    assert!(
        convert(&[
            ("slide-start", ""),
            ("slide-title-end", ""),
            ("place-start", "42 55 240 180 false"),
            ("text", "Other content"),
            ("slide-image", "a.png"),
            ("place-end", ""),
            ("slide-end", ""),
        ])
        .is_err()
    );
}

#[test]
fn beamer_dimensions_and_margins_govern_flow_and_placements() {
    let document = |format, rect| {
        convert(&[
            ("slide-format", format),
            ("slide-start", ""),
            ("text", "Heading"),
            ("slide-title-end", ""),
            ("paragraph", ""),
            ("text", "First line"),
            ("slide-pause", ""),
            ("place-start", rect),
            ("text", "Overlay"),
            ("place-end", ""),
            ("paragraph", ""),
            ("text", "Next line"),
            ("slide-end", ""),
        ])
    };
    let right = "303 40 150 215 true";
    let tex = document("beamer-169", right).unwrap();
    assert_eq!(tex, document("beamer-169\n|11 14 28 28", right).unwrap());
    assert!(tex.contains(r"\documentclass[aspectratio=169,11pt,t]{beamer}"));
    assert!(tex.contains(r"\geometry{paperwidth=160mm,paperheight=90mm}"));
    assert!(tex.contains(r"\begin{textblock*}{397bp}(28bp,8bp)"));
    assert!(tex.contains(r"\yuWindow{27}{255}{0}{275}"));
    assert!(tex.contains(r"\begin{textblock*}{150bp}(303bp,40bp)"));
    assert!(tex.contains(r"\only<2->"));
    let custom = document("beamer-169\n|10 13 25 31", right).unwrap();
    assert!(custom.contains(r"\documentclass[aspectratio=169,10pt,t]{beamer}"));
    assert!(custom.contains(r"\begin{textblock*}{397bp}(25bp,8bp)"));
    assert!(custom.contains(r"\yuWindow{29}{255}{0}{278}"));
    assert!(custom.contains(r"\fontsize{13pt}{16pt}"));
    let stock = "beamer-169\n|11 14 25 25 stock 498.897638 280.629921 4";
    let wide = document(stock, "0 0 498 280 false").unwrap();
    assert!(wide.contains(r"\geometry{paperwidth=498.897638bp,paperheight=280.629921bp}"));
    assert!(wide.contains(r"\def\yuBodyHeight{268bp}"));
    assert!(wide.contains(r"\begin{textblock*}{448bp}(25bp,8bp)"));
    assert!(document(stock, "1 0 498 280 false").is_err());
    let large = document("beamer-169\n|16 14 20 20 stock 500 300 15", right).unwrap();
    assert!(large.contains(r"\fontsize{16pt}{19.2pt}"));
    for bad in ["304 40 150 215 true", "303 41 150 215 true"] {
        assert!(document("beamer-169", bad).is_err());
    }
    for bad in [
        "other",
        "beamer-169\n|10 14 250 250",
        "beamer-169\n|11 14 28 28 \\input",
        "beamer-169\n|10 14 34",
        "beamer-169\n|10 14 1 1 stock NaN 255 4",
        "beamer-169\n|11 14 1 1 stock 453.54 255 247",
        "beamer-169\n|11 14 1 1 stock 453 255 4 extra",
    ] {
        assert!(document(bad, right).is_err());
    }
}

#[test]
fn stock_math_is_an_explicit_override_of_the_historical_classic_default() {
    let input = concat!(
        "slide-start 3000 screen\n10 10 51 51 179 normal roman default default default\n|\n",
        "slide-title-end 1 \n\n|\nstatement-end 1 layout\nbeamer-v1 11 c 28346 -\n|\n",
        "paragraph 1 \n\n|\ntext 1 \n\n|Body\nslide-end 1 \n\n|\n"
    );
    let original = export(input).unwrap();
    assert!(original.contains(r"\usefonttheme[onlymath]{serif}"));
    for option in ["sansmath", "ptex sansmath"] {
        let source = input.replace("default\n|", &format!("default {option}\n|"));
        let stock = export(&source).unwrap();
        assert!(!stock.contains(r"\usefonttheme"), "{stock}");
        assert!(!stock.contains(r"\setmathfont"), "{stock}");
    }
}

#[test]
fn boadilla_inherits_the_presentation_color_until_the_title_overrides_it() {
    let input = concat!(
        "slide-start 3000 screen\n10 10 51 51 179 normal roman Boadilla default default sansmath\n|frame\n",
        "text 1 \n\n|Study\nslide-title-end 1 \n\n|\nslide-source 0 center\n\n|\n",
        "paragraph 1 \n\n|\ntext 1 \n\n|Body\nslide-end 1 \n\n|\n"
    );
    for (theme, default_color, override_color) in [
        ("default", "51 51 179", "0 0 0"),
        ("seagull", "0 0 0", "51 51 179"),
    ] {
        let source = input.replace("Boadilla default", &format!("Boadilla {theme}"));
        let tex = export(&source.replace("51 51 179", default_color)).unwrap();
        assert!(tex.contains(r"\usetheme{Boadilla}"));
        assert!(!tex.contains("frameTitle"), "{tex}");
        let custom = export(&source.replace("51 51 179", override_color)).unwrap();
        assert!(custom.contains(r"\setbeamercolor{frametitle}{fg=frameTitle}"));
        assert!(custom.contains(&override_color.replace(' ', ",")));
    }
}

#[test]
fn boadilla_keeps_the_opentype_family_and_uses_its_own_quad() {
    let input = concat!(
        "slide-format 1 \n\n|beamer-169\n|8 10 7 7\n",
        "slide-start 3000 screen\n7.970112 7.970112 51 51 179 normal roman Boadilla default default mincho sansmath\n|frame\n",
        "text 1 \n\n|Tests\nslide-title-end 1 \n\n|\nslide-source 0 center\n\n|\n",
        "paragraph 1 \n\n|\ntext 1 \n\n|本文\nslide-end 1 \n\n|\n"
    );
    for (family, name) in [
        ("mincho", "HaranoAjiMincho-Regular"),
        ("medium", "HaranoAjiGothic-Medium"),
    ] {
        let out = export(&input.replace("mincho", family)).unwrap();
        let face = out
            .lines()
            .find(|s| s.starts_with(r"\setCJKsansfont"))
            .unwrap();
        assert!(face.ends_with(&format!("{{{name}.otf}}")), "{face}");
        assert!(face.contains("Scale=0.962216"));
        assert!(!out.contains(r"\setbeamersize"), "{out}");
    }
    let out = export(&input.replace("7.970112 7.970112", "24 32")).unwrap();
    assert!(out.contains(r"\setbeamersize{text margin left=24bp,text margin right=32bp}"));
}

#[test]
fn inline_slide_size_groups_text_and_math_and_ends_before_the_paragraph() {
    let input = concat!(
        "slide-format 1 \n\n|beamer-169\n|11 14 28 28\n",
        "slide-start 3000 screen\n28 28 51 51 179 normal roman default default default ptex\n|\n",
        "slide-title-end 1 \n\n|\nslide-source 0 center\n\n|\n",
        "slide-size 0 \n\n|11\nparagraph 1 \n\n|\n",
        "slide-style 11 \n\n|0 0 0\ntext 1 \n\n|Main\n",
        "slide-style 8 \n\n|0 0 0\ntext 1 \n\n|Source \n",
        "slide-style 8 \n\n|0 0 0\ninline 1 \n\n|<mi>x</mi>\n",
        "slide-style 11 \n\n|0 0 0\ntext 1 \n\n|End\n",
        "slide-end 1 \n\n|\n"
    );
    let tex = export(input).unwrap();
    assert!(tex.contains(r"Main{\scriptsize Source $ x $}End"), "{tex}");
    assert!(export(&input.replace("slide-style 8", "slide-style 73")).is_err());
    let link = input
        .replace("text 1 \n\n|Source ", "text 1 text-link\nsec:key\n|Source ")
        .replace(
            "slide-style 8 \n\n|0 0 0\ninline 1 \n\n",
            "slide-style 11 \n\n|0 0 0\ninline 1 text-link\nsec:key\n",
        );
    let tex = export(&link).unwrap();
    assert_eq!(tex.matches(r"\hyperref[").count(), 1, "{tex}");
    assert!(tex.contains(r"]{Source {\normalsize $ x $}}"), "{tex}");
    let glue = input.replace(
        "inline 1 \n\n",
        "glue 1 \n\n|1000 0 0 1 0 0 1\nslide-style 8 \n\n|0 0 0\ninline 1 \n\n",
    );
    let tex = export(&glue).unwrap();
    assert!(
        tex.contains(r"Main{\scriptsize Source \quad $ x $}End"),
        "{tex}"
    );
}

#[test]
fn slide_sizes_follow_the_document_class() {
    use super::size_command;
    assert_eq!(size_command(17, 12), r"\Large");
    assert_eq!(size_command(17, 11), r"\LARGE");
    assert_eq!(size_command(17, 9), r"\Huge");
    assert_eq!(size_command(14, 8), r"\huge");
    assert!(size_command(6, 10).starts_with(r"\fontsize{6pt}"));
    assert!(size_command(9, 8).starts_with(r"\fontsize{9pt}"));
}

#[test]
fn flowing_ptex_uses_the_dvi_driver_without_replacing_other_japanese_faces() {
    let input = concat!(
        "slide-format 1 \n\n|beamer-169\n|11 14 28 28\n",
        "slide-start 3000 screen\n28.346457 28.346457 51 51 179 normal roman default default default ptex\n|\n",
        "text 1 \n\n|測度\nslide-title-end 1 \n\n|\nslide-source 0 center\n\n|\n",
        "paragraph 1 \n\n|\ntext 1 \n\n|標準の Beamer\nslide-end 1 \n\n|\n",
    );
    for face in ["ptex", "ptex sansmath"] {
        let tex = export(&input.replace("ptex", face)).unwrap();
        assert!(tex.starts_with("% !TeX program = uplatex\n"), "{tex}");
        assert!(tex.lines().nth(1).unwrap().contains("dvipdfmx"), "{tex}");
        assert!(tex.contains(r"\usepackage{pxjahyper}"));
        assert!(!tex.contains("xeCJK") && !tex.contains("lmodern"), "{tex}");
        assert!(tex.contains(r"\begin{frame}"));
    }
    for face in ["mincho", "medium"] {
        let tex = export(&input.replace("ptex", face)).unwrap();
        assert!(tex.starts_with("% !TeX program = xelatex\n"), "{tex}");
        assert!(tex.contains(r"\usepackage{xeCJK}"));
        assert!(!tex.contains("dvipdfmx") && !tex.contains("pxjahyper"));
    }
}

#[test]
fn stock_frames_use_beamer_defaults_and_preserve_real_overrides() {
    let input = concat!(
        "slide-format 1 \n\n|beamer-169\n|9 11 28 28\n",
        "slide-start 3000 screen\n28.346457 28.346457 51 51 179 normal roman default default default sansmath\n|\n",
        "text 1 \n\n|Products\nslide-title-end 1 \n\n|\nslide-source 0 center\n\n|\n",
        "paragraph 1 \n\n|\ntext 1 \n\n|Body\n",
        "display 1 \n\n|<mi>x</mi>\nslide-end 1 \n\n|\n"
    );
    let tex = export(input).unwrap();
    assert!(
        tex.contains(r"\documentclass[aspectratio=169,9pt]{beamer}"),
        "{tex}"
    );
    assert!(tex.contains(r"\begin{frame}{Products}"), "{tex}");
    assert!(tex.contains(r"\begin{equation*}"));
    for redundant in [
        r"\geometry{",
        r"\yuAt",
        "textblock",
        "lmodern",
        "frameTitle",
        "text margin",
        "\n\n\n",
    ] {
        assert!(!tex.contains(redundant), "{tex}");
    }
    // Beamer exposes \insertaspectratio to the theme. A geometry
    // override only changes the media box, not this class property.
    for (ratio, w, h) in [
        (43, 128., 96.),
        (32, 135., 90.),
        (54, 125., 100.),
        (141, 148.5, 105.),
        (149, 140., 90.),
        (169, 160., 90.),
        (1610, 160., 100.),
        (2013, 140., 91.),
    ] {
        let stock = format!("28 28 stock {:.6} {:.6} 8", w * 72. / 25.4, h * 72. / 25.4);
        let output = export(&input.replace("28 28\n", &format!("{stock}\n"))).unwrap();
        assert!(
            output.contains(&format!(
                r"\documentclass[aspectratio={ratio},9pt]{{beamer}}"
            )),
            "{output}"
        );
        assert!(!output.contains(r"\geometry{"), "{output}");
    }
    let custom_size = export(&input.replace("28 28\n", "28 28 stock 400 300 8\n")).unwrap();
    assert!(custom_size.contains(r"\geometry{paperwidth=400.000000bp,paperheight=300.000000bp}"));
    let custom = export(
        &input
            .replace("center\n\n|", "top\nplain\n|")
            .replace("28.346457 28.346457 51 51 179", "24 32 90 21 80"),
    )
    .unwrap();
    assert!(custom.contains(r"\begin{frame}[t,plain]{Products}"));
    assert!(custom.contains(r"\definecolor{frameTitle}{RGB}{90,21,80}"));
    assert!(custom.contains(r"\setbeamersize{text margin left=24bp,text margin right=32bp}"));
}

#[test]
fn forward_frame_links_survive_layout_metadata_and_pauses() {
    let tex = export(concat!(
        "slide-start 1 \n\n|\nslide-title-end 1 \n\n|\n",
        "paragraph 1 \n\n|\nauto-ref 1 \n\n|second\npage 1 \nsecond\n|8888\n",
        "slide-pause 1 \n\n|\nparagraph 1 \n\n|\ntext 1 \n\n|Step\nslide-end 1 \n\n|\n",
        "slide-start 1 \n\n|\nslide-title-end 1 \n\n|\n",
        "statement-end 1 layout\nbeamer-v1 11 c 28346 -\n|\nslide-label 1 \n\n|second\n",
        "paragraph 1 \n\n|\ntext 1 \n\n|Body\nslide-end 1 \n\n|\n"
    ))
    .unwrap();
    assert!(
        tex.contains(r"\ref{second}\hyperref[second]{\pageref*{second}}"),
        "{tex}"
    );
    assert!(tex.contains(r"\label{second}"));
    assert!(
        convert(&[
            ("slide-start", ""),
            ("slide-title-end", ""),
            ("slide-label", "same"),
            ("slide-label", "same"),
            ("text", "Body"),
            ("slide-end", "")
        ])
        .is_err()
    );
}

#[test]
fn structured_frame_links_use_numbers_without_the_title_or_nested_links() {
    let input = concat!(
        "slide-start 1 \n\n|\ntext 1 \n\n|Results & discussion\nslide-title-end 1 \n\n|\n",
        "slide-source 0 center\n\n|\nslide-label 1 \n\n|first\n",
        "paragraph 1 \n\n|\ntext 1 \n\n|See \nauto-ref 1 \n\n|next\n",
        "slide-pause 1 \n\n|\nparagraph 1 \n\n|\npage 1 \nnext\n|8888\nslide-end 1 \n\n|\n",
        "slide-start 1 \n\n|\ntext 1 \n\n|More\nslide-title-end 1 \n\n|\n",
        "slide-source 0 center\n\n|\nslide-label 1 \n\n|next\n",
        "paragraph 1 \n\n|\ntext 1 \n\n|Back: \nauto-ref 1 \n\n|first\n",
        "page 1 \nfirst\n|8888\npage 1 page-number\nfirst\n|888\nslide-end 1 \n\n|\n"
    );
    for source in [
        input.to_owned(),
        input.replace(
            "slide-source 0 center\n\n|\nslide-label 1 \n\n|next",
            "slide-flow 0 center\n\n|0.95\nslide-label 1 \n\n|next",
        ),
    ] {
        let tex = export(&source).unwrap();
        assert!(tex.contains(r"See \ref{next}"), "{tex}");
        assert!(tex.contains(r"\hyperref[next]{\pageref*{next}}"), "{tex}");
        assert!(
            tex.contains(r"Back: \ref{first}\hyperref[first]{\pageref*{first}}\pageref*{first}"),
            "{tex}"
        );
        assert_eq!(tex.matches(r"\hyperref[").count(), 2);
    }
}

#[test]
fn measured_table_preserves_rows_spans_and_a_following_paragraph() {
    use yu_core::typeset::pdf::mixed::{
        Alignment, SlideCell, SlideTable,
        japanese::imported::{self, Rule},
    };
    let (spec, columns) =
        imported::table("measured 200 1 11 1 0 6 0 0.4 1 1 overlap 30mm,X").unwrap();
    let first = SlideCell {
        row: 1,
        column: 0,
        span: 1,
        side: None,
        stack: false,
        before: Rule::Top,
        after: Rule::Middle,
        grid_strokes: 1,
        gap: 0.,
        space_after: 1.5,
    };
    let stack = SlideCell {
        column: 1,
        side: Some(Alignment::Right),
        stack: true,
        ..first
    };
    let last = SlideCell {
        row: 2,
        span: 2,
        side: Some(Alignment::Left),
        before: Rule::None,
        after: Rule::Bottom,
        gap: 2.,
        ..first
    };
    let mut top = at(31., 73., 0, 3);
    use yu_core::typeset::pdf::mixed::SlideLayer;
    let panel = SlideLayer {
        x: 22.,
        y: 58.,
        width: 220.,
        height: 49.,
        ink: [10, 17, 24],
        radii: [3., 3.],
        transition: None,
    };
    top.layer = Some(panel);
    top.rules.push(SlideLayer {
        x: 24.,
        radii: [0.; 2],
        width: 1.,
        ..panel
    });
    top.rules.push(SlideLayer {
        x: 31.,
        radii: [0.; 2],
        height: 0.4,
        ..panel
    });
    top.table = Some(Box::new(SlideTable {
        x: 31.,
        y: 64.,
        width: 200.,
        em: 10.95 * 72. / 72.27,
        leading: 13.55,
        spec,
        columns,
        cells: vec![first, stack, stack, last],
    }));
    let tag = format!("{FLOW} cell 1 1 0 top mid 11 1 0 6 0 0.4 1 1 overlap 30mm,X");
    let label = at(113., 73., 0, 3);
    let mut body = String::from("slide-start 1 \n\n|\nslide-title-end 1 \n\n|\n");
    for (style, text) in [
        (&tag[..], "A&B"),
        (&tag, "one"),
        (&tag, "two"),
        (&tag, "all"),
        (FLOW, "end"),
    ] {
        writeln!(body, "paragraph 1 layout\nslide-v1 {style}\n|").unwrap();
        if text == "A&B" {
            body.push_str("inline-rule 0 rule\nstrong\n|\n");
        }
        if style != FLOW {
            body.push_str("slide-style 9 \n\n|36 55 70\n");
        }
        writeln!(body, "text 1 \n\n|{text}").unwrap();
        if text == "A&B" {
            body.push_str("inline-rule 0 rule\nend\n|\n");
        }
    }
    body.push_str("slide-end 1 \n\n|\n");
    let tex = placed(
        &body,
        &[
            (&tag, &[top]),
            (&tag, &[label.clone()]),
            (&tag, &[label.clone()]),
            (&tag, &[label.clone()]),
            (FLOW, &[label]),
        ],
    )
    .unwrap();
    for expected in [
        r"\begin{textblock*}{200.0000bp}(31.0000bp,64.0000bp)",
        r"\fontsize{9.000pt}{13.55000bp}",
        r"\color[RGB]{36,55,70}",
        r"\begin{tabularx}{\linewidth}{@{}p{85.0390bp}X@{}}",
        r"\toprule",
        r"\textbf{A\&B} & \shortstack[r]{one \\ two} \\",
        r"\midrule",
        r"\addlinespace[1.5000bp]",
        r"\multicolumn{2}{@{}l@{}}{all} \\[2.0000bp]",
        r"\bottomrule",
        r"\end{tabularx}",
        r"\yuAt{113.000}{73.000}",
    ] {
        assert!(tex.contains(expected), "missing {expected} in {tex}");
    }
    assert_eq!(tex.matches(r"\yuAt{").count(), 1, "{tex}");
    assert_eq!(tex.matches(r"A\&B").count(), 1, "{tex}");
    let at = tex.find(r"\begin{tabularx}").unwrap();
    assert!(tex.find(r"\yuPanelFill{22.000}").unwrap() < at);
    assert!(tex.find(r"\yuBand{24.000}").unwrap() < at);
    assert!(!tex.contains(r"\yuBand{31.000}"));
}
