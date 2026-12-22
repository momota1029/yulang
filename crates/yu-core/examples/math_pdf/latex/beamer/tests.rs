use super::super::{Tex, export};
use std::fmt::Write;

fn convert(parts: &[(&str, &str)]) -> Tex {
    let mut input = String::new();
    for (kind, data) in parts {
        writeln!(input, "{kind} 1 \n\n|{data}").unwrap();
    }
    export(&input)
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
    assert!(tex.contains("\\only<2->{%\n\\begin{textblock*}"));
    assert!(tex.contains("\\only<3->{%\n\\yuParagraph{Three}"));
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
    assert!(tex.contains(r"\ref{second}\pageref{second}"), "{tex}");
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
