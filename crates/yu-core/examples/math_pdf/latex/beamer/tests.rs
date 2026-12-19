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
