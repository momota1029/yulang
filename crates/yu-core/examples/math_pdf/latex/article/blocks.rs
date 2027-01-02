//! Layout-bearing text paragraphs. All supplied text passes through
//! the usual inline encoder, including labels and editable mathematics.
use super::super::{Index, Span, take_text};
use super::{ArticlePage, Metrics};
use std::fmt::Write;

// A title can contain a byline in a different size. Consume intervening
// controls only when another centered paragraph actually follows. A size
// or skip for the body after the title must remain outside the group.
#[derive(Default)]
struct CenterStep<'a> {
    consumed: usize,
    gap: Option<&'a str>,
    size: Option<&'static str>,
}

fn center_step<'a>(spans: &[Span<'a>], title: bool) -> Option<CenterStep<'a>> {
    let mut step = CenterStep::default();
    for p in spans {
        if p.family != "layout" {
            return None;
        }
        step.consumed += 1;
        if p.kind == "paragraph" && p.name == "center" {
            return Some(step);
        }
        if p.kind != "statement-end" {
            return None;
        }
        if step.gap.is_none() && p.name.starts_with("gap ") {
            step.gap = Some(p.name);
        } else if title && step.size.is_none() {
            let size = p.name.strip_prefix("body ")?.strip_suffix(" 0")?;
            step.size = Some(super::size_command(size.parse().ok()?)?);
        } else {
            return None;
        }
    }
    None
}

// A lecture title and its byline or a picture and its caption can
// occupy separate paragraphs inside one center. TeX chooses
// the baseline at \par, while the paragraph's font is still active.
// Lift only shared attributes. Preserve mixed runs and explicit sizes.
fn center_line(spans: &mut &[Span], index: &mut Index, title: bool) -> super::super::Tex {
    let count = spans
        .iter()
        .take_while(|p| matches!(p.kind, "text" | "inline" | "glue"))
        .count();
    let line = &spans[..count];
    let plain = |p: &&Span| p.kind != "glue";
    if let Some(first) = line.iter().find(plain)
        && let Some(size) = super::super::named_size(first, index)
        && line
            .iter()
            .filter(plain)
            .all(|p| super::super::named_size(p, index) == Some(size))
        && spans
            .get(count)
            .is_none_or(|p| matches!(p.kind, "statement-end" | "paragraph"))
    {
        let bold = title && line.iter().filter(plain).all(|p| p.family == "tex-strong");
        let ink = first.article_ink.filter(|&rgb| {
            line.iter()
                .filter(plain)
                .all(|p| p.article_ink == Some(rgb))
        });
        let mut runs = line.to_vec();
        let mut result = format!(r"{{\{size}");
        if bold {
            result.push_str(r"\bfseries\gtfamily");
        }
        if let Some([r, g, b]) = ink {
            write!(result, r"\color[RGB]{{{r},{g},{b}}}").unwrap();
        }
        for p in &mut runs {
            if p.kind != "glue" {
                p.article_size = None;
                if ink.is_some() {
                    p.article_ink = None;
                }
                if bold {
                    p.family = "";
                }
            }
        }
        let text = take_text(&mut runs.as_slice(), index)?;
        *spans = &spans[count..];
        // The final group ends before \end{center} ends the paragraph.
        let end = if center_step(spans, title).is_some() {
            r"\par"
        } else {
            ""
        };
        write!(result, r" {text}{end}}}").unwrap();
        Ok(result)
    } else {
        Ok(format!("{}\\par", take_text(spans, index)?))
    }
}

// XeTeX has no jcharwidowpenalty. Preserve the pTeX preference for
// keeping at least two Japanese letters before the final full stop.
impl ArticlePage {
    pub(in super::super) fn protect_last_letter(&self, body: &str, text: &mut String) {
        let Some(prefix) = text.trim_end().strip_suffix(['。', '．']) else {
            return;
        };
        let Some((i, last)) = prefix.char_indices().next_back() else {
            return;
        };
        if super::super::japanese_letter(last)
            && prefix[..i].ends_with(super::super::japanese_letter)
        {
            // Keep short, single-line source readable. Count Japanese
            // letters only: emitted TeX commands do not take line space.
            let width = if self.columns {
                self.width / 2.
            } else {
                self.width
            };
            let count = (f64::from(width / self.em) / self.cjk).floor() as usize;
            let tail = body.rsplit('\n').next().unwrap_or("");
            if text
                .chars()
                .chain(tail.chars())
                .filter(|&c| super::super::japanese_letter(c))
                .take(count)
                .count()
                == count
            {
                text.insert_str(i, r"\penalty500\relax ");
            }
        }
    }
}

impl Metrics {
    pub(in super::super) fn escape(self, s: &str) -> Result<String, String> {
        let space = |i: usize| {
            self.jsclasses()
                && s[..i].ends_with(['，', '、', '。', '．', '）', '」', '』', '】', '〉', '》'])
                && s[i + 1..].starts_with(super::super::japanese_letter)
        };
        // The upLaTeX article text face has the 48 Greek letters in
        // JIS X 0208 row 6. As with jsclasses arrows, entering math
        // mode here would change both the face and the surrounding glue.
        let native_text = |c: char| {
            self.native_mag.is_some() && yu_core::typeset::pdf::is_japanese_arrow(c)
                || self.ptex_article && matches!(c, 'Α'..='Ρ' | 'Σ'..='Ω' | 'α'..='ρ' | 'σ'..='ω')
        };
        if !s.contains(['■', '　'])
            && !s.contains(native_text)
            && !s.match_indices(' ').any(|(i, _)| space(i))
        {
            return super::super::escape(s);
        }
        let mut buf = String::new();
        let mut start = 0;
        for (i, c) in s
            .char_indices()
            .filter(|&(i, c)| matches!(c, '■' | '　') || native_text(c) || c == ' ' && space(i))
        {
            buf.push_str(&super::super::escape(&s[start..i])?);
            if native_text(c) {
                buf.push(c);
            } else if c == ' ' {
                // xeCJK swallows an ordinary source space after a CJK
                // punctuation mark. pTeX keeps an interword glue node.
                buf.push_str(r"\hskip .333333em plus .166667em minus .111111em\relax ");
            } else if c == '■' {
                write!(
                    buf,
                    r"\makebox[{:.5}em][l]{{\ensuremath{{\blacksquare}}}}",
                    self.cjk
                )
                .unwrap();
            } else {
                write!(buf, r"\hspace{{{:.5}em}}", self.cjk).unwrap();
            }
            start = i + c.len_utf8();
        }
        buf.push_str(&super::super::escape(&s[start..])?);
        Ok(buf)
    }
}

impl ArticlePage {
    fn claim_color(&self) -> String {
        self.link_ink
            .map_or(String::new(), |rgb| format!(r"\color[HTML]{{{rgb:06X}}}"))
    }

    // Native JS headings keep the editable environment and counter,
    // with the type and spacing of a heading rather than a theorem list.
    pub(in super::super) fn declare_named_claim(
        &self,
        out: &mut String,
        name: &str,
        title: &str,
        owner: &str,
    ) {
        let before = self.unscaled(self.sub.0 as f32);
        let after = self.unscaled(self.sub.1 as f32);
        let color = self.claim_color();
        if name == owner {
            writeln!(out, r"\newcounter{{{owner}}}").unwrap();
        }
        writeln!(
            out,
            r"\newenvironment{{{name}}}{{%
  \par\addvspace{{{before:.5}bp}}\noindent\headfont\bfseries{color}%
  \refstepcounter{{{owner}}}{title}\the{owner}\qquad%
}}{{\par\nobreak\vspace{{{after:.5}bp}}}}"
        )
        .unwrap();
    }

    pub(in super::super) fn declare_claim(&self, out: &mut String) {
        let (before, after) = self.sub;
        let color = self.claim_color();
        // Keep hyperref's internal destination unique even if an author
        // repeats a printed number or starts a manuscript halfway through.
        writeln!(
            out,
            r"\newcounter{{yuClaim}}
\providecommand{{\theHyuClaim}}{{\arabic{{yuClaim}}}}
\newenvironment{{yuClaim}}[1]{{%
  \par\addvspace{{{before:.5}bp}}\noindent\yuHeadingFont{color}%
  \renewcommand{{\theyuClaim}}{{#1}}\refstepcounter{{yuClaim}}%
}}{{\par\nobreak\vspace{{{after:.5}bp}}}}"
        )
        .unwrap();
    }

    pub(in super::super) fn claim(
        &self,
        caption: &Span,
        spans: &mut &[Span],
        index: &mut Index,
        out: &mut String,
    ) -> Result<(), String> {
        let heading = caption.text.trim_end();
        let title = heading.trim_end_matches(|c: char| c.is_ascii_digit());
        let number = &heading[title.len()..];
        if number.is_empty() || title.trim().is_empty() {
            return Err("missing claim title or number".into());
        }
        let label = index.label(caption.name, caption.family, title)?;
        let title = super::super::escape(title)?;
        write!(
            out,
            r"\begin{{yuClaim}}{{{number}}}{label}{title}\theyuClaim{{}}"
        )
        .unwrap();
        let text = take_text(spans, index)?;
        // A two-tab lemma has its page link aligned to the right.
        // Use the same pair of sans-serif quads as the PDF composer.
        let gap = self.font_metrics().escape("　")?;
        if let Some((body, link)) = text.strip_prefix(&gap).and_then(|t| t.split_once(&gap))
            && !link.contains(&gap)
            && (link.contains(r"\pageref{") || link.contains(r"\pageref*{"))
        {
            write!(
                out,
                r"\hspace{{{:.5}bp}}{body}\hfill{{}}{link}",
                self.em * 2.200012
            )
            .unwrap();
        } else {
            out.push_str(&text);
        }
        Ok(())
    }

    // Older imports wrote the class label and the paragraphs of the
    // abstract as separate blocks. Recognize only the complete default
    // pair. A custom label and standalone styled blocks stay as written.
    pub(in super::super) fn legacy_abstract(
        &self,
        title: &str,
        spans: &mut &[Span],
        index: &mut Index,
    ) -> Result<Option<String>, String> {
        let [label, first, ..] = *spans else {
            return Ok(None);
        };
        let name = if title == "section-star" {
            "summary-column"
        } else {
            "summary"
        };
        let summary = |p: &Span| p.kind == "paragraph" && p.family == "layout" && p.name == name;
        if !self.is_native()
            || label.kind != "text"
            || label.text != self.abstract_name()
            || label.article_size.is_some()
            || label.article_ink.is_some()
            || !summary(first)
        {
            return Ok(None);
        }
        *spans = &spans[1..];
        let mut text = String::new();
        while spans.first().is_some_and(summary) {
            *spans = &spans[1..];
            if !text.is_empty() {
                text.push_str("\n\n");
            }
            text.push_str(&take_text(spans, index)?);
        }
        Ok(Some(text))
    }

    // A centered minipage can contain a drawing followed by several
    // lines of explanation. Closing and reopening center here inserts
    // another \topsep between the picture and its own caption.
    pub(in super::super) fn picture_caption(
        &self,
        spans: &mut &[Span],
        index: &mut Index,
        out: &mut String,
    ) -> Result<(), String> {
        if self.is_native() {
            let mut first = true;
            while let Some(step) = center_step(spans, false) {
                if first {
                    out.push_str("\\par\n");
                    first = false;
                } else {
                    out.push('\n');
                }
                if let Some(gap) = step.gap {
                    let gap = self.unscaled(super::gap(gap)?);
                    writeln!(out, r"\vspace{{{gap:.4}bp}}").unwrap();
                }
                *spans = &spans[step.consumed..];
                out.push_str(&center_line(spans, index, false)?);
            }
        }
        Ok(())
    }

    pub(in super::super) fn block(
        &self,
        name: &str,
        spans: &mut &[Span],
        index: &mut Index,
        out: &mut String,
    ) -> Result<bool, String> {
        let is_role =
            |p: &Span, kind: &str| p.kind == "paragraph" && p.family == "layout" && p.name == kind;
        match name {
            "center" | "center-headline" => {
                if self.is_native() {
                    let title = name == "center-headline";
                    out.push_str("\n\\begin{center}\n");
                    let mut size = None;
                    loop {
                        let text = if let Some(command) = size {
                            let text = take_text(spans, index)?;
                            format!(r"{{\{command} {text}\par}}")
                        } else if title {
                            center_line(spans, index, true)?
                        } else {
                            take_text(spans, index)?
                        };
                        out.push_str(&text);
                        let Some(step) = center_step(spans, title) else {
                            break;
                        };
                        if let Some(command) = step.size {
                            size = (command != "normalsize").then_some(command);
                        }
                        if let Some(gap) = step.gap {
                            let gap = self.unscaled(super::gap(gap)?);
                            if title {
                                writeln!(out, "\n\\vspace{{{gap:.4}bp}}").unwrap();
                            } else {
                                writeln!(out, r"\\[{gap:.4}bp]").unwrap();
                            }
                        } else {
                            out.push_str(if title { "\n" } else { "\\par\n" });
                        }
                        *spans = &spans[step.consumed..];
                    }
                    out.push_str("\n\\end{center}\n");
                    return Ok(true);
                }
                // A single center may contain several paragraphs separated
                // by explicit vertical glue. Pay the outer skip only once.
                let skip = self.cv * 0.5;
                writeln!(
                    out,
                    "\n\\par\\addvspace{{{skip:.5}bp}}\\begingroup\\centering"
                )
                .unwrap();
                loop {
                    let text = take_text(spans, index)?;
                    writeln!(out, "{text}\\par").unwrap();
                    match *spans {
                        [first, tail @ ..] if is_role(first, "center") => *spans = tail,
                        [gap, next, tail @ ..]
                            if gap.kind == "statement-end"
                                && gap.family == "layout"
                                && gap.name.starts_with("gap ")
                                && is_role(next, "center") =>
                        {
                            let gap = super::gap(gap.name)?;
                            writeln!(out, r"\vspace{{{gap:.4}bp}}").unwrap();
                            *spans = tail;
                        }
                        _ => break,
                    }
                }
                writeln!(out, r"\endgroup\addvspace{{{skip:.5}bp}}").unwrap();
            }
            "sub" => {
                let text = take_text(spans, index)?;
                // jsclasses uses the heading face for Latin runs and
                // font-relative skips as well as Japanese glyphs.
                let text = if self.is_native() {
                    format!(r"{{\headfont\bfseries {text}}}")
                } else {
                    text
                };
                let (before, after) = self.sub;
                writeln!(out,"\n\\par\\addvspace{{{before:.5}bp}}\\noindent {text}\\par\\nobreak\\vspace{{{after:.5}bp}}").unwrap();
            }
            "summary-title" | "summary" => {
                let (size, pitch) = self.font_metrics().font(9);
                let text = take_text(spans, index)?;
                writeln!(out,"\n\\par\\begingroup\\linespread{{1}}\\fontsize{{{size:.5}bp}}{{{pitch:.5}bp}}\\selectfont").unwrap();
                if name == "summary-title" {
                    let gap = 0.5 * self.cv - 0.5 * size * 1.027771;
                    writeln!(
                        out,
                        r"\centering\bfseries {text}\par\endgroup\vspace{{{gap:.5}bp}}"
                    )
                    .unwrap();
                } else {
                    let zw = self.em as f64 * self.cjk;
                    let side =
                        (if self.columns { 2. } else { 3. } * zw).min(self.width as f64 * 0.2);
                    let indent = 0.9 * zw;
                    writeln!(out,r"\leftskip={side:.5}bp\rightskip=\leftskip\parindent={indent:.5}bp {text}\par\endgroup").unwrap();
                }
            }
            // The abstract label in the first column is a starred
            // heading containing ordinary spans, not a division node.
            "section-star" if spans.first().is_some_and(|p| p.kind == "text") => {
                let text = take_text(spans, index)?;
                writeln!(out, "\n\\section*{{{text}}}").unwrap();
            }
            _ => return Ok(false),
        }
        Ok(true)
    }
}

#[cfg(test)]
mod tests {
    use super::super::super::export;

    const PAGE: &str = concat!(
        "paper 1 layout\njs-v1 class=article em=10 zw=9.25 cv=16 leading=16 indent=9.25 ",
        "left=50 top=60 width=400 height=630 above=11 below=9 above_short=0 below_short=9\n|595 842\n"
    );

    #[test]
    fn numbered_claim_is_a_live_lemma_with_a_separate_counter() {
        let claim = concat!(
            "paragraph 1 layout\nclaim\n|\ncaption 1 lemma\nlemma:a\n|補題12\n",
            "text 1 \n\n|　\ntext 1 \n\n|A&B　証明 p.\npage 1 \nnext\n|888\n",
            "statement-end 1 \n\n|\nparagraph 1 \n\n|\n",
            "auto-ref 1 tex-number\n\n|lemma:a\nsection 1 section\nnext\n|証明\n"
        );
        let page = PAGE.replace("cv=16", "cv=16 blueink=225c8f sub_before=7 sub_after=1");
        let input = format!("{page}{claim}");
        let tex = export(&input).unwrap();
        for part in [
            r"\newcounter{yuClaim}",
            r"\refstepcounter{yuClaim}",
            r"\color[HTML]{225C8F}",
            r"\begin{yuClaim}{12}\label{lemma:a}補題\theyuClaim{}",
            r"\hspace{22.00012bp}A\&B\hfill{}証明 p.\pageref{next}",
            r"\end{yuClaim}",
            r"\ref{lemma:a}",
        ] {
            assert!(tex.contains(part), "{part}: {tex}");
        }
        assert!(export(&input.replace("補題12", "補題")).is_err());
        assert!(export(&input.replace("claim\n|", "other\n|")).is_err());
        assert!(export(&input.replace("statement-end 1 \n\n|\n", "")).is_err());
    }
    #[test]
    fn ams_display_and_prose_share_a_paragraph_until_an_explicit_break() {
        let ams = "amsart 0 \n\n|11 letter 0 document left\n";
        let line = "display 1 \n\n|<mi>x</mi>\n";
        let continuation = "paragraph 1 \n\n|\ntext 1 \n\n|and hence\n";
        let para = "statement-end 1 paragraph-start\n\n|\nparagraph 1 \n\n|\ntext 1 \n\n|Next.\n";
        let tex = export(&format!("{ams}{line}{line}{continuation}{line}{para}")).unwrap();
        assert!(
            tex.contains("\\end{equation*}\n\\begin{equation*}"),
            "{tex}"
        );
        assert!(tex.contains("\\end{equation*}\nand hence"), "{tex}");
        assert!(tex.contains("\\end{equation*}\n\nNext."), "{tex}");
    }

    #[test]
    fn after_math_only_an_explicit_break_starts_a_fresh_paragraph() {
        let line = "display 1 \n\n|<mi>x</mi>\n";
        let text = "paragraph 1 \n\n|\ntext 1 \n\n|Next\n";
        let tex = export(&format!(
            "{PAGE}{line}{text}{line}statement-end 1 layout\nnew-par\n|\n{text}"
        ))
        .unwrap();
        assert!(tex.contains("\\end{equation*}\nNext"), "{tex}");
        assert!(tex.contains("\\end{equation*}\n\n\\par\n"));
        assert!(tex.contains(r"\newcommand{\yuDisplayPitch}{12.00000bp}"));
        assert!(tex.contains(r"\setlength{\abovedisplayshortskip}{0.00000bp plus 3.00000bp}"));
        let small = export(&format!(
            "{PAGE}statement-end 1 layout\nbody 8 0\n|\n{line}"
        ))
        .unwrap();
        assert!(small.contains(r"\renewcommand{\yuDisplayPitch}{9.50000bp}"));
        assert!(small.contains(r"\yuCompactSkips{6.00000bp}{2.00000bp}{3.00000bp}"));
        assert!(small.contains(
            r"\setbox\strutbox=\hbox{\vrule height .7\baselineskip depth .3\baselineskip width 0pt}"
        ));
        let xe = export(&format!("{}{line}", PAGE.replace("cv=16", "cv=16 xe=11"))).unwrap();
        assert!(!xe.contains(r"\yuDisplayPitch"));
    }

    #[test]
    fn js_paragraphs_preserve_a_typed_space_and_protect_the_last_letter() {
        let text = "（番号） の直後に空白を置く。";
        let sample = |s| export(&format!("{PAGE}paragraph 1 \n\n|\ntext 1 \n\n|{s}\n")).unwrap();
        let short = sample(text);
        assert!(short.contains(r"）\hskip .333333em plus .166667em minus .111111em\relax の"));
        assert!(short.contains("空白を置く。"));
        let long = text.repeat(5);
        let tex = sample(&long);
        assert_eq!(tex.matches(r"置\penalty500\relax く。").count(), 1);
        assert!(tex.contains(r"CJKglue={\hskip 0pt plus .1em minus .01em\relax}"));
        assert!(tex.contains(r"\tolerance=1000"));
        assert!(!sample("Text only.").contains(r"\tolerance=1000"));
    }

    #[test]
    fn samepage_ends_prose_before_restoring_interline_penalties() {
        let body = concat!(
            "paragraph 1 \n\n|\ntext 1 \n\n|Previous.\n",
            "statement-end 1 layout\ngroup same\n|\n",
            "paragraph 1 \n\n|\ntext 1 \n\n|Keep together.\n",
            "statement-end 1 layout\nendgroup\n|\n",
            "paragraph 1 \n\n|\ntext 1 \n\n|After.\n",
        );
        let tex = export(&format!("{PAGE}{body}")).unwrap();
        assert!(
            tex.contains(concat!(
                "Previous.\n\n\\begin{samepage}\n",
                "  Keep together.\n\n\\end{samepage}\n\nAfter."
            )),
            "{tex}"
        );
    }

    #[test]
    fn samepage_keeps_displays_and_lists_inside_their_own_environment() {
        let body = concat!(
            "list-start 1 \n\n|0 -\ntext 1 \n\n|Before\n",
            "statement-end 1 layout\ngroup same\n|\n",
            "paragraph 1 \n\n|\ntext 1 \n\n|Consider\n",
            "display 1 \n\n|<mi>x</mi>\n",
            "paragraph 1 \n\n|\ntext 1 \n\n|as given.\n",
            "list-start 1 \n\n|0 -\ntext 1 \n\n|Inside\n",
            "statement-end 1 layout\nendgroup\n|\n",
            "paragraph 1 \n\n|\ntext 1 \n\n|After\n",
        );
        let tex = export(&format!("{PAGE}{body}")).unwrap();
        let (before, rest) = tex.split_once(r"\begin{samepage}").expect(&tex);
        let (inside, after) = rest.split_once(r"\end{samepage}").expect(&tex);
        assert!(before.trim_end().ends_with(r"\end{itemize}"), "{tex}");
        assert!(inside.contains("  Consider\n  \\begin{equation*}"), "{tex}");
        assert!(inside.contains("\\end{equation*}\n  as given."), "{tex}");
        assert!(inside.trim_end().ends_with(r"\end{itemize}"), "{tex}");
        assert!(after.trim_start().starts_with("After"), "{tex}");
        assert!(export(&format!("{PAGE}{}", body.replace("endgroup", "group same"))).is_err());
    }

    #[test]
    fn quoted_paragraphs_close_together_before_the_next_heading() {
        let body = concat!(
            "statement-end 1 layout\ngroup quote\n|\n",
            "statement-end 1 layout\nend-size 9\n|\n",
            "paragraph 1 \n\n|\ntext 1 tex-strong\n\n|概要\nglue 1 \n\n|1000 0 0 1 0 0 1\n",
            "text 1 \n\n|最初の段落。\nparagraph 1 \n\n|\ntext 1 \n\n|続き。\n",
            "statement-end 1 layout\nendgroup\n|\n",
            "paragraph 1 layout\nunit-short 付録\n|\nsection 1 section\napp\n|記号と式\n",
        );
        for env in ["quote", "quotation"] {
            let input = format!(
                "{PAGE}{}",
                body.replace("group quote", &format!("group {env}"))
            );
            let tex = export(&input).unwrap();
            let (before, after) = tex.split_once(&format!(r"\end{{{env}}}")).unwrap();
            assert_eq!(before.matches(&format!(r"\begin{{{env}}}")).count(), 1);
            assert!(
                before.contains(r"\textbf{概要}\quad 最初の段落。") && before.contains("続き。"),
                "{tex}"
            );
            assert!(after.contains(r"\section*{記号と式}"), "{tex}");
            assert!(export(&input.replace("endgroup", "group same")).is_err());
        }
    }

    #[test]
    fn title_rows_and_proofs_preserve_group_and_glue() {
        let body = concat!(
            "paragraph 1 layout\ncenter\n|\ntext 1 \n\n|First\n",
            "statement-end 1 layout\ngap 3985\n|\n",
            "paragraph 1 layout\ncenter\n|\ntext 1 \n\n|Second\n",
            "paragraph 1 layout\nsection-star\n|\ntext 1 \n\n|Summary\n",
            "statement-end 1 layout\nproof 5978\n|\nparagraph 1 \n\n|\ntext 1 \n\n|Proof.\n",
            "statement-end 1 layout\nafter-proof 5978\n|\n",
            "statement-end 1 layout\nrunin\n|\nparagraph 1 \n\n|\ntext 1 \n\n|■Start　body\n"
        );
        let tex = export(&format!("{PAGE}{body}")).unwrap();
        assert_eq!(tex.matches(r"\centering").count(), 1);
        assert!(tex.contains(r"\vspace{3.9850bp}"));
        assert!(tex.contains(r"\section*{Summary}"));
        assert_eq!(tex.matches(r"\addvspace{5.978bp}").count(), 2);
        assert!(tex.contains(r"\noindent Proof."));
        assert!(tex.contains(r"\noindent \makebox[0.92500em]"));
        assert!(tex.contains(r"Start\hspace{0.92500em}body"));
        for bad in ["gap -72001", "gap 288001", "gap nan", "gap 42}\\input{a}"] {
            assert!(export(&format!("{PAGE}{}", body.replace("gap 3985", bad))).is_err());
        }
        assert!(
            export(&format!(
                "{PAGE}{}",
                body.replace("proof 5978", "proof 64001")
            ))
            .is_err()
        );
    }

    #[test]
    fn only_the_equation_owns_the_trailing_proof_mark() {
        let proof = concat!(
            "statement-end 1 layout\nproof 5978\n|\n",
            "display 1 \n\n|<mi>x</mi>\nstatement-end 1 layout\nqed-line 399\n|\n",
            "statement-end 1 layout\nafter-proof 5978\n|\n",
            "display 1 \n\n|<mi>y</mi>\n"
        );
        let tex = export(&format!("{PAGE}{proof}")).unwrap();
        assert!(tex.contains(
            "\\pushQED{\\qed}\\begin{equation*}\n  x\\qedhere\n\\end{equation*}\\popQED"
        ));
        assert_eq!(tex.matches(r"\qedhere").count(), 1);
        assert!(!tex.contains(r"\hfill\ensuremath{\square}"));
        assert!(!tex.contains("fix-cm"));
    }

    #[test]
    fn an_imported_list_uses_its_own_start_even_after_a_proof_label() {
        let entry = "list-start 1 layout\nlist-next alpha 27000 2100 3\n|0 1\ntext 1 \n\n|Text\n";
        let marker = "statement-end 1 layout\nlist-group\n|\n";
        let body = format!("{PAGE}{marker}{entry}{entry}{marker}{entry}");
        let out = export(&body).unwrap();
        assert_eq!(
            out.matches(
                r"\begin{enumerate}[label={(\alph*)},leftmargin=27.000bp,itemsep=2.100bp,start=3]"
            )
            .count(),
            2,
            "{out}"
        );
        assert_eq!(out.matches(r"\item Text").count(), 3);
        assert!(!out.contains(r"\setcounter{enumi}"));
        let proof = format!("{PAGE}statement-end 1 layout\nproof 5978\n|\n{entry}");
        assert!(export(&proof).unwrap().contains("start=3,topsep=0pt"));
        assert!(export(&body.replace("|0 1", "|0 -")).is_err());
        for bad in [
            "alpha 0 0 1",
            "alpha 27000 0 0",
            "alpha 27000 0 1 extra",
            r"\input{x} 27000 0 1",
        ] {
            assert!(export(&body.replace("alpha 27000 2100 3", bad)).is_err());
        }
    }
}
