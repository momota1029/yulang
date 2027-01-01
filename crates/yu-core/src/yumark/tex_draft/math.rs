use super::super::tex_map::math::{Formula, Span};
use super::{Renderer, formula::Translation, macros::usages};

pub(super) struct Delimited<'a> {
    pub raw: &'a str,
    pub inner: &'a str,
    pub kind: &'static str,
}

#[test]
fn wide_aligned_displays_keep_one_unnumbered_group() {
    let tex = r"\newcommand{\A}{a}
\begin{document}
\[
  \begin{aligned}
  x&=\A&&b\\
  y&=c&z&=d
  \end{aligned}
\]
\[\begin{aligned}a&=1\\b&=2\end{aligned}\]
\begin{align*}
a&=1&b&=2\\c&=3&d&=4
\end{align*}
\begin{equation}\label{eq:last}p=q\end{equation}
\end{document}";
    let result = super::render(tex, None, true).unwrap();
    let yu = result["source"].as_str().unwrap();
    let formulas = result["map"]["math"]["formulas"].as_array().unwrap();
    assert_eq!(formulas.len(), 4, "{yu}");
    let body = |i: usize| {
        let f = &formulas[i];
        &yu[f["yu_start"].as_u64().unwrap() as usize..f["yu_end"].as_u64().unwrap() as usize]
    };
    assert!(
        body(0).starts_with("$$:\n") && !body(0).contains(r"\numbered"),
        "{yu}"
    );
    assert_eq!(body(0).matches('&').count(), 6, "{yu}");
    let site = &formulas[0]["uses"][0];
    let start = site["start"].as_u64().unwrap() as usize;
    let end = site["end"].as_u64().unwrap() as usize;
    assert_eq!(&tex[start..end], r"\A");
    assert_eq!(body(1), "$$ aligned(a & =1; b & =2) $$");
    assert!(body(2).starts_with("$$\n"), "{yu}");
    assert!(body(3).starts_with("$$:eq_last\n"), "{yu}");
}

#[test]
fn wide_aligned_displays_keep_single_rows_and_trailing_cells() {
    let tex = r"\begin{document}
\[\begin{aligned}x&=a&&b\end{aligned}\]
\[\begin{aligned}x&=a&y&\\z&=b&w&=c\\\end{aligned}\]
\begin{equation}\begin{aligned}p&=1&q&\end{aligned}\end{equation}
\begin{equation}\label{eq:test}\begin{aligned}r&=1&s&=2\end{aligned}\end{equation}
\end{document}";
    let result = super::render(tex, None, true).unwrap();
    let yu = result["source"].as_str().unwrap();
    assert_eq!(yu.matches("$$:\n").count(), 3, "{yu}");
    assert_eq!(yu.matches("$$:eq_test\n").count(), 1, "{yu}");
    assert_eq!(yu.matches(" &").count(), 15, "{yu}");
    assert_eq!(yu.matches("\\\n").count(), 1, "{yu}");
    assert_eq!(yu.matches(r"\numbered").count(), 1, "{yu}");
}

#[test]
fn wide_aligned_displays_reject_empty_rows_and_missing_ends() {
    for body in [
        r"\begin{aligned}&&&\end{aligned}",
        r"\begin{aligned}x&=a&&b\\&&&\end{aligned}",
        r"\begin{aligned}x&=a&&b\end{array}",
        r"\begin{aligned}x&=a&&b",
    ] {
        let tex = format!(r"\[{body}\]");
        let result = super::render(&tex, None, true).unwrap();
        assert!(
            result["map"]["math"]["formulas"][0]["reason"].is_string(),
            "{body}"
        );
    }
}

// Only recognize literal delimiters, skipping escaped symbols and comments.
pub(super) fn delimited(s: &str) -> Option<Delimited<'_>> {
    let (open, close, kind) = [
        (r"\begin{equation}", r"\end{equation}", "equation"),
        ("$$", "$$", "display"),
        ("$", "$", "inline"),
        (r"\[", r"\]", "display"),
        (r"\(", r"\)", "inline"),
    ]
    .into_iter()
    .find(|(start, _, _)| s.starts_with(start))?;
    let inner = &s[open.len()..];
    let mut it = inner.char_indices();
    // An inline formula may itself contain \text{... $x$ ...}.
    // Only a dollar at the outer level terminates the surrounding formula.
    let mut braces = 0_usize;
    while let Some((i, c)) = it.next() {
        if (close != "$" || braces == 0) && inner[i..].starts_with(close) {
            return Some(Delimited {
                raw: &s[..open.len() + i + close.len()],
                inner: &inner[..i],
                kind,
            });
        }
        match c {
            '\\' => {
                it.next();
            }
            '%' => {
                it.find(|(_, c)| *c == '\n');
            }
            '{' => braces += 1,
            '}' => braces = braces.saturating_sub(1),
            _ => (),
        }
    }
    None
}

impl Renderer<'_> {
    // The scanner passes subslices, even when two formulas have identical text.
    pub(super) fn offset(&self, s: &str) -> usize {
        let start = s.as_ptr() as usize - self.tex.as_ptr() as usize;
        debug_assert_eq!(self.tex.get(start..start + s.len()), Some(s));
        start
    }

    pub(super) fn write_formula(
        &mut self,
        out: &mut String,
        f: Delimited<'_>,
        result: Result<Translation, String>,
        id: &str,
    ) {
        let display = f.kind == "display" && result.is_ok();
        if display {
            out.push_str("\n\n");
        }
        let yu_start = out.len();
        let (uses, reason) = match result {
            Ok(body) => {
                let multiline = matches!(f.kind, "equation" | "subequations")
                    || display && (body.grouped_alignment || body.text.contains('\n'));
                let suffix = match f.kind {
                    "subequations" => {
                        out.push_str("$$:");
                        out.push_str(if id.is_empty() { ":" } else { id });
                        out.push_str("\n    ");
                        "\n$$"
                    }
                    "equation" => {
                        out.push_str("$$");
                        out.push_str(id);
                        // Even one aligned row with several pairs belongs
                        // to the enclosing equation's single counter.
                        if id.is_empty() && (body.grouped_alignment || body.text.contains("\\\n")) {
                            out.push(':');
                        }
                        out.push_str("\n    ");
                        if id.is_empty() {
                            " \\numbered\n$$"
                        } else {
                            "\n$$"
                        }
                    }
                    "display" if multiline => {
                        // Even without a label, aligned belongs to a single
                        // equation. A bare multi-row display exports as align*.
                        out.push_str(if body.grouped_alignment {
                            "$$:\n    "
                        } else {
                            "$$\n    "
                        });
                        "\n$$"
                    }
                    "display" => {
                        out.push_str("$$ ");
                        " $$"
                    }
                    _ => {
                        out.push_str("$ ");
                        " $"
                    }
                };
                if body.normalized_size {
                    self.review.insert("automatic delimiter size");
                }
                self.ams.extend(&body.ams);
                let start = out.len();
                let mut uses = usages(&body, self.offset(f.inner), start);
                if multiline && body.text.contains('\n') {
                    // Macro ranges are byte offsets in the printed source.
                    // Leave the row separator on the preceding line.
                    let breaks = body
                        .text
                        .match_indices('\n')
                        .map(|(at, _)| start + at)
                        .collect::<Vec<_>>();
                    let position = |point| point + 4 * breaks.partition_point(|&at| at < point);
                    for u in &mut uses {
                        u.span.yu_start = position(u.span.yu_start);
                        u.span.yu_end = position(u.span.yu_end);
                    }
                    out.push_str(&body.text.replace('\n', "\n    "));
                } else {
                    out.push_str(&body.text);
                }
                out.push_str(suffix);
                (uses, None)
            }
            Err(reason) => {
                self.literal(out, f.raw);
                (vec![], Some(reason))
            }
        };
        let start = self.offset(f.raw);
        self.formulas.push(Formula {
            item: self.item,
            kind: f.kind.into(),
            uses,
            reason,
            span: Span {
                start,
                end: start + f.raw.len(),
                yu_start,
                yu_end: out.len(),
            },
        });
        if display {
            out.push_str("\n\n");
        }
    }

    // Keep a locator, unknown command or block intact. Its formulas have
    // their own positions within the escaped string, even if repeated.
    pub(super) fn literal_with_math(&mut self, out: &mut String, text: &str, why: &str) {
        self.review.insert("literal TeX");
        out.push_str("\\literal(\"");
        let mut last = 0;
        let mut it = text.char_indices().peekable();
        while let Some((i, c)) = it.next() {
            if c == '%' {
                it.find(|(_, c)| *c == '\n');
                continue;
            }
            if c != '$' && c != '\\' {
                continue;
            }
            let Some(f) = delimited(&text[i..]) else {
                if c == '\\' {
                    it.next();
                }
                continue;
            };
            Self::escape(out, &text[last..i]);
            let start = self.offset(f.raw);
            let yu_start = out.len();
            Self::escape(out, f.raw);
            self.formulas.push(Formula {
                item: self.item,
                kind: f.kind.into(),
                uses: vec![],
                reason: Some(why.into()),
                span: Span {
                    start,
                    end: start + f.raw.len(),
                    yu_start,
                    yu_end: out.len(),
                },
            });
            last = i + f.raw.len();
            while it.next_if(|(j, _)| *j < last).is_some() {}
        }
        Self::escape(out, &text[last..]);
        out.push_str("\")");
    }
}
