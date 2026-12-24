//! Parse only the closed HTML format emitted by math_pdf --html.
//! A formula is one indivisible SVG and accessible MathML pair.
use anyhow::{Context, Result, ensure};
use regex::{Captures, Regex};
use std::{collections::HashMap, sync::LazyLock};

pub(super) struct Frame {
    pub cells: Vec<String>,
    gaps: Vec<String>,
}

const END: &str = "</body></html>";
impl Frame {
    pub fn read(html: &str, outlines: &mut Outlines) -> Result<Self> {
        static CELL: LazyLock<Regex> = LazyLock::new(|| {
            Regex::new(concat!(
            r"(?s)<span data-formula=''[^>]*>(?:<span class='yu-text'[^>]*><span>[^<]*</span></span>)?",
            r"<svg\b.*?</svg><math display='(?:inline|block)'>.*?</math></span>",
            r"|<svg data-source='[^']+'[^>]*>.*?</svg>",
            r"|<span data-source='[^']+'[^>]*>[^<]*</span>",
        )).unwrap()
        });
        static EMPTY: LazyLock<Regex> = LazyLock::new(|| {
            Regex::new(r"<math display='(?:inline|block)'[^>]*>(?:<mrow></mrow>)?</math>").unwrap()
        });
        ensure!(
            html.contains("<body>\n") && html.trim_end().ends_with(END),
            "Expected math_pdf --html output."
        );
        let mut cells = Vec::new();
        let mut gaps = Vec::new();
        let mut start = 0;
        for m in CELL.find_iter(html) {
            gaps.push(html[start..m.start()].to_string());
            cells.push(if m.as_str().starts_with("<span data-formula=") {
                outlines.share(m.as_str())?
            } else {
                m.as_str().to_owned()
            });
            start = m.end();
        }
        gaps.push(html[start..].to_owned());
        for gap in &gaps {
            ensure!(
                !gap.contains("<span data-formula=")
                    && !EMPTY.replace_all(gap, "").contains("<math "),
                "An equation has no typeset SVG. Check the fonts and math_pdf diagnostics."
            );
        }
        Ok(Self { cells, gaps })
    }

    pub fn check_layout(&self, other: &Self) -> Result<()> {
        ensure!(
            self.gaps == other.gaps
                && self
                    .cells
                    .iter()
                    .zip(&other.cells)
                    .all(|(l, r)| l.split('>').next() == r.split('>').next()),
            "Choices may change formulas, drawings and text only. Keep their enclosing layout fixed."
        );
        Ok(())
    }

    pub fn strip_source(&mut self) {
        static SOURCE: LazyLock<Regex> =
            LazyLock::new(|| Regex::new(r" data-(?:source|file)='[^']*'").unwrap());
        for fragment in self.gaps.iter_mut().chain(&mut self.cells) {
            if let std::borrow::Cow::Owned(clean) = SOURCE.replace_all(fragment, "") {
                *fragment = clean;
            }
        }
    }

    pub fn controls(&mut self, index: usize, bar: &str) -> Result<()> {
        static BLOCK: LazyLock<Regex> = LazyLock::new(|| {
            Regex::new(r"<(?:div class='(?:equations|multline)|p |h[1-6] )").unwrap()
        });
        // Never insert controls between the left and right sides of a line.
        if self.cells[index].starts_with("<svg ") {
            self.gaps[index].push_str(bar);
        } else if let Some((i, pos)) = (0..=index).rev().find_map(|i| {
            BLOCK
                .find_iter(&self.gaps[i])
                .last()
                .map(|m| (i, m.start()))
        }) {
            self.gaps[i].insert_str(pos, bar);
        } else {
            let pos = self.gaps[0].find("<body>\n").context("missing body")? + "<body>\n".len();
            self.gaps[0].insert_str(pos, bar);
        }
        let style = include_str!("../../../web/paper/choices.css");
        self.gaps[0] =
            self.gaps[0].replacen("<body>\n", &format!("<style>{style}</style>\n<body>\n"), 1);
        Ok(())
    }

    pub fn finish(self, outlines: &Outlines, host: &str) -> Result<String> {
        let mut body = String::new();
        let mut gaps = self.gaps.into_iter();
        for cell in self.cells {
            body.push_str(&gaps.next().context("missing cell boundary")?);
            body.push_str(&cell);
        }
        let last = gaps.next().context("missing closing body")?;
        let (end, ws) = last.rsplit_once(END).context("missing end")?;
        body.push_str(end);
        if !outlines.paths.is_empty() {
            // Define the paths as soon as the browser reaches the body.
            let pos = body.find("<body>\n").context("missing body")? + "<body>\n".len();
            body.insert_str(pos, &format!("<svg aria-hidden='true' focusable='false' style='position:absolute;width:0;height:0;margin:0'><defs>{}</defs></svg>\n",outlines.paths));
        }
        body.push_str(host);
        body.push_str(END);
        body.push_str(ws);
        Ok(body)
    }
}

#[derive(Default)]
pub(super) struct Outlines {
    ids: HashMap<String, usize>,
    paths: String,
}
impl Outlines {
    // Formula-local ids change with position. Only share identical geometry.
    fn share(&mut self, cell: &str) -> Result<String> {
        static PATH: LazyLock<Regex> =
            LazyLock::new(|| Regex::new(r"<path id='(yu-\d+-\d+-\d+)' d='([^']+)'/>").unwrap());
        static USE: LazyLock<Regex> =
            LazyLock::new(|| Regex::new(r"<use href='#([^']+)'").unwrap());
        let mut local = HashMap::new();
        let svg = PATH
            .replace_all(cell, |c: &Captures| {
                let n = self.ids.len();
                let id = *self.ids.entry(c[2].to_string()).or_insert_with(|| {
                    self.paths
                        .push_str(&format!("<path id='ym-g{n}' d='{}'/>", &c[2]));
                    n
                });
                local.insert(c[1].to_string(), id);
                ""
            })
            .replace("<defs></defs>", "");
        let mut result = String::new();
        let mut start = 0;
        for c in USE.captures_iter(&svg) {
            let m = c.get(0).unwrap();
            let id = local.get(&c[1]).context("Missing formula outline")?;
            result.push_str(&svg[start..m.start()]);
            result.push_str(&format!("<use href='#ym-g{id}'"));
            start = m.end();
        }
        result.push_str(&svg[start..]);
        Ok(result)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn only_empty_alignment_cells_can_omit_svg() {
        let html = "<body>\n<math display='block'><mrow></mrow></math></body></html>";
        let mut outlines = Outlines::default();
        let frame = Frame::read(html, &mut outlines).unwrap();
        assert_eq!(frame.finish(&outlines, "").unwrap(), html);
        assert!(Frame::read(&html.replace("<mrow></mrow>", "<mi>x</mi>"), &mut outlines).is_err());
    }
    #[test]
    fn share_paths_across_formulas_without_changing_geometry() {
        let svg = "<svg><defs><path id='yu-1-2-3' d='M1 1'/></defs><use href='#yu-1-2-3' transform='scale(1)'/></svg>";
        let mut outlines = Outlines::default();
        let a = outlines.share(svg).unwrap();
        let b = outlines.share(&svg.replace("1-2-3", "4-5-6")).unwrap();
        assert_eq!(a, b);
        assert!(a.contains("href='#ym-g0' transform='scale(1)'"));
        assert_eq!(outlines.paths.matches("<path ").count(), 1);
        assert!(outlines.share("<use href='#missing'/>").is_err());
    }
}
