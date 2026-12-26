//! Fixed layout shared by HTML choice pages and recalculated papers.
//! Only parse the closed output of math_pdf. A formula always includes
//! its selection text, drawing and accessible MathML as one cell.
use regex::Regex;
use std::sync::LazyLock;

pub mod inputs;

pub struct Page {
    pub cells: Vec<String>,
    pub gaps: Vec<String>,
}

impl Page {
    pub const END: &'static str = "</body></html>";

    pub fn parse(html: &str) -> Result<Self, &'static str> {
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
        if !html.contains("<body>\n") || !html.trim_end().ends_with(Self::END) {
            return Err("Expected math_pdf --html output.");
        }
        let mut cells = Vec::new();
        let mut gaps = Vec::new();
        let mut start = 0;
        for m in CELL.find_iter(html) {
            gaps.push(html[start..m.start()].to_string());
            cells.push(m.as_str().to_owned());
            start = m.end();
        }
        gaps.push(html[start..].to_owned());
        for gap in &gaps {
            if gap.contains("<span data-formula=") || EMPTY.replace_all(gap, "").contains("<math ")
            {
                return Err(
                    "An equation has no typeset SVG. Check the fonts and math_pdf diagnostics.",
                );
            }
        }
        Ok(Self { cells, gaps })
    }

    pub fn same_layout(&self, other: &Self, resize_drawings: bool) -> bool {
        fn tag(cell: &str) -> &str {
            cell.split_once('>').map_or(cell, |(tag, _)| tag)
        }
        // Drawing sites, CSS widths and style attributes are fixed. A
        // longer input can add rows, changing only the viewBox height.
        fn drawing(tag: &str) -> Option<(&str, &str, &str)> {
            let (head, tail) = tag
                .strip_prefix("<svg data-source=")?
                .split_once(" viewBox='0 0 ")?;
            let (size, after) = tail.split_once('\'')?;
            let (width, height) = size.split_once(' ')?;
            if !height.parse::<f64>().is_ok_and(|h| h.is_finite() && h > 0.) {
                return None;
            }
            Some((head, width, after))
        }
        self.cells.len() == other.cells.len()
            && self.gaps == other.gaps
            && self.cells.iter().zip(&other.cells).all(|(a, b)| {
                let (a, b) = (tag(a), tag(b));
                a == b || resize_drawings && drawing(a).is_some_and(|site| Some(site) == drawing(b))
            })
    }

    pub fn strip_source(&mut self) {
        for fragment in self.gaps.iter_mut().chain(&mut self.cells) {
            *fragment = Self::without_source(std::mem::take(fragment));
        }
    }

    pub fn without_source(fragment: String) -> String {
        static SOURCE: LazyLock<Regex> = LazyLock::new(|| {
            Regex::new(r"(<[a-z][^<>]*?) data-source='[^']*'(?: data-file='[^']*')?").unwrap()
        });
        match SOURCE.replace_all(&fragment, "$1") {
            std::borrow::Cow::Owned(clean) => clean,
            _ => fragment,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn metadata_is_not_removed_from_the_readers_text() {
        let sample = "<span data-source='12:13' data-file='a.yu' style='color:red'>x data-source='12:13' data-file='a.yu'</span>";
        assert_eq!(
            Page::without_source(sample.into()),
            "<span style='color:red'>x data-source='12:13' data-file='a.yu'</span>"
        );
    }

    #[test]
    fn drawing_height_can_follow_rows_but_sites_and_paragraphs_are_fixed() {
        let page = |site: &str, height: u32, tail: &str| {
            Page::parse(&format!(
            "<body>\n<svg data-source='{site}' style='width:23em' viewBox='0 0 23000 {height}'><text>label</text></svg>{tail}</body></html>"
        )).unwrap()
        };
        let a = page("a", 5300, "");
        let mut tall = page("a", 7200, "");
        assert!(a.same_layout(&tall, true));
        assert!(!a.same_layout(&tall, false));
        tall.cells[0] = tall.cells[0].replace("23000", "4000");
        assert!(!a.same_layout(&tall, true));
        tall.cells[0] = tall.cells[0]
            .replace("4000", "23000")
            .replace("7200'", "7200' stroke='red'");
        assert!(!a.same_layout(&tall, true));
        assert!(!a.same_layout(&page("b", 5300, ""), true));
        assert!(!a.same_layout(&page("a", 5300, "<hr>"), true));
    }
}
