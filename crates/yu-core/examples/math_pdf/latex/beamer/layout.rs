//! The absolute placements use integer PDF points. Keep the full physical
//! paper dimensions in TeX and round down only for integer placement bounds.
#[derive(Clone, Copy)]
pub(in super::super) struct Layout {
    pub(super) page_width: u16,
    pub(super) page_height: u16,
    pub(super) left: u16,
    right: u16,
    pub(super) top: u16,
    pub(super) line_band: u16,
    // The original 720 x 405 style specifies both fonts directly in bp.
    beamer: Option<(u16, u16)>,
}
impl Layout {
    pub(in super::super) const SLIDES: Self = Self {
        page_width: 720,
        page_height: 405,
        left: 32,
        right: 32,
        top: 32,
        line_band: 25,
        beamer: None,
    };

    pub(in super::super) fn read(text: &str) -> Result<Self, String> {
        let mut lines = text.lines();
        if lines.next() != Some("beamer-169") {
            return Err("unknown slide format".into());
        }
        let mut options = lines.next().unwrap_or("11 14 28 28").split_whitespace();
        let mut number = || {
            options
                .next()
                .and_then(|s| s.parse::<u16>().ok())
                .ok_or("invalid beamer-169 options")
        };
        let (body, title, left, right) = (number()?, number()?, number()?, number()?);
        let layout = Self {
            page_width: 453,
            page_height: 255,
            left,
            right,
            top: 8,
            line_band: if body == 10 { 12 } else { 14 },
            beamer: Some((body, title)),
        };
        if lines.next().is_some()
            || options.next().is_some()
            || !matches!(body, 10 | 11)
            || title == 0
            || title > layout.page_height
            || left.saturating_add(right) >= layout.page_width
        {
            return Err("invalid beamer-169 options".into());
        }
        Ok(layout)
    }
    pub(super) fn width(self) -> u16 {
        self.page_width - self.left - self.right
    }

    pub(super) fn setup(self) -> String {
        let style = if let Some((body, title)) = self.beamer {
            let size = if title == 14 {
                "14.4pt".to_string()
            } else {
                format!("{title}pt")
            };
            let leading = (title as f32 * 1.25).round();
            format!(
                r"\documentclass[aspectratio=169,{body}pt,t]{{beamer}}
\geometry{{paperwidth=160mm,paperheight=90mm}}
\def\yuTextSize{{\normalsize}}
\def\yuTitleSize{{\fontsize{{{size}}}{{{leading}pt}}\selectfont\usebeamercolor[fg]{{frametitle}}}}
\def\yuTitleGap{{6bp}}"
            )
        } else {
            r"\documentclass[aspectratio=169]{beamer}
\geometry{paperwidth=720bp,paperheight=405bp}
\def\yuTextSize{\fontsize{18bp}{25bp}\selectfont}
\def\yuTitleSize{\fontsize{26bp}{32bp}\selectfont\bfseries\color{yuTitle}}
\def\yuTitleGap{10bp}"
                .to_string()
        };
        format!(
            r"{style}
\def\yuBodyWidth{{{}bp}}
\def\yuInset{{{}bp}}
\def\yuBodyHeight{{{}bp}}",
            self.width(),
            self.top,
            self.page_height - 2 * self.top
        )
    }
}
