//! Literal Beamer class settings. Never execute the preamble, resolve
//! includes or interpret arithmetic in an author's dimension expression.
use super::scan::group;

#[derive(Debug, Clone, Copy, PartialEq)]
pub(super) struct Style {
    pub size: u16,
    pub left: u16,
    pub right: u16,
    pub foot: u16,
}

impl Default for Style {
    fn default() -> Self {
        Self {
            size: 11,
            left: 28,
            right: 28,
            foot: 4,
        }
    }
}

impl Style {
    pub fn read(preamble: &str) -> Self {
        let mut style = Self::default();
        for line in preamble.lines() {
            let s = line.split('%').next().unwrap().trim_start();
            if let Some(rest) = s.strip_prefix(r"\documentclass")
                && let Some((options, tail)) = group(rest, '[', ']')
                && matches!(group(tail, '{', '}'), Some(("beamer", _)))
                && let Some(size) = options
                    .split(',')
                    .filter_map(|s| s.trim().strip_suffix("pt")?.parse::<u16>().ok())
                    .filter(|n| (8..=12).contains(n))
                    .next_back()
            {
                style.size = size;
            }
            if let Some(rest) = s.strip_prefix(r"\usetheme")
                && let Some(("Boadilla", _)) = group(rest, '{', '}')
            {
                style.left = style.size;
                style.right = style.size;
                style.foot = style.size + 2;
            }
            if let Some(rest) = s.strip_prefix(r"\setbeamersize")
                && let Some((options, _)) = group(rest, '{', '}')
            {
                for field in options.split(',') {
                    if let Some((name, value)) = field.split_once('=')
                        && let Some(points) = dimension(value.trim())
                    {
                        match name.trim() {
                            "text margin left" => style.left = points,
                            "text margin right" => style.right = points,
                            _ => {}
                        }
                    }
                }
            }
        }
        style
    }

    pub fn writer(self) -> String {
        if self == Self::default() {
            "write_presentation".into()
        } else {
            let Self {
                size,
                left,
                right,
                foot,
            } = self;
            format!("write_configured {size} {left} {right} {foot}")
        }
    }

    pub fn font(self, name: &str) -> Option<u16> {
        design(self.size, name)
    }
}

const SIZE_NAMES: [&str; 10] = [
    "tiny",
    "scriptsize",
    "footnotesize",
    "small",
    "normalsize",
    "large",
    "Large",
    "LARGE",
    "huge",
    "Huge",
];

// Optical designs used by size*.clo and extsizes. The class may
// define two commands to be aliases, e.g. Huge and huge at 12pt.
fn size_steps(base: u16) -> [u16; 10] {
    match base {
        8 => [5, 5, 6, 7, 8, 10, 11, 12, 14, 17],
        9 => [5, 6, 7, 8, 9, 10, 11, 12, 14, 17],
        10 => [5, 7, 8, 9, 10, 12, 14, 17, 21, 25],
        12 => [6, 8, 10, 11, 12, 14, 17, 21, 25, 25],
        _ => [6, 8, 9, 10, 11, 12, 14, 17, 21, 25],
    }
}

fn design(base: u16, name: &str) -> Option<u16> {
    let i = SIZE_NAMES.iter().position(|&n| n == name)?;
    Some(size_steps(base)[i])
}

fn dimension(text: &str) -> Option<u16> {
    for (unit, scale) in [
        ("mm", 72. / 25.4),
        ("cm", 72. / 2.54),
        ("pt", 72. / 72.27),
        ("bp", 1.),
    ] {
        if let Some(number) = text.strip_suffix(unit) {
            let pt = number.trim().parse::<f64>().ok()? * scale;
            return (0.0..=200.0).contains(&pt).then(|| pt.round() as u16);
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn class_then_theme_then_explicit_margins() {
        let s = Style::read(
            r"\documentclass[aspectratio=169, 10pt]{beamer}
\usetheme{Boadilla}
% \setbeamersize{text margin right=0cm}
\setbeamersize{text margin left=.79cm,text margin right=\mywidth}",
        );
        assert_eq!(s.writer(), "write_configured 10 22 10 12");
        assert_eq!(s.font("small"), Some(9));
        assert_eq!(s.font("scriptsize"), Some(7));
        for (n, tiny, small, large) in [
            (8, 5, 7, 11),
            (9, 5, 8, 11),
            (10, 5, 9, 14),
            (11, 6, 10, 14),
            (12, 6, 11, 17),
        ] {
            let s = Style::read(&format!(r"\documentclass[aspectratio=169,{n}pt]{{beamer}}"));
            assert_eq!(s.size, n);
            assert_eq!(s.font("tiny"), Some(tiny));
            assert_eq!(s.font("small"), Some(small));
            assert_eq!(s.font("Large"), Some(large));
        }
        assert_eq!(Style::default().font("footnotesize"), Some(9));
    }
}

impl Style {
    pub fn columns(self, text: &str) -> Option<Vec<(u16, u16, &str)>> {
        let raw = text
            .strip_prefix(r"\begin{columns}")?
            .strip_suffix(r"\end{columns}")?;
        let mut rest = group(raw, '[', ']').map_or(raw, |(_, r)| r).trim();
        let width = 453 - self.left - self.right;
        let mut parts = Vec::new();
        let mut remaining = width;
        while !rest.is_empty() {
            let env = rest.starts_with(r"\begin{column}");
            let tag = if env { r"\begin{column}" } else { r"\column" };
            let args = rest.strip_prefix(tag)?;
            let args = group(args, '[', ']').map_or(args, |(_, r)| r);
            let (w, after) = group(args, '{', '}')?;
            let ratio = w.strip_suffix(r"\textwidth")?.trim().parse::<f64>().ok()?;
            let points = (f64::from(width) * ratio).round() as u16;
            if points == 0 {
                return None;
            }
            remaining = remaining.checked_sub(points)?;
            let (cell, next) = if env {
                after.split_once(r"\end{column}")?
            } else {
                after.split_at(after.find(r"\column").unwrap_or(after.len()))
            };
            if cell.trim().is_empty() || cell.contains(r"\begin{columns}") {
                return None;
            }
            parts.push((0, points, cell.trim()));
            rest = next.trim();
        }
        if parts.len() < 2 {
            return None;
        }
        let last = (parts.len() - 1) as u32;
        let mut x = self.left;
        for (idx, (pos, w, _)) in parts.iter_mut().enumerate() {
            *pos = x + (u32::from(remaining) * idx as u32 / last) as u16;
            x += *w;
        }
        Some(parts)
    }
}
