use super::Layout;
use std::fmt::Write;

#[derive(Clone, Copy)]
pub(super) struct Rect {
    pub x: u16,
    pub y: u16,
    pub width: u16,
    pub height: u16,
    wrap: bool,
}

impl Rect {
    pub fn read(s: &str, layout: Layout) -> Result<Self, String> {
        let mut fields = s.split_whitespace();
        let mut number = || {
            fields
                .next()
                .and_then(|s| s.parse::<u16>().ok())
                .ok_or("invalid slide placement")
        };
        let (x, y, width, height) = (number()?, number()?, number()?, number()?);
        let wrap = match (fields.next(), fields.next()) {
            (Some("true"), None) => true,
            (Some("false"), None) => false,
            _ => return Err("invalid slide wrapping flag".into()),
        };
        if width == 0
            || height == 0
            || x.saturating_add(width) > layout.page_width
            || y.saturating_add(height) > layout.page_height
        {
            return Err(format!(
                "slide placement must fit inside {} by {} points",
                layout.page_width, layout.page_height
            ));
        }
        Ok(Self {
            x,
            y,
            width,
            height,
            wrap,
        })
    }
}

// Intersect each line band with the rectangles and emit one rule per change
// of available width. Placements have integer PDF point coordinates.
pub(super) fn windows(rects: &[Rect], out: &mut String, layout: Layout) {
    out.push_str("\\def\\yuWindows{%\n");
    let mut start = 0;
    let full = (0, layout.width());
    let mut current = full;
    for y in 0..=layout.page_height {
        let next = widest(rects, y, layout);
        if next == current {
            continue;
        }
        if current != full {
            let (indent, width) = current;
            writeln!(out, "\\yuWindow{{{start}}}{{{y}}}{{{indent}}}{{{width}}}%").unwrap();
        }
        current = next;
        start = y;
    }
    out.push_str("}\n");
}

fn widest(rects: &[Rect], y: u16, layout: Layout) -> (u16, u16) {
    let right = layout.left + layout.width();
    let mut occupied = rects
        .iter()
        .filter(|r| r.wrap && r.y < y + layout.line_band && y < r.y + r.height)
        .map(|r| (r.x.min(right), r.x + r.width))
        .collect::<Vec<_>>();
    occupied.sort_unstable();
    let mut left = layout.left;
    let mut best = (0, 0);
    for (x, end) in occupied.into_iter().chain([(right, right)]) {
        if x.saturating_sub(left) > best.1 {
            best = (left - layout.left, x - left);
        }
        left = left.max(end);
    }
    best
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn ranges_merge_and_choose_the_leftmost_widest_free_interval() {
        let middle = Rect::read("300 90 120 180 true", Layout::SLIDES).unwrap();
        assert_eq!(widest(&[middle], 65, Layout::SLIDES), (0, 656));
        assert_eq!(widest(&[middle], 66, Layout::SLIDES), (0, 268));
        assert_eq!(widest(&[middle], 269, Layout::SLIDES), (0, 268));
        assert_eq!(widest(&[middle], 270, Layout::SLIDES), (0, 656));
        let left = Rect::read("0 90 370 150 true", Layout::SLIDES).unwrap();
        let right = Rect::read("650 100 70 50 true", Layout::SLIDES).unwrap();
        let above = Rect::read("32 75 656 150 false", Layout::SLIDES).unwrap();
        assert_eq!(
            widest(&[middle, left, right, above], 90, Layout::SLIDES),
            (388, 230)
        );
        let full = Rect::read("32 80 656 40 true", Layout::SLIDES).unwrap();
        assert_eq!(widest(&[full], 90, Layout::SLIDES), (0, 0));
    }

    #[test]
    fn only_checked_in_bounds_rectangles_can_enter_tex() {
        for data in [
            "0 0 0 1 true",
            "0 0 1 0 true",
            "1 5 720 400 true",
            "0 0 720 406 false",
            "65535 0 2 2 true",
            "-1 2 3 4 true",
            "0 0 10 10",
            "0 0 10 10 true trailing",
            r"0 0 10 10 \end{frame}",
            r"1\input 0 10 10 false",
        ] {
            assert!(Rect::read(data, Layout::SLIDES).is_err(), "{data}");
        }
    }
}
