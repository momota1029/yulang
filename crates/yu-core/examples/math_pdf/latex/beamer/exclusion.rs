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
    pub fn read(s: &str) -> Result<Self, String> {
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
            || x.saturating_add(width) > 720
            || y.saturating_add(height) > 405
        {
            return Err("slide placement must fit inside 720 by 405 points".into());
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

// Intersect each 25-point line band with the rectangles. As there are
// only 405 vertical points, emit one rule per change of available width.
pub(super) fn windows(rects: &[Rect], out: &mut String) {
    out.push_str("\\def\\yuWindows{%\n");
    let mut start = 0;
    let mut current = (0, 656);
    for y in 0..=405 {
        let next = widest(rects, y);
        if next == current {
            continue;
        }
        if current != (0, 656) {
            let (indent, width) = current;
            writeln!(out, "\\yuWindow{{{start}}}{{{y}}}{{{indent}}}{{{width}}}%").unwrap();
        }
        current = next;
        start = y;
    }
    out.push_str("}\n");
}

fn widest(rects: &[Rect], y: u16) -> (u16, u16) {
    let mut occupied = rects
        .iter()
        .filter(|r| r.wrap && r.y < y + 25 && y < r.y + r.height)
        .map(|r| (r.x.min(688), r.x + r.width))
        .collect::<Vec<_>>();
    occupied.sort_unstable();
    let mut left = 32;
    let mut best = (0, 0);
    for (x, end) in occupied.into_iter().chain([(688, 688)]) {
        if x.saturating_sub(left) > best.1 {
            best = (left - 32, x - left);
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
        let middle = Rect::read("300 90 120 180 true").unwrap();
        assert_eq!(widest(&[middle], 65), (0, 656));
        assert_eq!(widest(&[middle], 66), (0, 268));
        assert_eq!(widest(&[middle], 269), (0, 268));
        assert_eq!(widest(&[middle], 270), (0, 656));
        let left = Rect::read("0 90 370 150 true").unwrap();
        let right = Rect::read("650 100 70 50 true").unwrap();
        let above = Rect::read("32 75 656 150 false").unwrap();
        assert_eq!(widest(&[middle, left, right, above], 90), (388, 230));
        let full = Rect::read("32 80 656 40 true").unwrap();
        assert_eq!(widest(&[full], 90), (0, 0));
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
            assert!(Rect::read(data).is_err(), "{data}");
        }
    }
}
