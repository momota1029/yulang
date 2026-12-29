//! Framed paragraphs. The layer belongs to the paragraphs, not a snapshot
//! of their text. Reflow and page/column breaks determine each rectangle.
use super::{Error, Page, Paragraph, Row, SlideLayer};
use std::collections::BTreeMap;

const MAX_DEPTH: usize = 12;

/// Single rules supported by listings. The border lies outside the text
/// measure. On a page break only the outer ends receive horizontal rules.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct ListingFrame {
    left: bool,
    right: bool,
    top: bool,
    bottom: bool,
}
impl ListingFrame {
    pub fn parse(spec: &str) -> Option<Self> {
        let edges = match spec {
            "single" => "tblr",
            "lines" => "tb",
            "topline" => "t",
            "bottomline" => "b",
            "none" => "",
            "tlr" | "blr" | "lr" | "tb" | "t" | "b" | "l" | "r" | "tl" | "tr" | "bl" | "br"
            | "tbl" | "tbr" | "tblr" => spec,
            _ => return None,
        };
        Some(Self {
            left: edges.contains('l'),
            right: edges.contains('r'),
            top: edges.contains('t'),
            bottom: edges.contains('b'),
        })
    }
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Style {
    pub bar: bool,
    pub listing: Option<ListingFrame>,
    pub weight: f32,
    /// Inner corner radius, in PDF points.
    pub radius: f32,
    pub balanced: bool,
    pub padding: [f32; 4],
    pub fill: [u8; 3],
    pub stroke: [u8; 3],
}
impl Style {
    pub fn parse(spec: &str) -> Result<Self, &'static str> {
        let mut it = spec.split_ascii_whitespace();
        let mut listing = None;
        let bar = match it.next() {
            Some("bar") => true,
            Some("frame") => false,
            Some("listing") => {
                listing = Some(
                    it.next()
                        .and_then(ListingFrame::parse)
                        .ok_or("invalid listing frame")?,
                );
                false
            }
            _ => return Err("invalid callout edge"),
        };
        let mut length = |limit: f32| {
            it.next()
                .and_then(|s| s.parse().ok())
                .filter(|v| (0.0..=limit).contains(v))
                .ok_or("invalid callout length")
        };
        let (weight, padding) = if listing.is_some() {
            const PT: f32 = 72. / 72.27;
            (0.4 * PT, [3. * PT; 4])
        } else {
            (
                length(32.)?,
                [length(144.)?, length(144.)?, length(144.)?, length(144.)?],
            )
        };
        let mut color = || {
            it.next()
                .and_then(|s| s.parse().ok())
                .ok_or("invalid callout color")
        };
        let fill = [color()?, color()?, color()?];
        let stroke = if listing.is_some() {
            [0; 3]
        } else {
            [color()?, color()?, color()?]
        };
        let mut it = it.peekable();
        let radius = if !bar && listing.is_none() && it.next_if_eq(&"round").is_some() {
            it.next()
                .and_then(|v| v.parse::<f32>().ok())
                .filter(|r| (0.0..=144.).contains(r))
                .ok_or("invalid callout radius")?
        } else {
            0.
        };
        let balanced = listing.is_none() && it.next_if_eq(&"balanced").is_some();
        if it.next().is_some() {
            return Err("extra callout arguments");
        }
        Ok(Self {
            bar,
            listing,
            weight,
            radius,
            balanced,
            padding,
            fill,
            stroke,
        })
    }
}

#[test]
fn optional_callout_corners_keep_old_frames_and_reject_invalid_dimensions() {
    let parse =
        |suffix: &str| Style::parse(&format!("frame 0.5 2 3 2 3 220 239 237 30 40 50{suffix}"));
    let sharp = parse("").unwrap();
    assert_eq!(sharp.radius, 0.);
    assert!(!sharp.balanced);
    let round = parse(" round 4.5 balanced").unwrap();
    assert_eq!(round.radius, 4.5);
    assert!(round.balanced);
    for suffix in [
        " round",
        " round NaN",
        " round -1",
        " round 145",
        " balanced balanced",
    ] {
        assert!(parse(suffix).is_err());
    }
}

#[derive(Default)]
pub struct Groups {
    open: Vec<usize>,
    groups: Vec<Group>,
}
struct Group {
    start: usize,
    body: Option<usize>,
    end: usize,
    style: Style,
}
impl Groups {
    pub fn record(&mut self, at: usize, spec: &str) -> Result<(), &'static str> {
        if let Some(options) = spec.strip_prefix("begin ") {
            if self.open.len() >= MAX_DEPTH {
                return Err("callouts nested too deeply");
            }
            let style = Style::parse(options)?;
            self.open.push(self.groups.len());
            self.groups.push(Group {
                start: at,
                body: None,
                end: at,
                style,
            });
            return Ok(());
        }
        let group = &mut self.groups[*self.open.last().ok_or("no callout to close")?];
        match spec {
            "body" if group.body.is_none() => group.body = Some(at),
            "end" if group.body.is_some() => {
                group.end = at;
                self.open.pop();
            }
            _ => return Err("invalid callout boundary"),
        }
        Ok(())
    }
    pub fn apply(self, paragraphs: &mut [Paragraph]) -> Result<(), &'static str> {
        if !self.open.is_empty() {
            return Err("unclosed callout");
        }
        for (id, g) in self.groups.into_iter().enumerate() {
            let head = g.body.ok_or("missing callout body")?;
            if !(g.start..=g.end).contains(&head) {
                return Err("invalid callout range");
            }
            for (n, p) in paragraphs
                .get_mut(g.start..g.end)
                .ok_or("callout outside document")?
                .iter_mut()
                .enumerate()
            {
                let i = g.start + n;
                let title = i < head;
                let first = i == g.start || i == head;
                let last = i + 1 == head || i + 1 == g.end;
                p.callouts.push(Layer {
                    id,
                    style: g.style,
                    title,
                    first,
                    last,
                    balanced_start: g.style.balanced && i == g.start,
                    balanced_end: g.style.balanced && i + 1 == g.end,
                });
                if title && i + 1 < g.end {
                    p.keep_next = true;
                }
                if !title && i == head && i != g.start {
                    p.block.before = 0;
                }
            }
        }
        Ok(())
    }
}
#[derive(Clone, Copy, PartialEq)]
pub(super) struct Layer {
    id: usize,
    style: Style,
    title: bool,
    first: bool,
    last: bool,
    pub(super) balanced_start: bool,
    pub(super) balanced_end: bool,
}
impl Layer {
    pub(super) fn balanced(&self) -> bool {
        self.style.balanced
    }
}
impl Layer {
    fn edges(self) -> (f32, f32) {
        let s = self.style;
        if s.listing.is_some() {
            return (0., 0.);
        }
        (
            s.padding[0] + s.weight,
            s.padding[2] + if s.bar { 0. } else { s.weight },
        )
    }
}
pub(super) fn insets(p: &Paragraph) -> (f32, f32) {
    p.callouts.iter().fold((0., 0.), |(l, r), layer| {
        let (a, b) = layer.edges();
        (l + a, r + b)
    })
}
pub(super) fn height(p: &Paragraph, first: bool, last: bool, up: &mut u64, down: &mut u64) {
    for layer in &p.callouts {
        let s = layer.style;
        // A listing is measured from line struts. Its rules must not
        // increase the ink of the first or last line of program text.
        if s.listing.is_some() {
            continue;
        }
        let line = if s.bar { 0. } else { s.weight };
        if first && layer.first {
            *up += ((s.padding[1] + line) * 1000.).round() as u64;
        }
        if last && layer.last {
            *down += ((s.padding[3] + line) * 1000.).round() as u64;
        }
    }
}

pub(super) fn listing_rules(p: &Paragraph) -> (bool, bool) {
    p.callouts
        .iter()
        .find_map(|l| {
            l.style
                .listing
                .map(|f| (l.first && f.top, l.last && f.bottom))
        })
        .unwrap_or_default()
}

struct Area {
    id: usize,
    paragraph: usize,
    left: f32,
    top: f32,
    right: f32,
    bottom: f32,
    title_bottom: Option<f32>,
    style: Style,
}
impl Area {
    fn paint(
        self,
        canvas: &mut dyn Page,
        rules: &mut Option<&mut BTreeMap<usize, Vec<SlideLayer>>>,
    ) -> Result<(), Error> {
        let s = self.style;
        let w = self.right - self.left;
        let h = self.bottom - self.top;
        if w <= 0. || h <= 0. {
            return Ok(());
        }
        // The editable Beamer writer consumes the very same rectangles as
        // the PDF painter, including only one copy per multi-line panel.
        let mut panel = |x, y, width, height, ink, radii| {
            let layer = SlideLayer {
                x,
                y,
                width,
                height,
                ink,
                radii,
                transition: None,
            };
            if let Some(rules) = rules.as_deref_mut() {
                rules.entry(self.paragraph).or_default().push(layer);
            }
            layer.paint(canvas)
        };
        if s.radius > 0. {
            // Paint two solid panels so the PDF and the editable Beamer
            // export agree even for a thick border or a very short box.
            let half = w.min(h) / 2.;
            let b = s.weight.min(half);
            let outer = (b + s.radius).min(half);
            if b > 0. || self.title_bottom.is_some() {
                panel(self.left, self.top, w, h, s.stroke, [outer; 2])?;
            }
            if b < half {
                let inner = outer - b;
                let y = self
                    .title_bottom
                    .unwrap_or(self.top + b)
                    .max(self.top + b)
                    .min(self.bottom - b);
                let height = self.bottom - b - y;
                if height > 0. {
                    let radius = inner.min(height / 2.);
                    let top = if self.title_bottom.is_none() {
                        radius
                    } else {
                        0.
                    };
                    panel(self.left + b, y, w - 2. * b, height, s.fill, [top, radius])?;
                }
            }
            return Ok(());
        }
        let mut rule = |x, y, width, height, ink| panel(x, y, width, height, ink, [0.; 2]);
        rule(self.left, self.top, w, h, s.fill)?;
        if let Some(y) = self.title_bottom {
            rule(self.left, self.top, w, y - self.top, s.stroke)?;
        }
        let b = s.weight.min(w).min(h);
        if b > 0. {
            if s.listing.is_none_or(|f| f.left) {
                rule(self.left, self.top, b, h, s.stroke)?;
            }
            if !s.bar && s.listing.is_none_or(|f| f.right) {
                rule(self.right - b, self.top, b, h, s.stroke)?;
            }
            if !s.bar && s.listing.is_none_or(|f| f.top) {
                rule(self.left, self.top, w, b, s.stroke)?;
            }
            if !s.bar && s.listing.is_none_or(|f| f.bottom) {
                rule(self.left, self.bottom - b, w, b, s.stroke)?;
            }
        }
        Ok(())
    }
}
pub(super) fn paint(
    canvas: &mut dyn Page,
    lines: &[Row],
    paragraphs: &[Paragraph],
    step: usize,
    mut rules: Option<&mut BTreeMap<usize, Vec<SlideLayer>>>,
    bounds: impl Fn(&Row) -> (f32, f32, f32, bool),
) -> Result<(), Error> {
    let depth = lines
        .iter()
        .map(|r| paragraphs[r.paragraph].callouts.len())
        .max()
        .unwrap_or(0);
    for n in 0..depth {
        let mut area: Option<Area> = None;
        for row in lines {
            let p = &paragraphs[row.paragraph];
            if p.slide.as_ref().is_some_and(|slide| slide.step > step) {
                continue;
            }
            let Some(layer) = p.callouts.get(n) else {
                continue;
            };
            let (x, y, width, last_row) = bounds(row);
            let (mut left, mut right) = (x, x + width);
            let mut top = y + (row.baseline as f32 - row.up as f32) / 1000.;
            let mut bottom = y + (row.baseline as f32 + row.down as f32) / 1000.;
            for parent in &p.callouts[..n] {
                let (l, r) = parent.edges();
                left += l;
                right -= r;
                if parent.first && layer.first {
                    top += parent.style.padding[1];
                }
                if parent.last && layer.last {
                    bottom -= parent.style.padding[3];
                }
            }
            let mut style = layer.style;
            if let Some(f) = &mut style.listing {
                let margin = style.padding[0] + style.weight;
                left += p.composition.side.unwrap_or_default() - margin;
                right += margin;
                f.top &= layer.first && row.glyphs.start == 0;
                f.bottom &= layer.last && last_row;
                if f.top {
                    top -= margin;
                }
                if f.bottom {
                    bottom += margin;
                }
            }
            if area.as_ref().is_some_and(|a| {
                a.id != layer.id || (left - a.left).abs() > 0.1 || (right - a.right).abs() > 0.1
            }) {
                area.take().unwrap().paint(canvas, &mut rules)?;
            }
            let a = area.get_or_insert(Area {
                id: layer.id,
                paragraph: row.paragraph,
                left,
                top,
                right,
                bottom,
                title_bottom: None,
                style,
            });
            if let (Some(edges), Some(current)) = (&mut a.style.listing, style.listing) {
                edges.bottom |= current.bottom;
            }
            if layer.title {
                a.title_bottom = Some(bottom);
            }
            a.top = a.top.min(top);
            a.bottom = a.bottom.max(bottom);
        }
        if let Some(a) = area {
            a.paint(canvas, &mut rules)?;
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    const STYLE: &str = "begin bar 2 6 1 3 1 250 240 240 0 100 100";
    #[test]
    fn listing_edges_follow_the_excerpts_and_leave_the_measure_intact() {
        for (frame, top, bottom) in [
            ("tlr", true, false),
            ("blr", false, true),
            ("single", true, true),
            ("lr", false, false),
            ("none", false, false),
        ] {
            let mut g = Groups::default();
            g.record(0, &format!("begin listing {frame} 247 247 247"))
                .unwrap();
            g.record(0, "body").unwrap();
            g.record(3, "end").unwrap();
            let mut ps = vec![Paragraph::default(); 3];
            g.apply(&mut ps).unwrap();
            assert_eq!(insets(&ps[0]), (0., 0.));
            assert_eq!(listing_rules(&ps[0]), (top, false));
            assert_eq!(listing_rules(&ps[1]), (false, false));
            assert_eq!(listing_rules(&ps[2]), (false, bottom));
        }
    }
    #[test]
    fn title_and_body_keep_distinct_padding() {
        let mut g = Groups::default();
        for (i, name) in [(0, STYLE), (1, "body"), (3, "end")] {
            g.record(i, name).unwrap();
        }
        let mut p = vec![Paragraph::default(); 4];
        g.apply(&mut p).unwrap();
        assert!(p[0].keep_next);
        assert_eq!(insets(&p[1]), (8., 3.));
        assert_eq!(insets(&p[3]), (0., 0.));
        let mut u = 0;
        let mut d = 0;
        height(&p[1], true, true, &mut u, &mut d);
        assert_eq!((u, d), (1000, 0));
        height(&p[2], true, true, &mut u, &mut d);
        assert_eq!((u, d), (1000, 1000));
    }
    #[test]
    fn bounded_and_matched() {
        let mut g = Groups::default();
        assert!(g.record(0, "body").is_err());
        assert!(g.record(0, &STYLE.replace("250", "500")).is_err());
        assert!(g.record(0, &STYLE.replace("2 ", "NaN ")).is_err());
        g.record(0, STYLE).unwrap();
        assert!(g.record(0, "end").is_err());
        assert!(g.apply(&mut []).is_err());
    }
}
