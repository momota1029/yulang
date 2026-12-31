//! Dimensions of the default Beamer theme, in TeX points until the last
//! conversion to PDF millipoints. A frame is laid out once for all steps.
//! Sources: size*.clo, beamerbaseframe.sty, beamerbaseframecomponents.sty,
//! beamerouterthemedefault.sty and the fontdimens of cmss*.tfm.
use super::{Format, Paragraph, Row, Zone};

const PT: f64 = 72. / 72.27;
const CM: f64 = 72. / 2.54;
#[derive(Clone, Copy, PartialEq)]
pub(super) struct Setting {
    pub(super) quad: f32,
    size: u8,
    align: u8,
    columns: u8,
    floating: bool,
    x: u32,
    lead: f32,
}

#[derive(Clone, Copy)]
struct Sizes {
    em: f32,
    lead: f32,
    quad: f32,
    large: f32,
    large_lead: f32,
}
impl Sizes {
    fn read(size: u8) -> Self {
        // The quad of the optical design is not necessarily one point-size.
        let (em, lead, quad, large, large_lead) = match size {
            8 => (8., 9.5, 8.5, 10.95, 12.),
            9 => (9., 10.95, 9.25, 10.95, 13.),
            10 => (10., 12., 10., 14.4, 18.),
            11 => (10.95, 13.6, 10.95, 14.4, 18.),
            _ => (12., 14.5, 11.75, 17.28, 22.),
        };
        Self {
            em,
            lead,
            quad,
            large,
            large_lead,
        }
    }
}

pub(super) fn sans_quad(size: u8) -> f32 {
    Sizes::read(size).quad
}

impl Paragraph {
    pub fn beamer_frame(
        frame: &mut [Paragraph],
        spec: &str,
        fonts: super::SlideFonts,
    ) -> Result<(), String> {
        let mut args = spec.split_ascii_whitespace();
        let error = "invalid Beamer frame settings";
        let size = args
            .next()
            .and_then(|s| s.parse::<u8>().ok())
            .filter(|s| (8..=12).contains(s))
            .ok_or(error)?;
        let align = args
            .next()
            .filter(|s| matches!(*s, "t" | "b" | "s" | "c"))
            .ok_or(error)?
            .as_bytes()[0];
        let coordinate = |s: &str| {
            s.parse::<u32>()
                .ok()
                .filter(|&v| v < 2_000_000)
                .ok_or(error)
        };
        let margin = coordinate(args.next().ok_or(error)?)?;
        let columns = args
            .next()
            .filter(|s| matches!(*s, "T" | "t" | "b" | "c" | "-"))
            .ok_or(error)?
            .as_bytes()[0];
        let japanese = match args.clone().next() {
            Some("mincho" | "medium" | "ptex") => args.next().unwrap(),
            _ => "",
        };
        // Empty columns need no rows but must still have valid dimensions.
        for (index, edge) in args.clone().filter(|&s| s != "float").enumerate() {
            if index >= 16 {
                return Err(error.into());
            }
            coordinate(edge)?;
        }
        let mut edges = args;
        let mut dim = Sizes::read(size);
        // With Japanese fonts a full-width em follows the actual
        // point size, not the quad of a Computer Modern optical font.
        if frame.iter().any(|p| {
            p.text
                .chars()
                .any(|c| matches!(c, '\u{3000}'..='\u{9fff}' | '\u{ff00}'..='\u{ffef}'))
        }) {
            dim.quad = dim.em;
        }
        let mut previous = None;
        let mut left = margin;
        let mut floating = false;
        for p in frame {
            let slide = p.slide.as_deref().ok_or(error)?;
            let title = slide.title;
            if slide.panel != previous {
                previous = slide.panel;
                floating = false;
                left = if let Some(panel) = previous {
                    match edges.next() {
                        Some("float") => {
                            floating = !panel.wrap;
                            panel.x * 1000
                        }
                        Some(edge) => coordinate(edge)?,
                        None => panel.x * 1000,
                    }
                } else {
                    margin
                };
            }
            let (em, lead) = if title {
                // The native slide class supplies a bold heading. The Beamer
                // default frametitle is medium sans-serif in structure.fg.
                p.set_initial_ink([51, 51, 179]);
                for run in &mut p.runs {
                    if run.face == 1 {
                        run.face = 0;
                    }
                }
                (dim.large, dim.large_lead)
            } else {
                let explicit = p
                    .runs
                    .iter()
                    .filter_map(|r| r.size)
                    .next()
                    .filter(|&s| s >= 5. && s <= 48. && (s - f32::from(size)).abs() > 0.01);
                if let Some(v) = explicit {
                    (v, v * 1.2)
                } else {
                    (dim.em, dim.lead)
                }
            };
            let st = Setting {
                quad: dim.quad,
                size,
                align,
                columns,
                floating,
                x: left,
                lead,
            };
            let style = Format {
                heading: None,
                box_line: None,
                running: false,
                dx: 0,
                baseline: 0,
                zone: Zone::Fixed,
                layer: None,
                hang: 0.,
                stock: Some(st),
                flow: None,
                liberation: false,
                ptex: japanese == "ptex",
                width_delta: 0,
                label: None,
                cell_width: None,
                symbol_advance: None,
            };
            p.typeset_slide(
                style,
                (
                    "ja",
                    japanese,
                    (em * 1000.).round() as i32,
                    (lead * 1000.).round() as i32,
                ),
                fonts,
                false,
            );
        }
        Ok(())
    }
}

fn tag(p: &Paragraph) -> Option<Setting> {
    p.slide_format?.stock
}
fn item(p: &Paragraph) -> bool {
    p.slide_format.is_some_and(|f| f.hang > 0.)
}
fn mp(value: f64) -> u64 {
    (value * 1000.).round() as u64
}
fn offset(row: &mut Row, x: f64, y: f64) {
    row.baseline = mp(y).max(row.up);
    if let Some((left, _)) = &mut row.area {
        *left = x as f32;
    }
}

#[derive(Clone, Copy, Default)]
struct BoxSize {
    base: f64,
    down: f64,
    item: bool,
    display: bool,
}
impl BoxSize {
    fn add(&mut self, row: &Row, p: &Paragraph, first: bool, dim: Sizes) {
        let list = item(p);
        let display = p.display_math;
        let height = row.up as f64 * 0.001;
        let lead = f64::from(tag(p).unwrap().lead) * PT;
        let mut skip = 0.;
        if first {
            skip += f64::from(p.block.before);
            if list || self.item {
                skip += 3. * PT;
            }
        }
        let natural =
            lead.max(self.down + height + if self.down + height > lead { PT } else { 0. });
        let distance = if display {
            self.down + height + f64::from(dim.em) * PT
        } else if self.display {
            natural + f64::from(dim.em) * PT
        } else {
            natural
        };
        self.base += skip + distance;
        self.down = row.down as f64 * 0.001;
        self.item = list;
        self.display = display;
    }
    fn height(self) -> f64 {
        self.base + self.down + if self.item { 3. * PT } else { 0. }
    }
}

/// Return proposed origins first. Keep the already checked native layout
/// if the class skips would overflow or a placed drawing wraps body text.
pub(in super::super) fn position(rows: &mut [Row], ps: &[Paragraph], height: f32) -> bool {
    let Some(st) = rows.first().and_then(|r| tag(&ps[r.paragraph])) else {
        return false;
    };
    if rows.iter().any(|r| tag(&ps[r.paragraph]).is_none()) {
        return false;
    }
    let dim = Sizes::read(st.size);
    let top = rows.partition_point(|r| ps[r.paragraph].slide.as_ref().is_some_and(|s| s.title));
    let (title, body) = rows.split_at_mut(top);
    let mut head = 0.;
    if title.iter().any(|r| ps[r.paragraph].byte_len() > 0) {
        let pitch = f64::from(dim.large_lead) * PT;
        let ex = if st.size == 12 {
            7.43889
        } else {
            f64::from(dim.large) * 4. / 9.
        } * PT;
        // \vbox{}\vskip-1ex and a pair of \struts enclosed by sep=.3cm.
        head = PT + 0.3 * CM - ex;
        for r in title {
            head += pitch;
            offset(r, 0.3 * CM, head);
        }
        head += 0.3 * pitch - ex + 0.25 * f64::from(st.quad) * PT;
    }
    let mut origins = Vec::with_capacity(body.len());
    let mut layout = BoxSize::default();
    let mut i = 0;
    let floating = |r: &Row| tag(&ps[r.paragraph]).is_some_and(|s| s.floating);
    while i < body.len() {
        // Absolute, non-wrapping editor objects have already been laid
        // out in their own panel. Leave those coordinates alone, also
        // when a panel immediately follows a group of columns.
        if floating(&body[i]) {
            origins.push(0.);
            i += 1;
            continue;
        }
        let p = &ps[body[i].paragraph];
        if p.slide.as_ref().and_then(|s| s.panel).is_none() {
            layout.add(
                &body[i],
                p,
                i == 0 || body[i].paragraph != body[i - 1].paragraph,
                dim,
            );
            origins.push(layout.base);
            i += 1;
            continue;
        }
        if st.columns == b'-' {
            return false;
        }
        let begin = i;
        let mut up: f64 = 0.;
        let mut down: f64 = 0.;
        while i < body.len() && !floating(&body[i]) {
            let panel = |r: &Row| ps[r.paragraph].slide.as_ref().and_then(|s| s.panel);
            let Some(group) = panel(&body[i]) else { break };
            if group.wrap {
                return false;
            }
            let first = i;
            let mut content = BoxSize::default();
            let ascent = body[i].up as f64 * 0.001;
            while i < body.len() && panel(&body[i]) == Some(group) {
                let r = &body[i];
                content.add(
                    r,
                    &ps[r.paragraph],
                    i == first || r.paragraph != body[i - 1].paragraph,
                    dim,
                );
                origins.push(content.base);
                i += 1;
            }
            let first_lead = origins[first] - ascent;
            let full = content.height() - first_lead;
            // [T] opens an empty first line followed by a negative x-height.
            let pivot = match st.columns {
                b'T' => f64::from(dim.em) * 4. / 9. * PT,
                b't' => ascent,
                b'b' => full - content.down,
                _ => 0.5 * full + f64::from(dim.em) * 0.25 * PT,
            };
            for origin in &mut origins[first..i] {
                *origin -= first_lead + pivot;
            }
            if st.columns != b'T' {
                up = up.max(pivot);
            }
            down = down.max(full - pivot);
        }
        layout.base += (f64::from(dim.lead) * PT).max(up + layout.down);
        layout.down = down;
        layout.item = false;
        layout.display = false;
        for origin in &mut origins[begin..i] {
            *origin += layout.base;
        }
    }
    let bottom = f64::from(height) - 4. * PT;
    let remaining = bottom - head - layout.height();
    if remaining < 0. {
        return false;
    }
    head += match st.align {
        b't' => (0.2 * CM).min(remaining),
        b'b' => remaining,
        b's' => 0.,
        _ => remaining * 0.4,
    };
    for (r, base) in body.iter_mut().zip(origins) {
        if floating(r) {
            continue;
        }
        let x = f64::from(tag(&ps[r.paragraph]).unwrap().x) * 0.001;
        offset(r, x, base + head);
    }
    true
}
