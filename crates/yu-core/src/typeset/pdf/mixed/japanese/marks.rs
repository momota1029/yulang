//! Inline rules stay attached to the paragraph and break at the same
//! shaped clusters as its text. Formulae count as individual objects.
use super::super::{
    DiagramPath, Page,
    runs::{InlineFrame, Shaped},
};
use super::{BlockStyle, Content, Error, Layout, Paragraph, Row};
use krilla::geom::Point;

#[derive(Clone, Copy, PartialEq)]
pub(super) enum Line {
    Under,
    Double,
    Wave,
    Strike,
    Frame,
    Fill([u8; 3], bool),
    Badge([u8; 3], bool),
    Qed(u16),
}

fn color(value: &str) -> Result<[u8; 3], &'static str> {
    let mut fields = value.split_ascii_whitespace();
    let mut rgb = [0; 3];
    for channel in &mut rgb {
        *channel = fields
            .next()
            .and_then(|n| n.parse().ok())
            .ok_or("invalid inline color")?;
    }
    fields
        .next()
        .is_none()
        .then_some(rgb)
        .ok_or("invalid inline color")
}
pub(super) fn weight(tag: &str) -> Result<u16, &'static str> {
    tag.parse()
        .ok()
        .filter(|n| (1..=4000).contains(n))
        .ok_or("invalid proof rule")
}

// amsthm's \openbox is .675em high. Its .77778em width is encoded
// as 778 thousandths of the local em in the inline glue.
fn proof_height(width: f32) -> f32 {
    0.675 * (width / 0.778)
}

impl Paragraph {
    pub(in super::super) fn measure_proof_boxes(&self, dims: &mut [(f64, u64, u64)], scale: f64) {
        // Only the marked glue contributes ink. The preceding stretchable
        // gap, and any earlier lines of the proof, keep their own heights.
        for &(start, _, style) in &self.composition.lines {
            if let Line::Qed(_) = style
                && let Ok(i) = self.runs.binary_search_by_key(&start, |run| run.start)
                && let Content::Glue(g) = self.runs[i].content
            {
                let width = f64::from(self.glues[g].width) * dims[i].0 * scale;
                dims[i].1 = proof_height(width as f32).round() as u64;
            }
        }
    }
}

fn proof_box(
    canvas: &mut dyn Page,
    x: f32,
    y: f32,
    w: f32,
    weight: u16,
    ink: [u8; 3],
) -> Result<(), Error> {
    // amsthm's openbox places two horizontal .6em rules
    // between vertical rules inside a centered .77778em box.
    let quad = w / 0.778;
    let thick = (f32::from(weight) / 1000.).min(0.08 * quad);
    let height = proof_height(w);
    let width = 0.6 * quad + 2. * thick;
    let left = x + (w - width) * 0.5;
    for edge in [left, left + width - thick] {
        canvas.rule(edge, y - height, thick, height, ink)?;
    }
    for edge in [y - height, y - thick] {
        canvas.rule(left + thick, edge, width - 2. * thick, thick, ink)?;
    }
    Ok(())
}

impl Layout {
    pub fn line_mark(
        &mut self,
        paragraph: usize,
        byte: usize,
        tag: &str,
    ) -> Result<(), &'static str> {
        let style = match tag {
            "end" => {
                let (at, a, style) = self.open_lines.pop().ok_or("unmatched line end")?;
                if at != paragraph || byte < a {
                    return Err("rule crosses a paragraph");
                }
                if a != byte {
                    self.blocks
                        .entry(at)
                        .or_default()
                        .lines
                        .push((a, byte, style));
                }
                return Ok(());
            }
            "under" => Line::Under,
            "double" => Line::Double,
            "wave" => Line::Wave,
            "strike" => Line::Strike,
            "frame" => Line::Frame,
            _ if tag.starts_with("fill ") => Line::Fill(color(&tag[5..])?, false),
            _ if tag.starts_with("fill-strut ") => Line::Fill(color(&tag[11..])?, true),
            _ if tag.starts_with("disc ") || tag.starts_with("ring ") => {
                Line::Badge(color(&tag[5..])?, tag.starts_with("disc "))
            }
            _ if tag.starts_with("qed ") => Line::Qed(weight(&tag[4..])?),
            _ => return Err("invalid inline rule"),
        };
        if self.open_lines.len() > 64 {
            return Err("too many nested rules");
        }
        self.open_lines.push((paragraph, byte, style));
        Ok(())
    }
}
impl BlockStyle {
    pub(in super::super) fn frames(&self) -> impl Iterator<Item = InlineFrame> + '_ {
        self.lines.iter().filter_map(|&(a, b, line)| {
            let fill = match line {
                Line::Frame => None,
                Line::Fill(_, strut) => Some(strut),
                _ => return None,
            };
            Some(InlineFrame {
                bytes: a..b,
                fill,
                up: 0,
                down: 0,
            })
        })
    }

    pub(in super::super) fn frame_unit(&self, size: f32) -> f32 {
        if self.quad > 0. { self.quad } else { size }
    }
    pub(in super::super) fn draw_lines(
        &self,
        canvas: &mut dyn Page,
        row: &Row,
        runs: &Shaped,
        x: impl Fn(usize) -> f32,
        end: Point,
        em: f32,
    ) -> Result<(), Error> {
        let y = end.y;
        if let Some(weight) = self.qed
            && row.glyphs.end == runs.glyphs.items.len()
        {
            let w = self.quad * 0.77778;
            let baseline = if self.tag.is_some() {
                y + row.down as f32 / 1000.
            } else {
                y
            };
            proof_box(canvas, end.x - w, baseline, w, weight, [0; 3])?;
        }
        if self.lines.is_empty() {
            return Ok(());
        }
        let items = &runs.glyphs.items[row.glyphs.clone()];
        let first = row.glyphs.start;
        // Spans close from the inside out. Paint enclosing backgrounds
        // first so that they do not cover a nested highlight or underline.
        let background = |line: &&(usize, usize, Line)| matches!(line.2, Line::Fill(..));
        for &(a, b, style) in self
            .lines
            .iter()
            .rev()
            .filter(background)
            .chain(self.lines.iter().filter(|line| !background(line)))
        {
            let i = first + items.partition_point(|g| g.text_range.end <= a);
            let j = first + items.partition_point(|g| g.text_range.start < b);
            if i >= j {
                continue;
            }
            let w = x(j) - x(i);
            if w <= 0.0 {
                continue;
            }
            let pos = runs.colors.partition_point(|&(k, _)| k <= i);
            let ink = runs.colors[..pos].last().map_or([0; 3], |&(_, c)| c);
            if let Line::Qed(weight) = style {
                proof_box(canvas, x(i), y, w, weight, ink)?;
                continue;
            }
            if let Line::Badge(rgb, solid) = style {
                let radius = (w * 0.5).clamp(4.0, 12.0);
                let points = (0..48)
                    .map(|n| {
                        let theta = n as f32 * (std::f32::consts::TAU / 48.0);
                        [radius * theta.cos(), radius * theta.sin()]
                    })
                    .collect();
                canvas.diagram_path(
                    Point::from_xy(x(i) + w * 0.5, y - 2.125),
                    &DiagramPath {
                        points,
                        closed: true,
                        width: if solid { 0.0 } else { 0.4 },
                        ink: rgb,
                        fill: solid.then_some(rgb),
                        dash: None,
                    },
                )?;
                continue;
            }
            if matches!(style, Line::Frame | Line::Fill(..)) {
                let Some(frame) = runs.frames.iter().find(|f| f.bytes == (a..b)) else {
                    continue;
                };
                let thick = (self.frame_unit(em) * 0.04).min(w / 2.);
                let top = y - frame.up as f32 / 1000.;
                let bottom = y + frame.down as f32 / 1000.;
                if let Line::Fill(rgb, _) = style {
                    canvas.rule(x(i), top, w, bottom - top, rgb)?;
                    continue;
                }
                for v in [top, bottom - thick] {
                    canvas.rule(x(i), v, w, thick, ink)?;
                }
                for u in [x(i), x(j) - thick] {
                    canvas.rule(u, top, thick, bottom - top, ink)?;
                }
                continue;
            }
            let thick = em * 0.04;
            let base = y + if style == Line::Strike {
                -0.25 * em
            } else {
                0.26 * em
            };
            if style == Line::Wave {
                let count = ((w / (em * 0.12)).round() as usize).clamp(2, 8192);
                let points = (0..=count)
                    .map(|k| {
                        [
                            w * k as f32 / count as f32,
                            if k % 2 == 0 { 0. } else { 0.10 * em },
                        ]
                    })
                    .collect();
                canvas.diagram_path(
                    Point::from_xy(x(i), base),
                    &DiagramPath {
                        points,
                        closed: false,
                        width: thick,
                        ink,
                        fill: None,
                        dash: None,
                    },
                )?;
            } else {
                canvas.rule(x(i), base, w, thick, ink)?;
                if style == Line::Double {
                    canvas.rule(x(i), base + 0.12 * em, w, thick, ink)?;
                }
            }
        }
        Ok(())
    }
}
