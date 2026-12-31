//! Stack the editable tcolorbox subset on a Beamer slide. Measure the
//! actual styled paragraphs before drawing the panels. Keep a separate
//! cursor in each column and rejoin them for source tags and closing bars.
use super::super::super::{
    Book, Content, Data, DiagramPath, Error, Geometry, Page, Paragraph, Point, Row, Shaper,
    SlideLayer, runs,
};
use super::super::Flow;
use std::num::NonZeroU32;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) enum Zone {
    Fixed,
    Panel,
    Left,
    Right,
    Body,
    Recall,
    Source,
    Closing,
    FillClosing,
    Aside,
}
use Zone::*;
impl Zone {
    pub(super) fn read(key: &str) -> Result<Self, String> {
        Ok(match key {
            "" => Fixed,
            "panel" => Panel,
            "left" => Left,
            "right" => Right,
            "body" => Body,
            "recall" => Recall,
            "source" => Source,
            "closing" => Closing,
            "fill-closing" => FillClosing,
            "aside" => Aside,
            _ => return Err("invalid slide area".into()),
        })
    }
    pub(super) fn boxed(self) -> bool {
        matches!(self, Panel | Left | Right)
    }
}

#[derive(Clone, Copy, PartialEq)]
pub(super) struct Layer {
    pub(super) x: f32,
    pub(super) y: f32,
    pub(super) width: f32,
    pub(super) height: f32,
}

// Explicit list markers, bullet glyphs and bibliography labels end in a
// dedicated glue. Measure the actual face selected for each marker.
fn label_gap(p: &Paragraph) -> Option<(usize, usize)> {
    let flow = p.slide_format?.flow?;
    let (name, _) = p.text.split_once('\u{fffc}')?;
    if flow.bibliography.is_some() {
        if !name.trim_start().starts_with('[') || !name.ends_with(']') {
            return None;
        }
    } else if flow.marker == super::marker::Kind::Default
        && flow.side != 'v'
        && name.trim_start() != "•"
    {
        return None;
    }
    p.runs
        .iter()
        .enumerate()
        .find_map(|(i, r)| match r.content {
            Content::Glue(g) if r.start == name.len() => Some((i, g)),
            _ => None,
        })
}

fn arrange_labels(ps: &mut [Paragraph], widths: &[f32]) {
    let entry = |p: &Paragraph| {
        p.slide_format
            .and_then(|f| f.flow)
            .and_then(|f| f.bibliography.map(|gap| (f.side, gap)))
    };
    let mut at = 0;
    for group in ps.chunk_by_mut(|a, b| entry(a) == entry(b)) {
        let samples = &widths[at..at + group.len()];
        at += group.len();
        if entry(&group[0]).is_none() {
            // Beamer right aligns list markers immediately before labelsep.
            // A bibliography instead reserves the same box for every label.
            for (p, &w) in group.iter_mut().zip(samples) {
                if let Some((run, glue)) = label_gap(p) {
                    let em = p.runs[run].size.unwrap_or(p.composition.quad);
                    let gap = em * p.glues[glue].width as f32 / 1000.;
                    p.glues[glue].keep = true;
                    let flow = p.slide_format.unwrap().flow.unwrap();
                    if flow.marker.projected() {
                        let gap = flow.projected_gap(w);
                        p.glues[glue].width = (1000. * gap / em).round() as u32;
                        p.slide_format.as_mut().unwrap().hang = w + gap;
                    } else if flow.side == 'v' {
                        // Beamer's default description width is 2cm.
                        let sep = 0.5 * flow.quad() * 72.0 / 72.27;
                        let edge = 72.0 / 2.54 * 2. + sep;
                        p.composition.side = Some(edge);
                        p.glues[glue].width = (1000. * sep / em).round() as u32;
                        p.slide_format.as_mut().unwrap().hang = (w + sep).min(edge);
                    } else {
                        let side = p.composition.side.unwrap_or(2. * em);
                        p.slide_format.as_mut().unwrap().hang = (w + gap).min(side);
                    }
                }
            }
            continue;
        }
        let flow = group[0].slide_format.unwrap().flow.unwrap();
        if flow.side == 'y' {
            continue;
        }
        let widest = samples.iter().copied().fold(0., f32::max);
        let sep = 0.5 * flow.quad() * 72.0 / 72.27;
        let edge = widest + sep;
        if widest <= 0. || edge > flow.measure().unwrap_or(0) as f32 * 0.00065 {
            continue;
        }
        for (p, &w) in group.iter_mut().zip(samples) {
            if let Some((run, glue)) = label_gap(p) {
                let em = p.runs[run].size.unwrap_or(p.composition.quad);
                let g = &mut p.glues[glue];
                g.width = (1000. * (edge - w) / em).round() as u32;
                g.keep = true;
                p.slide_format.as_mut().unwrap().hang = edge;
            }
            p.composition.side = Some(edge);
            p.composition.left_only = true;
        }
    }
}

fn measure(
    ps: &mut [Paragraph],
    data: &[Data],
    book: &Book,
    gap: f32,
    budget: &mut usize,
    mut widths: Option<&mut [f32]>,
) -> Result<Vec<Row>, Error> {
    let mut shapers = data
        .iter()
        .map(|d| Shaper::new(d.as_ref()))
        .collect::<Result<Vec<_>, _>>()?;
    let geo = Geometry::for_body(
        &book.settings,
        &shapers[0],
        book.width(),
        book.height(),
        book.frame,
    )?;
    let mut flow = Flow::new(ps, book, gap)?.ok_or(Error::Geometry)?;
    let mut rows = Vec::new();
    let mut previous = None;
    let mut short = Vec::new();
    for (i, p) in ps.iter().enumerate() {
        let start = rows.len();
        let (shaped, _) = runs::reflow(
            p,
            i,
            &mut shapers,
            &geo,
            None,
            budget,
            &mut rows,
            Vec::new(),
            Some(&mut flow),
        )?;
        if let Some(widths) = widths.as_deref_mut()
            && let Some((run, _)) = label_gap(p)
        {
            let end = shaped.owners.partition_point(|&j| j < run);
            widths[i] = shaped.glyphs.position(end) as f32 * geo.scale;
        }
        if let Some(widths) = widths.as_deref_mut()
            && p.slide_cell.as_ref().is_some_and(|c| c.natural())
        {
            let g = &shaped.glyphs;
            for r in &rows[start..] {
                let span = g.position(r.glyphs.end) - g.position(r.glyphs.start);
                widths[i] = widths[i].max(span as f32 * geo.scale);
            }
        }
        let Some(style) = p.slide_format.and_then(|s| s.flow) else {
            continue;
        };
        // Compare TeX's predisplay size with the left edge of the
        // actual formula. Only the last visible line counts, including
        // its indent and the shaped advances of any inline objects.
        if p.display_math {
            if let Some((last, end)) = previous.take()
                && style.same_column(last)
                && rows.get(start).is_some_and(|r| end <= r.inset * geo.scale)
            {
                short.push(i);
            }
        } else if let Some(r) = rows[start..].last() {
            let g = &shaped.glyphs;
            let width = g.position(r.glyphs.end) - g.position(r.glyphs.start);
            let end = (r.inset + width as f32) * geo.scale;
            previous = Some((style, end + 2. * p.composition.quad));
        }
    }
    for i in short {
        if let Some(f) = ps[i].slide_format.as_mut().and_then(|s| s.flow.as_mut()) {
            f.short_display = true;
        }
    }
    Ok(rows)
}

fn stack(ps: &mut [Paragraph], rows: &[Row], book: &Book, ratio: f32) -> Result<bool, Error> {
    let mut at = 0;
    let mut column = [0u64; 2];
    let ceiling = (book.settings.height * 1000.) as u64;
    let limit = ceiling.saturating_sub(15100);
    let mut source = false;
    while at < rows.len() {
        let first = rows[at].paragraph;
        let panel = ps[first]
            .slide
            .as_ref()
            .and_then(|s| s.panel)
            .ok_or(Error::Geometry)?;
        let tag = ps[first].slide_format.ok_or(Error::Geometry)?;
        let z = tag.zone;
        let mut end = at + 1;
        while end < rows.len()
            && ps[rows[end].paragraph].slide.as_ref().and_then(|s| s.panel) == Some(panel)
        {
            end += 1;
        }
        let mut y = match z {
            Left => column[0],
            Right | Aside => column[1],
            _ => column[0].max(column[1]),
        }
        .max(u64::from(tag.baseline));
        if z == Source || z == FillClosing && !source {
            // Both the author's vfill and the Beamer bottom skip have
            // order fill. Each takes half of the remaining vertical space.
            let reserve = if z == Source {
                if end < rows.len() { 32500 } else { 11600 }
            } else {
                17700
            };
            y += limit.saturating_sub(y + reserve) / 2;
        }
        let top = y;
        let mut cursor = at;
        let mut last = 0;
        let mut down = 0;
        let mut previous_display = false;
        let mut title_depth = 0;
        while cursor < end {
            let r = &rows[cursor];
            let p = &mut ps[r.paragraph];
            let meta = p.slide_format.as_mut().ok_or(Error::Geometry)?;
            let mut next = cursor + 1;
            while next < end && rows[next].paragraph == r.paragraph {
                next += 1;
            }
            let display = p.display_math;
            let pitch = p.line_pitch.map_or(12000, |n| u64::from(n.get()));
            let first_line = cursor == at;
            let base = if first_line {
                let pad = if z.boxed() {
                    11272
                } else {
                    match z {
                        Recall => 10000,
                        Source => 7600,
                        Closing | FillClosing => 12266,
                        Body => {
                            if display {
                                18500
                            } else if pitch <= 11000 {
                                8966
                            } else {
                                10550
                            }
                        }
                        _ => 9200,
                    }
                };
                y + pad.max(r.up + if z.boxed() { 2450 } else { 0 })
            } else if z.boxed() && r.paragraph == first + 1 {
                last + (17097 + title_depth).max(down + r.up + 3800)
            } else {
                let natural = if display || previous_display {
                    down + r.up + if z.boxed() { 10150 } else { 9750 }
                } else if meta.hang > 0. {
                    pitch + if pitch < 12500 { 3985 } else { 2989 }
                } else {
                    pitch
                };
                last + natural.max(down + r.up + 600)
            };
            if z.boxed() && first_line {
                title_depth = r.down.max(1150);
            }
            meta.baseline = u32::try_from(base).map_err(|_| Error::Overflow)?;
            last = base + rows[next - 1].baseline.saturating_sub(r.baseline);
            down = rows[next - 1].down;
            previous_display = display;
            cursor = next;
        }
        let note = matches!(z, Closing | FillClosing);
        let end_pad = if z.boxed() {
            (down + 5823).max(if previous_display { 8200 } else { 6973 })
        } else if note {
            (down + 3660).max(4982)
        } else if z == Recall {
            down + 3250
        } else if z == Source {
            (down + 3410).max(4770)
        } else {
            down + 3650
        };
        let y_end = last + end_pad;
        if y_end > limit {
            return Ok(false);
        }
        if z.boxed() || note || z == Recall {
            let inset = if note { 8.812 } else { 7.816 };
            let x = panel.x as f32 + tag.dx as f32 / 1000. - inset;
            let width = if z == Left || z == Right {
                panel.width as f32 + 2. * inset
            } else {
                book.settings.width - 2. * x
            };
            if x < 0. || width <= 0. || x + width > book.settings.width + 0.1 {
                return Err(Error::Geometry);
            }
            ps[first].slide_format.as_mut().unwrap().layer = Some(Layer {
                x,
                y: top as f32 / 1000.,
                width,
                height: (y_end - top) as f32 / 1000.,
            });
        }
        y = y_end
            + if z.boxed() || z == Recall {
                (2989. * ratio) as u64
            } else {
                0
            };
        match z {
            Left => column[0] = y,
            Right | Aside => column[1] = y,
            _ => column = [y; 2],
        }
        source |= z == Source;
        at = end;
    }
    Ok(true)
}

pub(in super::super::super) fn fit(
    paragraphs: &[Paragraph],
    data: &[Data],
    book: &Book,
    gap: f32,
    max: usize,
) -> Result<Option<Vec<Paragraph>>, Error> {
    let dynamic = |p: &Paragraph| {
        p.slide_format
            .is_some_and(|s| s.zone != Fixed || s.flow.is_some())
    };
    if !paragraphs
        .iter()
        .any(|p| dynamic(p) || p.slide_format.is_some_and(|s| s.box_line.is_some()))
    {
        return Ok(None);
    }
    if data.is_empty() {
        return Err(Error::Font);
    }
    let mut prepared = paragraphs.to_vec();
    let mut budget = max.saturating_mul(12);
    let mut index = 0;
    while index < paragraphs.len() {
        let sheet = paragraphs[index]
            .slide
            .as_ref()
            .ok_or(Error::Geometry)?
            .page;
        let mut end = index + 1;
        while end < paragraphs.len()
            && paragraphs[end]
                .slide
                .as_ref()
                .is_some_and(|s| s.page == sheet)
        {
            end += 1;
        }
        let anchors: Vec<_> = (index..end).filter(|&i| dynamic(&paragraphs[i])).collect();
        let sheet_paragraphs = &paragraphs[index..end];
        // XeTeX sets an unscaled CJK box to the ink of the particular
        // heading. Add the section's ascent to each baseline and the
        // depth of the last line to the text area's top. Reuse the
        // measured values for every fit attempt on this frame.
        let mut ascent = 0u32;
        let mut depth = 0u32;
        for p in &mut prepared[index..end] {
            let Some(kind) = p.slide_format.and_then(|s| s.box_line) else {
                continue;
            };
            let mut title = p.clone();
            let slide = title.slide.as_mut().ok_or(Error::Geometry)?;
            slide.page = 0;
            slide.step = 0;
            let lines = measure(
                std::slice::from_mut(&mut title),
                data,
                book,
                gap,
                &mut budget,
                None,
            )?;
            if let (Some(first), Some(last)) = (lines.first(), lines.last()) {
                if kind == super::BoxLine::Section {
                    ascent = u32::try_from(first.up).map_err(|_| Error::Geometry)?;
                }
                let line = p.slide_format.as_mut().ok_or(Error::Geometry)?;
                line.baseline = line.baseline.checked_add(ascent).ok_or(Error::Geometry)?;
                ascent = ascent
                    .checked_add(
                        u32::try_from(last.baseline.saturating_sub(first.baseline))
                            .map_err(|_| Error::Geometry)?,
                    )
                    .ok_or(Error::Geometry)?;
                depth = u32::try_from(last.down).map_err(|_| Error::Geometry)?;
            }
        }
        index = end;
        if anchors.is_empty() {
            continue;
        }
        // Do not apply two competing positioning schemes to the same frame.
        let flow = paragraphs[anchors[0]].slide_format.unwrap().flow.is_some();
        if anchors
            .iter()
            .any(|&i| paragraphs[i].slide_format.unwrap().flow.is_some() != flow)
        {
            return Err(super::super::error(sheet, "mixed slide positioning modes"));
        }
        // The continuation suffix can add a line to the title. Shape both
        // variants once, using the same fonts and panel width as the page.
        let mut extra = [0u64; 2];
        for p in sheet_paragraphs {
            let Some(heading) = p.slide_format.and_then(|s| s.heading) else {
                continue;
            };
            let mut title = p.clone();
            let slide = title.slide.as_mut().ok_or(Error::Geometry)?;
            slide.page = 0;
            slide.step = 0;
            let lines = measure(
                std::slice::from_mut(&mut title),
                data,
                book,
                gap,
                &mut budget,
                None,
            )?;
            if let (Some(a), Some(b)) = (lines.first(), lines.last()) {
                let span = b.baseline.saturating_sub(a.baseline);
                if heading != super::Heading::Next {
                    extra[0] = extra[0].max(span);
                }
                if heading != super::Heading::First {
                    extra[1] = extra[1].max(span);
                }
            }
        }
        let mut fitted = false;
        for percent in [100, 98, 96, 94, 92, 90, 87, 84, 80, 75, 70, 60] {
            let ratio = percent as f32 / 100.;
            let mut blocks = Vec::with_capacity(anchors.len());
            for &i in &anchors {
                let mut p = paragraphs[i].clone();
                if (ascent > 0 || depth > 0)
                    && let Some(f) = p.slide_format.as_mut().and_then(|s| s.flow.as_mut())
                {
                    f.top = f
                        .top
                        .checked_add(ascent)
                        .and_then(|y| y.checked_add(depth))
                        .filter(|&top| top < f.bottom)
                        .ok_or(Error::Geometry)?;
                }
                let slide = p.slide.as_mut().ok_or(Error::Geometry)?;
                slide.page = 0;
                slide.step = 0;
                if percent < 100
                    && !matches!(
                        p.slide_format.unwrap().zone,
                        Closing | FillClosing | Recall | Source
                    )
                {
                    for r in &mut p.runs {
                        if let Some(size) = &mut r.size {
                            *size *= ratio;
                        }
                    }
                    p.composition.quad *= ratio;
                    for (_, gap) in &mut p.slide_skips {
                        *gap = (*gap as f32 * ratio).round() as u32;
                    }
                    if let Some(style) = p.slide_format.as_mut() {
                        style.hang *= ratio;
                        if let Some(side) = p.composition.side.as_mut() {
                            *side *= ratio;
                        }
                    }
                    p.line_pitch = p
                        .line_pitch
                        .and_then(|n| NonZeroU32::new((n.get() as f32 * ratio).round() as u32));
                }
                blocks.push(p);
            }
            let has_table = blocks.iter().any(|p| p.slide_cell.is_some());
            let labels = blocks.iter().any(|p| label_gap(p).is_some());
            let natural = has_table
                && blocks
                    .iter()
                    .any(|p| p.slide_cell.as_ref().is_some_and(|c| c.natural()));
            let mut measure_table = || {
                if has_table
                    && !super::table::arrange(&mut blocks, book, None)
                        .map_err(|s| super::super::error(sheet, s))?
                {
                    return Err(super::super::error(sheet, "table wider than slide"));
                }
                if natural || labels {
                    let mut widths = vec![0.; blocks.len()];
                    measure(&mut blocks, data, book, gap, &mut budget, Some(&mut widths))?;
                    if labels {
                        arrange_labels(&mut blocks, &widths);
                    }
                    if natural
                        && !super::table::arrange(&mut blocks, book, Some(&widths))
                            .map_err(|s| super::super::error(sheet, s))?
                    {
                        return Err(super::super::error(sheet, "table wider than slide"));
                    }
                }
                measure(&mut blocks, data, book, gap, &mut budget, None)
            };
            let rows =
                match measure_table() {
                    Ok(rows) => rows,
                    Err(
                        Error::Furniture(_) | Error::Layout(crate::typeset::Error::TooWide { .. }),
                    ) if percent > 60 => continue,
                    Err(error) => return Err(error),
                };
            let ok = if flow {
                super::flow::stack(
                    &mut blocks,
                    &rows,
                    book.settings.width,
                    book.settings.height,
                    book.bottom,
                    extra,
                )
            } else {
                stack(&mut blocks, &rows, book, ratio)?
            };
            if !ok {
                continue;
            }
            for (&i, mut p) in anchors.iter().zip(blocks) {
                let panel = p.slide.as_ref().and_then(|v| v.panel);
                p.slide = paragraphs[i].slide.clone();
                if p.slide_cell.is_some() {
                    p.slide.as_mut().unwrap().panel = panel;
                }
                prepared[i] = p;
            }
            fitted = true;
            break;
        }
        if !fitted {
            return Err(super::super::error(
                sheet,
                "stacked paragraphs exceed the slide",
            ));
        }
    }
    Ok(Some(prepared))
}

impl Paragraph {
    pub(in super::super::super) fn slide_info(&self) -> serde_json::Value {
        let Some(slide) = &self.slide else {
            return serde_json::Value::Null;
        };
        let units = |d: f32| (1000. * d).round() as i32;
        let layer = self
            .slide_format
            .and_then(|f| f.layer)
            .map(|t| [t.x, t.y, t.width, t.height].map(units));
        let zone = self
            .slide_format
            .map_or_else(|| "Generic".to_owned(), |f| format!("{:?}", f.zone));
        serde_json::json!({"step":slide.step,"panel":slide.panel.map(|p|p.id),"zone":zone,"layer":layer,"display":self.display_math})
    }
    pub(in super::super::super) fn has_slide_layer(&self) -> bool {
        self.slide_format.is_some_and(|f| f.layer.is_some())
    }
}

pub(in super::super::super) fn paint(
    canvas: &mut dyn Page,
    rows: &[Row],
    ps: &[Paragraph],
    step: usize,
    guides: &std::collections::BTreeMap<usize, [u32; 4]>,
) -> Result<(), Error> {
    let mut prev = None;
    for r in rows {
        if prev == Some(r.paragraph) {
            continue;
        }
        prev = Some(r.paragraph);
        let p = &ps[r.paragraph];
        if p.slide.as_ref().is_none_or(|s| s.step > step) {
            continue;
        }
        if let Some(layer) = p.slide_layer(guides.get(&r.paragraph)) {
            layer.paint(canvas)?;
        }
        for layer in p.slide_rules() {
            layer.paint(canvas)?;
        }
    }
    Ok(())
}

impl Paragraph {
    pub(in super::super::super) fn slide_layer(
        &self,
        guide: Option<&[u32; 4]>,
    ) -> Option<SlideLayer> {
        let f = self.slide_format?;
        let layer = f.layer?;
        let [x, y, w, h] = guide.map_or([layer.x, layer.y, layer.width, layer.height], |v| {
            v.map(|n| n as f32 * 0.001)
        });
        let colors = f
            .flow
            .and_then(|s| s.color_box.map(|block| (s.side == 'h', block)));
        let radius = |r: f32| r.min(h * 0.5).min(w * 0.5);
        let (width, ink, radii, transition) = match colors {
            Some((heading, block)) if block.square => (
                w,
                if heading { block.upper } else { block.lower },
                [0.; 2],
                None,
            ),
            Some((true, block)) => (w, block.upper, [radius(4.), 0.], Some(block.lower)),
            Some((false, block)) if block.unlabelled => (w, block.lower, [radius(4.); 2], None),
            Some((false, block)) => (w, block.lower, [0., radius(4.)], None),
            None if f.zone.boxed() => (w, [35, 56, 77], [radius(1.9925); 2], None),
            None if f.zone == Recall => (1.4944, [154, 168, 182], [0.; 2], None),
            None => (1.9925, [92, 203, 192], [0.; 2], None),
        };
        Some(SlideLayer {
            x,
            y,
            width,
            height: h,
            ink,
            radii,
            transition,
        })
    }
}

impl SlideLayer {
    /// Shared by native rendering and editable slide exports.
    pub fn bands(&self) -> impl Iterator<Item = (f32, f32, [u8; 3])> + '_ {
        const STEPS: usize = 16;
        let dy = 2.491 / STEPS as f32;
        self.transition.into_iter().flat_map(move |lower| {
            (0..STEPS).map(move |i| {
                let c = std::array::from_fn(|j| {
                    let a = f32::from(self.ink[j]);
                    let b = f32::from(lower[j]);
                    (a + (b - a) * (i as f32 + 0.5) / STEPS as f32).round() as u8
                });
                (self.y + self.height + i as f32 * dy - 0.02, dy + 0.04, c)
            })
        })
    }
    pub(in super::super::super) fn paint(&self, canvas: &mut dyn Page) -> Result<(), Error> {
        let Self {
            x,
            y,
            width: w,
            height: h,
            ink: fill,
            radii,
            ..
        } = *self;
        for (top, height, c) in self.bands() {
            canvas.rule(x, top, w, height, c)?;
        }
        let radius = radii[0].max(radii[1]);
        if radius > 0. {
            let mut points = vec![];
            for (j, (a, b)) in [
                (w - radius, radius),
                (w - radius, h - radius),
                (radius, h - radius),
                (radius, radius),
            ]
            .into_iter()
            .enumerate()
            {
                if radii[usize::from(matches!(j, 1 | 2))] == 0. {
                    points.push([
                        if j < 2 { w } else { 0. },
                        if matches!(j, 0 | 3) { 0. } else { h },
                    ]);
                    continue;
                }
                for i in 0..=6 {
                    let theta = (j as f32 - 1. + i as f32 / 6.) * std::f32::consts::FRAC_PI_2;
                    points.push([a + radius * theta.cos(), b + radius * theta.sin()]);
                }
            }
            canvas.diagram_path(
                Point::from_xy(x, y),
                &DiagramPath {
                    points,
                    closed: true,
                    width: 0.,
                    ink: fill,
                    fill: Some(fill),
                    dash: None,
                },
            )?;
        } else {
            canvas.rule(x, y, w, h, fill)?;
        }
        Ok(())
    }
}
