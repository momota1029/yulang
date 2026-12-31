//! Fractional baselines for TeX slide overlays. Panel bounds remain in
//! ordinary points for flow and hit testing. Text is shaped and reflowed
//! normally before the final sub-point displacement is applied.
use super::super::{Alignment, Content, Paragraph, Row, Run};
use std::num::NonZeroU32;
mod flow;
mod label;
mod marker;
pub(in super::super) use label::fit_labels;
mod stack;
mod table;
pub(in super::super) use table::Cell;
pub(super) mod stock;
use stack::{Layer, Zone};
pub(in super::super) use stack::{fit, paint};

/// Each slot is the first font in a complete, verified optional family.
#[derive(Clone, Copy, Default)]
pub struct SlideFonts {
    pub extra: bool,
    pub ipa: bool,
    pub heros: Option<usize>,
    pub gothic_regular: Option<usize>,
    pub liberation: Option<usize>,
    pub symbols: Option<usize>,
    /// Latin Modern Math face and CMSY advances for 5-10 and 12 pt.
    pub math_bullet: Option<(usize, [f32; 7])>,
    pub italic: Option<usize>,
    pub sans_oblique: Option<usize>,
    pub termes: Option<usize>,
    pub tiny_roman: Option<usize>,
    pub footnote_roman: Option<usize>,
    pub small_bold: Option<usize>,
    pub script_bold: Option<usize>,
    pub mono: Option<super::super::Typewriter>,
}
#[derive(Clone, Copy, PartialEq)]
pub(super) enum Heading {
    First,
    Next,
    Common,
    Roman(usize),
}

// A template may typeset the title in a real TeX vertical box. Its
// first ascent and final depth follow the edited glyphs on this page.
#[derive(Clone, Copy, PartialEq)]
enum BoxLine {
    Section,
    Title,
    Subtitle,
}

#[derive(Clone, Copy, PartialEq)]
pub(in super::super) struct Format {
    pub(super) heading: Option<Heading>,
    box_line: Option<BoxLine>,
    pub(in super::super) symbol_advance: Option<f64>,
    // A running header or footer belongs to every overlay of the
    // frame, even when the source places it after the final pause.
    pub(in super::super) running: bool,
    pub(in super::super) hang: f32,
    pub(in super::super) liberation: bool,
    pub(in super::super) ptex: bool,
    pub(in super::super) width_delta: i32,
    pub(in super::super) label: Option<u32>,
    cell_width: Option<u32>,
    dx: i32,
    baseline: u32,
    zone: Zone,
    layer: Option<Layer>,
    stock: Option<stock::Setting>,
    flow: Option<flow::Setting>,
}

fn sans_design(pt: f32) -> usize {
    if pt < 8.5 {
        0
    } else if pt < 9.5 {
        1
    } else if pt < 11.5 {
        2
    } else if pt <= 15. {
        3
    } else {
        4
    }
}

const SANS: [usize; 5] = [14, 9, 10, 8, 11];

impl SlideFonts {
    /// Optical designs of the article's upright and bold Roman faces.
    /// Select them before scaling a tabular as a single box.
    pub fn roman_face(self, points: f32) -> usize {
        match points.round() as i32 {
            5 => self.tiny_roman.unwrap_or(6),
            6 => self.footnote_roman.unwrap_or(6),
            ..=7 => 6,
            8 => 4,
            9 if self.extra => 13,
            12 if self.extra => 12,
            _ => 2,
        }
    }

    pub fn bold_face(self, points: f32) -> usize {
        match points.round() as i32 {
            7 => self.script_bold.unwrap_or(3),
            n @ (8 | 9) => self.small_bold.map_or(3, |i| i + (n - 8) as usize),
            12 if self.extra => 15,
            _ => 3,
        }
    }

    /// The article text and its list markers share the same design sizes.
    pub fn italic_face(self, points: f32) -> Option<usize> {
        let design = match points.round() as i32 {
            ..=7 => 0,
            8 => 1,
            9 => 2,
            10 | 11 => 3,
            _ => 4,
        };
        Some(self.italic? + design)
    }

    /// Use the same optical design as upright Beamer body text.
    pub fn sans(self, points: f32) -> Option<usize> {
        self.extra.then(|| SANS[sans_design(points)])
    }
}

impl Format {
    pub(in super::super) fn roman(&self) -> bool {
        matches!(self.heading, Some(Heading::Roman(_)))
    }
    pub(in super::super) fn measure(&self) -> Option<u32> {
        self.cell_width.or_else(|| self.flow.as_ref()?.measure())
    }
    pub(in super::super) fn themed(&self) -> bool {
        self.flow.is_some()
    }
    pub(in super::super) fn tex_spaces(&self) -> bool {
        (self.stock.is_some() || self.themed()) && !self.liberation
    }
    pub(in super::super) fn heros(&self) -> bool {
        self.flow.is_some_and(|f| f.heros)
    }
    pub(in super::super) fn marker_raise(&self) -> f32 {
        self.flow.map_or(1.25, flow::Setting::marker_raise)
    }
}

impl Paragraph {
    // The panel grid has integer edges. Preserve the measured text
    // width for line breaking, centering, right alignment and \hfill.
    pub(in super::super) fn slide_width_correction(&self, width: u32, scale: f32) -> f64 {
        let Some(w) = self.slide_format.and_then(|s| s.measure()) else {
            return 0.;
        };
        let grid =
            f64::from(width) * f64::from(scale) + f64::from(self.composition.side.unwrap_or(0.));
        let delta = f64::from(w) * 0.001 - grid;
        if delta.abs() <= 2.05 && scale > 0. {
            delta / f64::from(scale)
        } else {
            0.
        }
    }
    /// Keep a whole align or gather in the same display, including rows
    /// without their own tag. A row after intertext starts a new sequence.
    pub fn slide_alignment(&mut self, first: bool, jot: u32) {
        self.slide_alignment = Some(super::super::SlideAlignment { first, jot });
    }

    /// Extra space in PDF millipoints below the current line, independent
    /// of the line's own ink and its minimum distance to the next baseline.
    pub fn slide_after_line(&mut self, gap: u32) {
        self.slide_skips.push((self.byte_len(), gap));
    }

    pub fn slide_format(
        &mut self,
        spec: &str,
        fonts: SlideFonts,
        first: bool,
    ) -> Result<(), String> {
        self.slide_format_on(spec, fonts, first, (453.5433, 255.1181))
    }

    /// Place theme columns against the actual Beamer stock, including
    /// non-wide screens. Existing callers use the default 16:9 sheet.
    pub fn slide_format_on(
        &mut self,
        spec: &str,
        fonts: SlideFonts,
        first: bool,
        sheet: (f32, f32),
    ) -> Result<(), String> {
        let (spec, cell) = spec
            .split_once(" cell ")
            .map_or((spec, None), |(s, c)| (s, Some(c)));
        let mut fields = spec.split_whitespace();
        // A Japanese face may be fixed even in an otherwise bold line.
        // Keep the Latin and math face names intact for their own metrics.
        let raw = fields.next().ok_or("missing slide face")?;
        let (japanese, latin) = match raw.split_once('-') {
            Some((j @ ("mincho" | "medium" | "full" | "ptex"), latin)) => (j, latin),
            _ => ("", raw),
        };
        let font = match latin {
            // The formula engine has already shaped the Latin variables.
            // The prose and punctuation still use the same Japanese faces.
            "ipa-sansmath" | "ipa-serifmath" | "ipa-newtx" => "ipa",
            "ja-latin-sansmath" | "ja-latin-serifmath" | "ja-latin-newtx" => "ja-latin",
            "heros-sansmath" | "heros-serifmath" | "heros-newtx" | "heros-termes" => "heros",
            "ja-newtx" => "ja",
            other => other,
        };
        let mut number = || {
            fields
                .next()
                .and_then(|s| s.parse::<i32>().ok())
                .ok_or("invalid slide dimension")
        };
        let em = number()?;
        let pitch = number()?;
        let dx = number()?;
        let baseline = number()?;
        let align = fields.next().unwrap_or("left");
        let name = fields.next().unwrap_or("");
        let box_line = match name {
            "boxed-section" => Some(BoxLine::Section),
            "boxed-title" => Some(BoxLine::Title),
            "boxed-subtitle" => Some(BoxLine::Subtitle),
            _ => None,
        };
        let heading = match name {
            "first-title" => Some(Heading::First),
            "next-title" => Some(Heading::Next),
            "common-title" => Some(Heading::Common),
            "roman-title" => Some(Heading::Roman(if !fonts.extra {
                0
            } else if font.ends_with("-bold") {
                7
            } else if em >= 15500 {
                11
            } else if em >= 11500 {
                8
            } else {
                10
            })),
            _ => None,
        };
        let mut width_delta = 0;
        let mut label = None;
        let (zone, flow) = if name == "flow" {
            let mut settings = flow::Setting::read(&mut fields, em, sheet)?;
            settings.marker.validate(self)?;
            settings.cm_sans = matches!(font, "ja" | "ja-bold");
            settings.optical_quad = settings.cm_sans && matches!(japanese, "" | "ptex");
            settings.heros = matches!(font, "heros" | "bold") && fonts.heros.is_some();
            settings.title_padding(self);
            (Zone::Fixed, Some(settings))
        } else if name == "label" {
            let w = fields
                .next()
                .and_then(|n| n.parse::<u32>().ok())
                .filter(|&v| v > 0 && v <= 2_000_000)
                .ok_or("invalid label width")?;
            if dx < 0 || dx as f32 + w as f32 > sheet.0 * 1000. + 2. {
                return Err("label outside slide".into());
            }
            label = Some(w);
            (Zone::Fixed, None)
        } else if name == "strip" {
            width_delta = fields
                .next()
                .and_then(|s| s.parse::<i32>().ok())
                .filter(|n| n.unsigned_abs() <= 1000)
                .ok_or("invalid slide measure")?;
            (Zone::Fixed, None)
        } else if heading.is_some() || box_line.is_some() {
            (Zone::Fixed, None)
        } else {
            (Zone::read(name)?, None)
        };
        if fields.next().is_some()
            || !matches!(
                font,
                "heros"
                    | "bold"
                    | "ipa"
                    | "ja-latin"
                    | "ja-latin-bold"
                    | "ja"
                    | "ja-bold"
                    | "sans"
                    | "sans-bold"
                    | "roman"
            )
            || !matches!(align, "left" | "right" | "center")
            || !(1000..=72000).contains(&em)
            || !(1000..=144000).contains(&pitch)
            || label.is_none()
                && dx.unsigned_abs() > 1000
                && !(name == "strip" && (0..=120000).contains(&dx))
            || !(0..=2_000_000).contains(&baseline)
        {
            return Err("invalid slide typography".into());
        }
        let (em, pitch) = if let Some(setting) = flow {
            if self.slide.as_ref().is_none_or(|s| s.panel.is_some()) || baseline != 0 {
                return Err("flow requires unplaced slide content".into());
            }
            setting.sizes(self)
        } else {
            let panel = self
                .slide
                .as_ref()
                .and_then(|s| s.panel)
                .ok_or("slide typography requires an absolute panel")?;
            if panel.wrap
                || (panel.x == 0 && dx < 0)
                || baseline != 0
                    && ((baseline as u64) < 1000 * u64::from(panel.y)
                        || (baseline as u64)
                            > 1000 * (u64::from(panel.y) + u64::from(panel.height)))
            {
                return Err("invalid slide text baseline".into());
            }
            (em, pitch)
        };
        if !self.display_math {
            let align = if let Some(flow) = flow {
                match flow.side {
                    'c' | 'm' | 'd' => "center",
                    'r' | 'e' => "right",
                    _ => align,
                }
            } else {
                align
            };
            self.block.align = match align {
                "right" => Alignment::Right,
                "center" => Alignment::Center,
                _ => Alignment::Left,
            };
        }
        let dx = flow.map_or(dx, |v| v.place(self, dx, sheet));
        let style = Format {
            heading,
            box_line,
            running: name == "strip",
            dx,
            baseline: baseline as u32,
            zone,
            layer: None,
            hang: 0.,
            width_delta,
            label,
            cell_width: None,
            liberation: fonts.liberation.is_some()
                && matches!(font, "ipa" | "ja-latin" | "ja-latin-bold"),
            ptex: japanese == "ptex",
            stock: None,
            flow,
            symbol_advance: None,
        };
        if let Some(cell) = cell {
            let width = flow
                .and_then(|v| v.measure())
                .ok_or("table needs a slide measure")?;
            let mut cell = Cell::read(cell, width, dx)?;
            cell.spec.centered |= flow.is_some_and(|f| matches!(f.side, 'c' | 'm'));
            self.block.align = cell.alignment();
            self.slide_cell = Some(Box::new(cell));
        }
        self.typeset_slide(style, (font, japanese, em, pitch), fonts, first);
        Ok(())
    }
    /// Fit a standalone image after the frame has selected its column.
    /// Its dimensions are physical points. The surrounding font controls
    /// paragraph spacing but must not rescale the image as a math glyph.
    pub fn fit_slide_graphic(
        &mut self,
        fit: impl FnOnce(usize, (f32, f32)) -> Result<(u32, u32), &'static str>,
    ) -> Result<(), &'static str> {
        let area = self
            .slide_format
            .and_then(|s| s.flow?.picture_area())
            .ok_or("graphic needs a measured slide body")?;
        let [run] = self.runs.as_mut_slice() else {
            return Err("expected a single slide graphic");
        };
        let Content::Object(item) = &mut run.content else {
            return Err("expected an image object");
        };
        let (width, height) = fit(item.id, area)?;
        item.width = width.checked_mul(1000).ok_or("invalid graphic width")?;
        item.up = height.checked_mul(1000).ok_or("invalid graphic height")?;
        run.size = Some(1.);
        Ok(())
    }

    fn typeset_slide(
        &mut self,
        mut style: Format,
        (font, japanese, em, pitch): (&str, &str, i32, i32),
        fonts: SlideFonts,
        first: bool,
    ) {
        let SlideFonts {
            extra, ipa, heros, ..
        } = fonts;
        let zone = style.zone;
        const PT: f32 = 72.0 / 72.27;
        let marker = self.text.split_once('\u{fffc}').map_or("", |s| s.0);
        // Paragraph text may start with the newline separating a wrapper
        // and its first item. Preserve byte offsets for the following glue.
        let label = marker.trim_start();
        let label_start = marker.len() - label.len();
        let dot = label == "•";
        let bullet = label == "▶" || dot;
        let numbered = label
            .strip_suffix('.')
            .is_some_and(|s| s.parse::<u16>().is_ok());
        let labelled = style
            .flow
            .is_some_and(|s| s.marker != marker::Kind::Default || s.side == 'v');
        let item = (bullet || numbered || labelled) && style.label.is_none();
        let marker_len = marker.len();
        // The optional text symbol face has the AMS triangle but no
        // bullet. Use the math face for an explicit $\bullet$ template.
        let symbol = if dot
            && style.flow.is_some_and(|f| f.cm_sans && !labelled)
            && let Some((face, widths)) = fonts.math_bullet
        {
            let pt = (em + 500) / 1000;
            let design = if pt >= 12 {
                6
            } else {
                (pt.clamp(5, 10) - 5) as usize
            };
            style.symbol_advance = Some(f64::from(widths[design]));
            Some(face)
        } else {
            let face = fonts
                .symbols
                .filter(|_| bullet && (style.stock.is_some() || style.themed()));
            if face.is_some() && !dot {
                style.symbol_advance = Some(7. / 9.);
            }
            face
        };
        let title = first && zone.boxed();
        let pt = if title {
            10. * PT
        } else {
            em as f32 * 0.001 * PT
        };
        let quad = style.flow.map_or_else(
            || style.stock.map_or(10.95, |st| st.quad),
            flow::Setting::list_quad,
        ) * PT;
        if item || style.flow.is_some_and(flow::Setting::in_list) {
            self.composition.side = Some(style.flow.map_or(2., flow::Setting::indent) * quad);
            self.composition.left_only = true;
        }
        let hang = if style.flow.is_some_and(|f| f.side == 'y') {
            // natbib sets \bibhang at package load in the normal size.
            // These paragraphs have no visible label and skip label shaping.
            self.composition.side = Some(quad);
            self.composition.left_only = true;
            quad
        } else if item {
            let width = if dot || labelled {
                pt * 0.5
            } else if symbol.is_some() {
                pt * (7. / 9.)
            } else if bullet {
                5. * PT
            } else {
                pt * (0.556 * (label.len() - 1) as f32 + 0.278)
            };
            (width + 0.5 * quad).min(2. * quad)
        } else {
            0.
        };
        style.hang = hang;
        self.slide_format = Some(style);
        if item && style.stock.is_some() {
            let old = self
                .colors
                .first()
                .filter(|c| c.0 == 0)
                .map_or([0; 3], |c| c.1);
            self.set_initial_ink([51, 51, 179]);
            if self.colors.get(1).is_none_or(|c| c.0 > marker_len) {
                self.colors.insert(1, (marker_len, old));
            }
        }
        let pitch = self
            .explicit_pitch()
            .map_or(if title { 12000. } else { pitch as f32 }, |v| v * 1000.);
        self.line_pitch = NonZeroU32::new((pitch * PT).round() as u32);
        self.composition.enabled = style.label.is_none();
        // The JFM strut belongs to the displayed font. In particular,
        // a source line set wholly in an explicit size has no hidden
        // normalsize glyph. A scoped note inside a line keeps its body em.
        self.composition.quad = if self.runs.iter().all(|r| r.points.is_some()) {
            self.runs
                .iter()
                .filter_map(|r| r.points.map(|p| p.size * PT))
                .reduce(f32::max)
                .unwrap_or(pt)
        } else {
            pt
        };
        self.composition.ink_metrics = true;
        // Unscaled xeCJK faces use a full em and quanjiao punctuation,
        // even when the Latin face matches a LuaTeX-ja slide.
        self.composition.xe = font == "ipa" || japanese == "full";
        let ja_scale = if japanese != "full"
            && matches!(
                font,
                "heros" | "bold" | "ja" | "ja-bold" | "ja-latin" | "ja-latin-bold"
            ) {
            0.962216
        } else {
            1.
        };
        // Tags and references share the slide's Latin text family.
        // The tags use its upright face, even with serif math.
        let latin = |pt: f32, face: usize, bold: bool| {
            if let Some(slot) = fonts.liberation.filter(|_| style.liberation) {
                slot + usize::from(bold) + if face == 2 { 2 } else { 0 }
            } else if let Some(slot) = heros.filter(|_| matches!(font, "heros" | "bold")) {
                slot + if face == 2 {
                    3
                } else if bold {
                    2
                } else {
                    1
                }
            } else if extra {
                if font == "roman" {
                    if bold { 3 } else { 2 }
                } else if bold {
                    7
                } else {
                    let design = sans_design(pt);
                    if let Some(slot) = fonts.sans_oblique.filter(|_| face == 2) {
                        slot + design
                    } else {
                        SANS[design]
                    }
                }
            } else {
                1
            }
        };
        if self.display_math && self.end_label.is_some() {
            let color = self
                .colors
                .first()
                .filter(|c| c.0 == 0)
                .map_or([0; 3], |c| c.1);
            self.composition.tag = Some((latin(pt, 0, false), pt, color));
            self.composition.tag_zw = ja_scale;
        }
        let projection = style.flow.filter(|f| f.marker.projected());
        let old = std::mem::take(&mut self.runs);
        let mut index = Vec::with_capacity(old.len());
        for (i, r) in old.iter().enumerate() {
            index.push(self.runs.len());
            // Preserve local TeX size changes within the paragraph, e.g.
            // a scriptsize source note inside a normalsize item.
            let pt = r.points.map_or_else(
                || style.flow.map_or(pt, |f| f.run_size(r.size, pt)),
                |n| n.size * PT,
            );
            let ja = pt * ja_scale;
            let mono = fonts.mono.and_then(|m| m.resize(r.face, pt / PT));
            let bold =
                matches!(font, "bold" | "sans-bold" | "ja-bold" | "ja-latin-bold") || r.face == 1;
            if !matches!(r.content, Content::Text) {
                let size = if item && r.start == marker_len && matches!(r.content, Content::Glue(_))
                {
                    quad
                } else {
                    pt
                };
                self.runs.push(Run {
                    size: Some(size),
                    ..*r
                });
                continue;
            }
            let end = old.get(i + 1).map_or(self.text.len(), |r| r.start);
            let mut last = None;
            for (offset, c) in self.text[r.start..end].char_indices() {
                let western = c.is_ascii_graphic()
                    || (style.label.is_some() && matches!(c, '\u{2080}'..='\u{2089}' | '\u{2003}'))
                    || c == ' '
                    || ('\u{a0}'..='\u{ff}').contains(&c)
                    || super::super::spacing::western(c);
                let projected =
                    projection.filter(|_| (label_start..marker_len).contains(&(r.start + offset)));
                let pt = projected.map_or(pt, |f| f.projected_size() * PT);
                let id = if projected.is_some() {
                    latin(pt, 0, false)
                } else if let Some(face) = symbol.filter(|_| r.start + offset == label_start) {
                    face
                } else if let Some(id) = mono.filter(|_| western) {
                    id
                } else if western {
                    latin(pt, r.face, bold)
                } else if japanese == "mincho" || (japanese == "ptex" && !bold) {
                    0
                } else if japanese == "medium" || japanese == "ptex" {
                    1
                } else if ipa && font == "ipa" {
                    18
                } else if bold {
                    heros.unwrap_or(1)
                } else if style.label.is_some() {
                    fonts.gothic_regular.unwrap_or(1)
                } else if font == "roman" {
                    0
                } else {
                    1
                };
                let mark = bullet
                    && projected.is_none()
                    && r.start + offset == label_start
                    && symbol.is_none();
                let sub = style.label.is_some() && ('₀'..='₉').contains(&c);
                if last != Some((id, western, mark, sub)) {
                    self.runs.push(Run {
                        start: r.start + offset,
                        face: id,
                        size: Some(if mark {
                            5. * PT
                        } else if sub {
                            pt * 0.7
                        } else if projected.is_some() || western || symbol == Some(id) {
                            pt
                        } else {
                            ja
                        }),
                        ..*r
                    });
                    last = Some((id, western, mark, sub));
                }
            }
        }
        for slot in &mut self.slots {
            slot.run = index[slot.run];
        }
    }
}

pub(super) fn position(rows: &mut [Row], paragraphs: &[Paragraph]) {
    let mut start = 0;
    while start < rows.len() {
        let p = &paragraphs[rows[start].paragraph];
        if let Some(style) = p.slide_format.filter(|s| s.flow.is_some()) {
            let id = rows[start].paragraph;
            let first = start;
            let shift = i64::from(style.baseline) - rows[start].baseline as i64;
            while start < rows.len() && rows[start].paragraph == id {
                let row = &mut rows[start];
                row.baseline = p
                    .slide_breaks
                    .as_ref()
                    .and_then(|b| b.lines.get(start - first))
                    .map_or_else(
                        || row.baseline.saturating_add_signed(shift),
                        |&(_, baseline)| baseline,
                    )
                    .max(row.up);
                if let Some((x, _)) = &mut row.area {
                    *x += style.dx as f32 * 0.001;
                }
                start += 1;
            }
            continue;
        }
        let Some(panel) = p.slide.as_ref().and_then(|s| s.panel) else {
            start += 1;
            continue;
        };
        if let Some(style) = p.slide_format
            && style.zone != Zone::Fixed
        {
            let mut end = start + 1;
            while end < rows.len() && rows[end].paragraph == rows[start].paragraph {
                end += 1;
            }
            if style.baseline != 0 {
                let shift = i64::from(style.baseline) - rows[start].baseline as i64;
                for row in &mut rows[start..end] {
                    row.baseline = row.baseline.saturating_add_signed(shift).max(row.up);
                    if let Some((x, _)) = &mut row.area {
                        *x += style.dx as f32 * 0.001;
                    }
                }
            }
            start = end;
            continue;
        }
        let mut end = start + 1;
        while end < rows.len()
            && paragraphs[rows[end].paragraph]
                .slide
                .as_ref()
                .and_then(|s| s.panel)
                == Some(panel)
        {
            end += 1;
        }
        let group = &mut rows[start..end];
        start = end;
        let Some(style) = p.slide_format else {
            continue;
        };
        let top = u64::from(panel.y) * 1000;
        let bottom = top + u64::from(panel.height) * 1000;
        let offset = if style.baseline == 0 {
            0
        } else {
            let first = &group[0];
            let last = group.last().unwrap();
            let wanted = i64::from(style.baseline) - first.baseline as i64;
            wanted.clamp(
                -((first.baseline.saturating_sub(top + first.up)) as i64),
                bottom.saturating_sub(last.baseline + last.down) as i64,
            )
        };
        for row in group {
            row.baseline = row.baseline.saturating_add_signed(offset);
            if let Some((x, _)) = &mut row.area {
                *x += style.dx as f32 * 0.001;
            }
        }
    }
}
