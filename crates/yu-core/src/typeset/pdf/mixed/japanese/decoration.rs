//! Running heads, folios and coloured paragraphs share the line breaker's
//! page offsets. A footer link points to the final paragraph destination.
use super::super::{Book, Error, Geometry, Page, Paragraph, Point, Rect, Row, Shaper, label};
use super::{LocalStyle, PageStyle, Role};

// The class's textcomp bullet has a half-em advance at the Latin
// body size. Latin Modern Math carries the same circular outline.
fn half_em_bullet(shape: &Shaper<'_, '_>) -> bool {
    let face = &shape.face;
    let Some(glyph) = face.glyph_index('•') else {
        return false;
    };
    face.tables().math.is_some()
        && face
            .glyph_hor_advance(glyph)
            .is_some_and(|w| i32::from(w) * 2 == face.units_per_em())
}

#[derive(Clone, Default, PartialEq)]
pub(super) struct Titles {
    pub(super) even: Option<String>,
    pub(super) odd: String,
}

#[derive(Clone, Copy)]
enum Title {
    Heading(usize),
    Literal(usize),
}

#[derive(Default)]
pub(in super::super) struct Marks {
    mark: String,
    chapter: Option<Title>,
    section: Option<Title>,
    first: Option<Title>,
}

pub(in super::super) struct PageData<'a, 'b, 'c> {
    pub book: &'a Book,
    pub folios: &'a super::Folios<'a>,
    pub rows: &'a [Row],
    pub paragraphs: &'a [Paragraph],
    pub destinations: &'a [Option<(usize, Point)>],
    pub shapers: &'a [Shaper<'b, 'c>],
    pub index: usize,
}

impl Marks {
    pub(in super::super) fn advance(&mut self, rows: &[Row], ps: &[Paragraph]) {
        // TeX uses the first right mark on this page and the last
        // left mark. A page without marks inherits the previous pair.
        let mut marked = false;
        self.first = self.section;
        for row in rows {
            if row.glyphs.start != 0 {
                continue;
            }
            let p = &ps[row.paragraph];
            let b = &p.composition;
            if let Some(text) = &b.mark {
                self.mark.clone_from(text);
            }
            if b.role == Role::Part {
                self.chapter = None;
                self.section = None;
            } else if b.role == Role::Chapter {
                self.chapter = Some(Title::Heading(row.paragraph));
                self.section = None;
            } else if b.role == Role::Section && !b.starred {
                self.section = Some(Title::Heading(row.paragraph));
            } else if b.titles.is_none() {
                continue;
            }
            if let Some(titles) = &b.titles {
                if titles.even.is_some() {
                    self.chapter = Some(Title::Literal(row.paragraph));
                }
                self.section = Some(Title::Literal(row.paragraph));
            }
            if !marked {
                self.first = self.section;
                marked = true;
            }
        }
    }
}

#[derive(Clone, Copy)]
struct Face {
    em: f32,
    latin: usize,
    japanese: usize,
    color: [u8; 3],
}

/// Split literal running matter without splitting words. TeX's \quad is
/// the quad of the Latin face, independent of the Japanese character width.
pub(in super::super) struct Line<S> {
    runs: Vec<(S, usize, f32, f32, Vec<krilla::text::KrillaGlyph>)>,
    width: f32,
    color: [u8; 3],
}

impl<S: AsRef<str>> Line<S> {
    pub(in super::super) fn draw(&self, p: &mut dyn Page, x: f32, y: f32) {
        for (s, id, pt, offset, glyphs) in &self.runs {
            if !glyphs.is_empty() {
                p.text(
                    Point::from_xy(x + offset, y),
                    glyphs,
                    *id,
                    s.as_ref(),
                    *pt,
                    self.color,
                );
            }
        }
    }
    fn compose<'a>(
        mut s: &'a str,
        f: Face,
        shapers: &[Shaper<'_, '_>],
        zw: f32,
        gap: f32,
        class: Option<&super::BlockStyle>,
    ) -> Result<Self, Error>
    where
        S: From<&'a str>,
    {
        let tag = class.is_some();
        let optical = class.and_then(|c| c.tag_script);
        let mut after_latin = false;
        let mut line = Line {
            runs: Vec::new(),
            width: 0.,
            color: f.color,
        };
        let mut previous = None;
        let mut need_space = false;
        while let Some(first) = s.chars().next() {
            if first == '\u{2003}' {
                line.width += if f.latin == 9 { f.em * 1.027771 } else { f.em };
                s = &s[first.len_utf8()..];
                previous = None;
                continue;
            }
            if first == '　' {
                line.width += zw;
                previous = None;
                s = &s[first.len_utf8()..];
                continue;
            }
            if first == ' ' {
                need_space = true;
                s = &s[1..];
                continue;
            }
            let script = |c: char| tag && label::digit(c);
            let latin_run =
                |c: char| c.is_ascii() || script(c) || super::super::spacing::western(c);
            let latin = latin_run(first);
            let sub = script(first);
            let end = s
                .find(|c: char| {
                    latin_run(c) != latin
                        || script(c) != sub
                        || c == '\u{2003}'
                        || c == '　'
                        || c == ' '
                })
                .unwrap_or(s.len());
            let text = &s[..end];
            if let Some(prev) = previous {
                if need_space {
                    line.width += f.em / 3.;
                } else if prev != latin
                    && (!tag
                        || if latin {
                            super::horizontal::xspace(first, true)
                        } else {
                            after_latin
                        })
                {
                    line.width += gap;
                }
            }
            after_latin = tag
                && latin
                && text
                    .chars()
                    .next_back()
                    .is_some_and(|c| super::horizontal::xspace(c, false));
            previous = Some(latin);
            need_space = false;
            let id = if sub && let Some(font) = optical {
                font.face
            } else if latin && f.latin < shapers.len() {
                f.latin
            } else {
                f.japanese
            };
            let pt = if sub {
                optical.map_or(f.em * 0.7, |font| font.size)
            } else if latin {
                f.em
            } else {
                zw
            };
            let shape = shapers.get(id).ok_or(Error::Font)?;
            let (glyphs, width) = if sub {
                let (glyphs, ems) = label::shape(
                    text,
                    0..text.len(),
                    shape,
                    pt,
                    optical.map(|font| font.base),
                )?;
                (glyphs, ems as f32 * pt)
            } else {
                let (glyphs, units) = shape.label(text)?;
                (glyphs, units as f32 * pt / shape.face.units_per_em() as f32)
            };
            line.runs.push((text.into(), id, pt, line.width, glyphs));
            line.width += width;
            s = &s[end..];
        }
        Ok(line)
    }
}

// Equation tags are shaped before line breaking and drawn after page
// placement. Save the runs, including their original fonts and sizes.
// In jsarticle an appendix label such as (付録A.1) uses both fonts.
impl Paragraph {
    /// The visible string includes any parentheses supplied by the class.
    /// A plain tag may have exactly the same text.
    pub fn set_equation_tag(&mut self, tag: Option<(&str, bool)>) {
        self.end_label = tag.map(|(text, _)| text.to_owned());
        self.tag_parentheses = tag.is_some_and(|(_, wrapped)| wrapped);
    }

    pub(in super::super) fn display_label(
        &self,
        text: &str,
        shapers: &[Shaper<'_, '_>],
        geo: &Geometry<'_>,
    ) -> Result<(Line<String>, u64), Error> {
        let (mut line, mut advance) =
            self.composition
                .shape_tag(text, shapers, geo.settings.size, geo.scale)?;
        // microtype's eqnum patch puts a negative kern at each end of
        // \tagform@. Both affect the space reserved for the number,
        // even when TeX shifts the equation to make room for it.
        if self.tag_parentheses
            && geo.breaks.microtype.protrusion
            && let Some((slot, em, _)) = self.composition.tag
            && let Some(face) = super::super::latin::metric_face(self, slot)
        {
            let margin = |c| super::super::latin::protrusion(face, c, f64::from(em));
            let left = f32::from(margin("(")[0]) * em / 10_000.;
            let right = f32::from(margin(")")[1]) * em / 10_000.;
            for (_, _, _, offset, _) in &mut line.runs {
                *offset -= left;
            }
            line.width -= left + right;
            advance = (line.width / geo.scale).round() as u64;
        }
        Ok((line, advance))
    }
}

impl super::BlockStyle {
    fn shape_tag(
        &self,
        text: &str,
        shapers: &[Shaper<'_, '_>],
        default_size: f32,
        scale: f32,
    ) -> Result<(Line<String>, u64), Error> {
        let (latin, em, color) = self.tag.unwrap_or((0, default_size, [0; 3]));
        let font = shapers.get(latin).ok_or(Error::Font)?;
        if !text.is_ascii()
            && text.chars().any(|c| {
                label::digit(c) || self.tag.is_some() && font.face.glyph_index(c).is_none()
            })
        {
            let face = Face {
                em,
                latin,
                japanese: 0,
                color,
            };
            let zw = if self.tag.is_some() {
                self.tag_zw * em
            } else {
                em
            };
            let line = Line::compose(text, face, shapers, zw, em * 0.25, Some(self))?;
            let width = (line.width / scale).round() as u64;
            return Ok((line, width));
        }
        let (glyphs, advance) = font.label(text)?;
        let width = if self.tag.is_some() {
            (advance as f64 * f64::from(em)
                / f64::from(font.face.units_per_em())
                / f64::from(scale))
            .round() as u64
        } else {
            advance
        };
        Ok((
            Line {
                runs: vec![(text.to_owned(), latin, em, 0., glyphs)],
                width: width as f32 * scale,
                color,
            },
            width,
        ))
    }
}

impl PageStyle {
    pub(super) fn item_latin(&self, block: &super::BlockStyle, em: f32) -> usize {
        if block.italic_label
            && let Some(base) = block.italic
        {
            let design = if self.fixed_design {
                10. * em / self.em
            } else {
                em
            };
            base + [7.5, 8.5, 9.5, 11.5].partition_point(|x| design >= *x)
        } else if self.roman {
            2
        } else {
            0
        }
    }

    fn label<'a>(
        &self,
        s: &'a str,
        f: Face,
        shapers: &[Shaper<'_, '_>],
    ) -> Result<Line<&'a str>, Error> {
        let zw = f.em * self.zw / self.em;
        let f = Face {
            em: self.latin_size(f.em),
            ..f
        };
        let gap = f.em
            * if f.latin == 11 && !self.modern {
                0.917237 * 0.25
            } else {
                0.25
            };
        Line::compose(s, f, shapers, zw, gap, None)
    }

    pub(super) fn part_title(&self, number: &str) -> String {
        if self.english {
            format!("Part {number}")
        } else {
            format!("第{number}部")
        }
    }

    pub(super) fn chapter_title(&self, number: &str) -> String {
        let appendix = number
            .as_bytes()
            .first()
            .is_some_and(u8::is_ascii_uppercase);
        match (self.english, appendix) {
            (true, true) => format!("Appendix {number}"),
            (true, false) => format!("Chapter {number}"),
            (false, true) => format!("付録{number}"),
            (false, false) => format!("第{number}章"),
        }
    }

    // A chapter title can contain a native inline equation. Keep its
    // object id and math advances; U+FFFC is an internal slot, not a
    // printable character in a running head.
    fn running_head(
        &self,
        canvas: &mut dyn Page,
        p: &Paragraph,
        face: Face,
        shapers: &[Shaper<'_, '_>],
        bounds: (f32, f32, f32, bool),
    ) -> Result<(), Error> {
        use super::Content;
        let (left, end, y, even) = bounds;
        let prefix = if p.composition.role == Role::Chapter && !p.composition.number.is_empty() {
            format!("{}　", self.chapter_title(&p.composition.number))
        } else {
            String::new()
        };
        let mut labels = Vec::new();
        let mut math = Vec::new();
        let mut from = 0;
        let first = self.label(&prefix, face, shapers)?;
        let mut width = first.width;
        labels.push((0., first));
        for (byte, ch) in p.text.match_indices('\u{fffc}') {
            let text = &p.text[from..byte];
            let line = self.label(text, face, shapers)?;
            labels.push((width, line));
            width += labels.last().unwrap().1.width;
            let i = p.runs.partition_point(|r| r.start < byte);
            let Some(run) = p.runs.get(i).filter(|r| r.start == byte) else {
                return Ok(());
            };
            from = byte + ch.len();
            match run.content {
                Content::Object(obj) => {
                    if text.chars().next_back().is_some_and(|c| !c.is_ascii()) {
                        width += face.em * 0.25;
                    }
                    if let Ok(at) = p.inline_cuts.binary_search_by_key(&byte, |c| c.byte) {
                        width += p.inline_cuts[at].gap.space() as f32 * face.em / 1000.;
                    }
                    math.push((width, obj.id));
                    width += obj.width as f32 * face.em / 1000.;
                    if p.text[from..]
                        .chars()
                        .next()
                        .is_some_and(|c| !c.is_ascii() && c != '\u{fffc}')
                    {
                        width += face.em * 0.25;
                    }
                }
                Content::Glue(k) => width += p.glues[k].width as f32 * face.em / 1000.,
                _ => return Ok(()),
            }
        }
        let last = self.label(&p.text[from..], face, shapers)?;
        labels.push((width, last));
        width += labels.last().unwrap().1.width;
        if width <= end - left {
            let x = if even { end - width } else { left };
            for (offset, label) in labels {
                label.draw(canvas, x + offset, y);
            }
            for (offset, id) in math {
                canvas.object(id, x + offset, y, face.em, face.color);
            }
        }
        Ok(())
    }

    pub(in super::super) fn decorate(
        &self,
        canvas: &mut dyn Page,
        data: PageData<'_, '_, '_>,
        marks: &Marks,
    ) -> Result<(), Error> {
        let PageData {
            book,
            folios,
            rows,
            paragraphs: ps,
            destinations,
            shapers,
            index,
        } = data;
        let Some(first) = rows.first() else {
            return Ok(());
        };
        let local = rows
            .iter()
            .rev()
            .filter(|r| r.glyphs.start == 0)
            .find_map(|r| ps[r.paragraph].composition.page_style);
        let cover = local == Some(LocalStyle::Empty)
            || self.cover && ps[first.paragraph].composition.role == Role::Title;
        // \maketitle applies \thispagestyle{plain}. A later explicit
        // thispagestyle on this page still takes precedence.
        let plain = local == Some(LocalStyle::Plain)
            || local.is_none()
                && self.xe > 0
                && ps[first.paragraph].composition.role == Role::Title;
        let origin = book.left(index);
        if self.columns
            && self.column_rule > 0.
            && let Some(r) = rows.iter().find(|r| !ps[r.paragraph].full_width)
        {
            let top = (r.baseline - r.up) as f32 / 1000.;
            if top < self.height {
                canvas.rule(
                    origin + (self.width - self.column_rule) / 2.,
                    self.top + top,
                    self.column_rule,
                    self.height - top,
                    self.ink,
                )?;
            }
        }
        let bottom = self.top + self.height + self.footskip;
        let small = Face {
            em: self.em
                * if self.xe > 0 {
                    self.article_size(9)
                } else {
                    0.9
                },
            latin: if self.xe > 0 {
                if self.extra && self.xe == 10 { 13 } else { 2 }
            } else if self.extra {
                9
            } else {
                2
            },
            japanese: 1,
            color: self.muted,
        };
        // A standard article folio uses \normalsize, including on a
        // plain title page. Its 12pt Roman has narrower digits than cmr10.
        let roman = if self.extra && self.xe == 12 { 12 } else { 2 };
        let folio = Face {
            em: self.em,
            latin: if self.extra && self.custom {
                7
            } else if self.custom || self.book {
                3
            } else {
                roman
            },
            japanese: 0,
            color: self.ink,
        };
        let title = Face {
            em: self.em,
            latin: roman,
            japanese: 0,
            color: [0; 3],
        };
        let last_x = origin + self.width;
        let mut room = self.width;
        if !cover && let Some((label, align)) = folios.folio(index) {
            let align = if plain {
                0.5
            } else if self.custom && !self.left_foot.is_empty() {
                1.
            } else {
                align
            };
            let value = self.label(&label, if plain { title } else { folio }, shapers)?;
            if self.book && !plain {
                let even = self.twoside && index % 2 == 1;
                let (left, right) = if let Some(width) = self.head_width {
                    // jsbook uses an hbox to \fullwidth, with \hss on
                    // the outer side. The inner edge follows the body.
                    if even {
                        let edge = self.even + self.width;
                        ((edge - width).max(0.), edge)
                    } else {
                        (self.left, (self.left + width).min(book.settings.width))
                    }
                } else {
                    (
                        self.even.min(self.left),
                        self.even.max(self.left) + self.width,
                    )
                };
                let y = self.top - self.headsep;
                value.draw(canvas, if even { left } else { right - value.width }, y);
                if ps[first.paragraph].composition.role != Role::Chapter {
                    let chapter = even || !self.twoside;
                    let mark = if chapter { marks.chapter } else { marks.first };
                    if let Some(head) = mark {
                        let reserve = value.width + self.em;
                        let bounds = if even {
                            (left + reserve, right, y, true)
                        } else {
                            (left, right - reserve, y, false)
                        };
                        match head {
                            Title::Heading(i) => {
                                self.running_head(canvas, &ps[i], title, shapers, bounds)?
                            }
                            Title::Literal(i) => {
                                let names =
                                    ps[i].composition.titles.as_ref().ok_or(Error::Geometry)?;
                                let text = if chapter {
                                    names.even.as_deref().unwrap_or("")
                                } else {
                                    &names.odd
                                };
                                let line = self.label(text, title, shapers)?;
                                if line.width <= bounds.1 - bounds.0 {
                                    line.draw(
                                        canvas,
                                        if even { right - line.width } else { left },
                                        y,
                                    );
                                }
                            }
                        }
                    }
                    canvas.rule(
                        left,
                        y + self.zw * 0.12 + 0.12 * self.em,
                        right - left,
                        self.em * 0.04,
                        [0; 3],
                    )?;
                }
            } else if value.width <= room && bottom <= book.settings.height {
                value.draw(canvas, origin + align * (self.width - value.width), bottom);
                room = align * (self.width - value.width) - self.em;
            }
        }
        if !cover
            && !plain
            && (!self.left_head.is_empty()
                || !self.right_head.is_empty()
                || !self.left_foot.is_empty())
        {
            // fancyhdr uses the deepest strut in this row. One side
            // can be \small while the other keeps the class body size.
            let depth = if self.left_normal || self.right_normal {
                0.30 * self.leading
            } else if self.xe > 0 {
                0.30 * self.small_pitch()
            } else {
                0.39 * self.em
            };
            let y = self.top - self.headsep - depth;
            // fancyhdr places the top of the rule at the lower edge of the
            // header box. Its thickness does not move the text below.
            if self.head_rule > 0. && self.top >= self.headsep {
                canvas.rule(
                    origin,
                    self.top - self.headsep,
                    self.width,
                    self.head_rule,
                    self.ink,
                )?;
            }
            let head = |normal| {
                if normal {
                    Face {
                        color: self.ink,
                        ..title
                    }
                } else if !self.custom && self.xe == 0 {
                    Face {
                        japanese: 0,
                        latin: if self.extra { 13 } else { 2 },
                        ..small
                    }
                } else {
                    small
                }
            };
            let a = self.label(&self.left_head, head(self.left_normal), shapers)?;
            let b = self.label(
                if self.right_head.is_empty() {
                    &marks.mark
                } else {
                    &self.right_head
                },
                head(self.right_normal),
                shapers,
            )?;
            if y > small.em {
                if a.width <= self.width {
                    a.draw(canvas, origin, y);
                }
                if b.width + a.width + small.em <= self.width {
                    b.draw(canvas, last_x - b.width, y);
                }
            }
            let mut x = origin;
            let mut link = 0;
            for part in self.left_foot.split('\u{2003}') {
                let text = self.label(
                    part,
                    Face {
                        color: self.link,
                        ..small
                    },
                    shapers,
                )?;
                if x + text.width > origin + room || bottom > book.settings.height {
                    break;
                }
                if !part.is_empty() {
                    text.draw(canvas, x, bottom);
                    if let Some(Some(i)) = self.links.get(link)
                        && let Some(Some((page, point))) = destinations.get(*i)
                        && let Some(rect) =
                            Rect::from_xywh(x, bottom - small.em * 0.88, text.width, small.em)
                    {
                        canvas.link(rect, *page, *point);
                    }
                    link += 1;
                }
                x += text.width + small.em * 1.027771;
            }
        }
        let mut i = 0;
        while i < rows.len() {
            let first = &rows[i];
            let block = &ps[first.paragraph].composition;
            let column = self.columns && !ps[first.paragraph].full_width;
            let width = if column {
                (self.width - self.gutter) / 2.
            } else {
                self.width
            };
            let origin = origin + if first.right { width + self.gutter } else { 0. };
            if let Some(pos) = first.table.as_ref().and_then(|t| t.parallel.as_ref()) {
                for &(x, dy, w, h) in &pos.rules {
                    canvas.rule(
                        origin + x - w / 2.,
                        self.top + first.baseline as f32 / 1000. + dy,
                        w,
                        h,
                        [0; 3],
                    )?;
                }
            }
            let origin = origin + block.pane_left();
            let width = block.pane_width().unwrap_or(width);
            if let Some(item) = block.item.as_ref()
                && !item.label.is_empty()
                && first.glyphs.start == 0
            {
                let face = if self.roman { 2 } else { 0 };
                let value = if item.label == "•"
                    && let Some((id, shape)) =
                        shapers.iter().enumerate().find(|(_, s)| half_em_bullet(s))
                {
                    let pt = self.latin_size(item.em);
                    let (glyphs, units) = shape.label("•")?;
                    Line {
                        runs: vec![("•", id, pt, 0., glyphs)],
                        width: units as f32 * pt / shape.face.units_per_em() as f32,
                        color: [0; 3],
                    }
                } else {
                    self.label(
                        &item.label,
                        Face {
                            em: item.em,
                            latin: self.item_latin(block, item.em),
                            japanese: face,
                            color: [0; 3],
                        },
                        shapers,
                    )?
                };
                let x = origin + item.left - 0.5 * item.em * self.zw / self.em - value.width;
                value.draw(canvas, x.max(0.), self.top + first.baseline as f32 / 1000.);
            }
            if let Some(t) = first.table.as_deref() {
                t.paint(canvas, origin, self.top + first.baseline as f32 / 1000.)?;
            }
            if block.role == Role::Box {
                let y = self.top + (first.baseline - first.up) as f32 / 1000.;
                while i + 1 < rows.len() && rows[i + 1].paragraph == first.paragraph {
                    i += 1;
                }
                let last = &rows[i];
                let end = self.top + (last.baseline + last.down) as f32 / 1000.;
                canvas.rule(origin, y, width, end - y, self.mint)?;
            } else if block.role == Role::Part
                && first.glyphs.start == 0
                && !block.number.is_empty()
            {
                let text = self.part_title(&block.number);
                let label = self.label(
                    &text,
                    Face {
                        em: self.em * if self.part_page { 2.074 } else { 1.44 },
                        latin: if !self.extra {
                            2
                        } else if self.part_page {
                            11
                        } else {
                            8
                        },
                        japanese: 1,
                        color: [0; 3],
                    },
                    shapers,
                )?;
                let x = if self.part_page {
                    (self.width - label.width) / 2.
                } else {
                    0.
                };
                label.draw(
                    canvas,
                    origin + x,
                    self.top + first.baseline as f32 / 1000. - self.part_number_gap(),
                );
            } else if block.role == Role::Chapter
                && first.glyphs.start == 0
                && !block.number.is_empty()
            {
                let text = self.chapter_title(&block.number);
                let label = self.label(
                    &text,
                    Face {
                        em: self.em * 2.074,
                        latin: if self.extra { 11 } else { 2 },
                        japanese: 1,
                        color: [0; 3],
                    },
                    shapers,
                )?;
                label.draw(
                    canvas,
                    origin,
                    self.top + first.baseline as f32 / 1000. - 4.9 * self.em,
                );
            }
            i += 1;
        }
        Ok(())
    }
}
