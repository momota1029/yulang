//! A vertical list of TeX-like line boxes. Adjacent text uses a baseline
//! skip and only falls back to lineskip for tall material. A rule resets
//! prevdepth, hence the following line starts at its natural height.
//! The first line of each sheet uses topskip. No painted page translations.
use super::super::columns::Region;
#[cfg(feature = "layout-trace")]
use super::super::layout_trace;
use super::super::tex_cost::page_cost;
use super::super::{runs::Shaped, typeset};
use super::PT;
use super::items::ArticleList;
use super::{Error, NonZeroU32, PageStyle, Paragraph, Role, Row};
use Role::*;

#[cfg(test)]
mod tests;

pub(super) fn mp(pt: f32) -> u64 {
    (pt * 1000.).round() as u64
}

// An alignment contains its lowered number inside the measured row.
// Only a standalone equation can end with a separate tag baseline.
fn detached_tag(row: &Row, ps: &[Paragraph], shaped: &[Shaped]) -> f32 {
    if ps[row.paragraph].ams_fields().is_some() {
        0.
    } else {
        shaped[row.paragraph].tag_offset
    }
}

impl Paragraph {
    // TeX packs the visible tag alongside the display. A plain tag has
    // no implicit parentheses. The same dimensions determine whether
    // a displaced tag needs lineskip and how deep the row becomes.
    pub(in super::super) fn tag_dimensions(&self) -> Option<(u64, u64)> {
        if !self.composition.measure_tag {
            return None;
        }
        let (face, size, _) = self.composition.tag?;
        let zw = size * self.composition.tag_zw;
        let mut bounds = (0, 0);
        for c in self
            .end_label
            .as_ref()?
            .chars()
            .filter(|c| !c.is_whitespace())
        {
            let (up, down) = if c.is_ascii() || super::super::spacing::western(c) {
                super::super::latin::dimensions(self, face, size, c.encode_utf8(&mut [0; 4]))
                    .unwrap_or((mp(0.75 * size), mp(0.25 * size)))
            } else {
                (mp(0.88 * zw), mp(0.12 * zw))
            };
            bounds.0 = bounds.0.max(up);
            bounds.1 = bounds.1.max(down);
        }
        Some(bounds)
    }
}

impl super::BlockStyle {
    // Adjacent amsthm trivlists combine the preceding postskip and
    // following preskip with addvspace, even for two distinct styles.
    fn theorem_skip(&self, em: f32, usual: f32) -> f32 {
        let length = |v| match v {
            None => usual,
            Some(super::TheoremGap::MilliEm(n)) => em * f32::from(n) / 1000.,
            // amsthm's th@remark divides the local topsep by two.
            Some(super::TheoremGap::HalfTopSep) => 0.5 * usual,
        };
        let after = if self.after_statement {
            length(self.theorem_after)
        } else {
            0.
        };
        if self.role == Statement && self.proof.is_none() {
            after.max(length(self.theorem_before))
        } else {
            after
        }
    }
}

impl PageStyle {
    pub(super) fn line_skip(&self) -> f32 {
        if self.xe > 0 { PT } else { 0.1 * self.em }
    }

    // \bigskipamount is 12 physical TeX points before magnification.
    // Unlike \lineskip in jsclasses this is independent of the body size.
    pub(super) fn tex_point(&self) -> f32 {
        self.table_skip / 12.
    }

    pub(in super::super) fn blank_before(&self, index: usize, p: &Paragraph) -> bool {
        let b = &p.composition;
        if matches!(b.matter, Some(super::Matter::Front | super::Matter::Main)) {
            return index % 2 != 0 && self.twoside;
        }
        self.open != 0
            && index % 2 + 1 != self.open as usize
            && (b.role == Chapter || self.part_page && b.role == Part || b.matter.is_some())
    }

    pub(super) fn part_number_gap(&self) -> f32 {
        // jsbook places a 20 pt skip between \huge and \Huge. In
        // jsarticle the title immediately follows a \Large number.
        if self.part_page {
            2. * self.em + self.cv * 33. / 16.
        } else {
            self.cv * 28. / 16.
        }
    }

    // jsclasses always builds the [t] author tabular, even for an empty
    // author. Without a date there is no date baseline and the skip before
    // it wins over the closing center's half-Cvs glue. Keep the actual
    // tabular depth for the next line or the enclosing two-column vbox.
    pub(super) fn undated_title(&self, last: Role) -> Option<(f32, f32)> {
        if self.xe > 0 || !matches!(last, Title | Subtitle | Author) {
            return None;
        }
        let pitch = if self.columns {
            self.cv
        } else {
            self.cv * 17. / 16.
        };
        let (author, date) = if self.cover { (3., 1.5) } else { (1.5, 1.) };
        let gap = (date * self.em - 0.5 * self.cv).max(0.);
        Some(if last == Author {
            (gap, 0.3 * pitch)
        } else {
            (gap + author * self.em + pitch, 0.)
        })
    }

    // A display started in vertical mode carries an empty initial line.
    // The predisplay penalty binds that line to the formula, leaving a
    // legal break after the preceding paragraph.
    fn empty_display_line(&self, p: &Paragraph, before: Role) -> bool {
        !p.composition.ams_row
            && (p.composition.new_par
                || self.xe == 0
                    && (before == Display && p.composition.ams_branches
                        || matches!(
                            before,
                            Rule | Sub | Claim | Section | Subsection | SmallSection
                        )))
    }

    fn article_ex(&self) -> f32 {
        // CM and LM text TFM files use 0.430555... em. The OpenType
        // Latin Modern face used by xearticle has 431 units per 1000.
        self.em
            * if self.article_font.is_some() {
                0.430556
            } else {
                0.431
            }
    }

    // \@maketitle and the quotation margins use normalsize em lengths.
    // CM and LM's 12pt TFM has a narrower quad than the OpenType face.
    pub(super) fn article_quad(&self) -> f32 {
        if self.xe == 12 && self.article_font.is_some() {
            self.em * 0.9791565
        } else {
            self.em
        }
    }

    // article.cls uses \addvspace before \l@section and \l@part.
    // Keep the wider skip with its own stretch, not the sum of the
    // two. \@dottedtocline instead adds 0pt plus .2pt to the list.
    fn article_heading_gap(&self, before: Role, next: &super::BlockStyle) -> (f32, f32) {
        let ex = self.article_ex();
        let (after, stretch) = match before {
            Section => (2.3 * ex, 0.2 * ex),
            Subsection | SmallSection => (1.5 * ex, 0.2 * ex),
            _ => (0., 0.),
        };
        if let Some(entry) = next.contents {
            if !entry.primary {
                return (after, stretch + 0.2 * PT);
            }
            let unit = if next.size == 10 {
                self.article_quad()
            } else {
                self.em * self.article_size(u32::from(next.size))
            };
            let skip = if entry.part { 2.25 * unit } else { unit };
            if skip > after {
                return (skip, PT);
            }
        }
        (after, stretch)
    }

    pub(super) fn article_center_skip(&self) -> f32 {
        PT * match self.xe {
            11 => 12.,
            12 => 13.,
            _ => 10.,
        }
    }

    // Above and below a short display the article class uses two
    // different glue registers. The normal pair is symmetric. Values
    // from size10/11/12.clo are in TeX points, not fractions of an em.
    fn article_display(&self, size: u8) -> [(f32, f32, f32); 3] {
        match (self.xe, size) {
            (10, 8) => [(6., 2., 4.), (0., 1., 0.), (3., 1., 2.)],
            (10, 9) => [(8.5, 3., 4.), (0., 2., 0.), (4., 2., 2.)],
            (11, 8) => [(8., 2., 4.), (0., 1., 0.), (4., 2., 2.)],
            (10, _) | (11, 9) | (12, 8) => [(10., 2., 5.), (0., 3., 0.), (6., 3., 3.)],
            (11, _) | (12, 9) => [(11., 3., 6.), (0., 3., 0.), (6.5, 3.5, 3.)],
            _ => [(12., 3., 7.), (0., 3., 0.), (6.5, 3.5, 3.)],
        }
    }

    // In an article an opening paragraph has no text but still has
    // an indent. TeX includes this box and two quads in \predisplaysize.
    // Use the same decision above and below the opening equation.
    fn short_opening(&self, row: &Row, p: &Paragraph) -> bool {
        let b = &p.composition;
        if b.mathpar {
            return true;
        }
        if b.ams_first || b.ams_row {
            return false;
        }
        let indent = if b.noindent { 0. } else { self.indent };
        self.xe == 0 || (indent + 2. * self.article_quad()) * 1000. / self.zw < row.inset
    }

    fn short_display(
        &self,
        row: &Row,
        prior: Option<&Row>,
        ps: &[Paragraph],
        shaped: &[Shaped],
    ) -> bool {
        let p = &ps[row.paragraph];
        let Some(prev) = prior else {
            return self.short_opening(row, p);
        };
        let before = &ps[prev.paragraph].composition;
        if self.empty_display_line(p, before.role) {
            return self.short_opening(row, p);
        }
        // mathpar puts a full-width vbox inside $$ ... $$. A
        // preceding text line always calls for the normal skips,
        // but a consecutive display has no pre-display line at all.
        if p.composition.mathpar {
            return before.role == Display;
        }
        if p.composition.ams_first || p.composition.ams_row {
            return false;
        }
        if before.role == Display {
            return true;
        }
        // TeX adds two text quads to the previous line's width.
        let glyphs = &shaped[prev.paragraph].glyphs;
        let end = prev.inset
            + (glyphs.position(prev.glyphs.end) - glyphs.position(prev.glyphs.start)) as f32;
        let quad = if self.xe == 0 && before.role == Body {
            self.em * super::relative_size(before.size).0
        } else {
            self.em
        };
        // Compare like units on both sides of TeX's predisplay test.
        // The centered start moves by half the correction to the width.
        // Wrapped or squeezed rows have their own measured geometry.
        let mut start = row.inset;
        if shaped[row.paragraph].wrapped.is_none()
            && let [run] = p.runs.as_slice()
            && let super::super::Content::Object(obj) = run.content
            && let Some(width) = p.inline_advances.as_ref().and_then(|a| a.get(&obj.id))
        {
            start +=
                (obj.width as f32 - width.units) * run.size.unwrap_or(self.em) / (2. * self.zw);
        }
        end + 2000. * quad / self.zw < start
    }

    // amsthm starts a proof with \par and a trivlist. The opening
    // skip includes \parskip. The closing skip precedes any new
    // paragraph's \parskip. Consecutive lists retain the larger glue.
    fn proof_skip(&self, b: &super::BlockStyle) -> Option<f32> {
        let part = match self.xe {
            0 => 0.,
            10 => 2. * PT,
            _ => 3. * PT,
        };
        let par = if self.xe > 0 { b.parskip } else { 0. };
        b.proof
            .map(|gap| gap as f32 / 1000. + part + par)
            .into_iter()
            .chain(
                b.after_proof
                    .map(|gap| gap as f32 / 1000. + part + if b.role == Body { par } else { 0. }),
            )
            .reduce(f32::max)
    }

    fn proof_flex(&self) -> (f32, f32) {
        // \topsep contributes 6pt of stretch, \partopsep 1pt or
        // 2pt of both stretch and shrink.
        let part = if self.xe == 12 { 2. } else { 1. };
        ((6. + part) * PT, part * PT)
    }

    fn article_display_flex(
        &self,
        at: usize,
        above: bool,
        rows: &[Row],
        ps: &[Paragraph],
        shaped: &[Shaped],
    ) -> (f32, f32) {
        let r = &rows[at];
        let b = &ps[r.paragraph].composition;
        if above && b.ams_row {
            return (0., 0.);
        }
        let short = self.short_display(r, at.checked_sub(1).map(|i| &rows[i]), ps, shaped);
        // When a proof follows a display, \addvspace can replace the
        // entire below-display glue, including both flexible components.
        let detached = !above && detached_tag(r, ps, shaped) > 0.;
        if !above
            && rows
                .get(at + 1)
                .is_some_and(|row| ps[row.paragraph].composition.runin)
            && (detached
                || 3.25 * self.article_ex() > self.display_skips(&ps[r.paragraph], short).1)
        {
            return (self.article_ex(), 0.2 * self.article_ex());
        }
        if !above
            && let Some(next) = rows.get(at + 1).map(|row| &ps[row.paragraph].composition)
            && !matches!(next.role, Section | Subsection | SmallSection | Display)
            && let Some(gap) = self.proof_skip(next)
            && (detached || gap > self.display_skips(&ps[r.paragraph], short).1)
        {
            return self.proof_flex();
        }
        let (plus, minus) = if detached {
            (0., 0.)
        } else if !short && let Some(flex) = self.display_flex {
            flex
        } else {
            let index = if !short {
                0
            } else if above {
                1
            } else {
                2
            };
            let (_, plus, minus) = self.article_display(b.size)[index];
            (plus * PT, minus * PT)
        };
        if !above
            && let Some(next) = rows.get(at + 1).map(|row| &ps[row.paragraph].composition)
            && let Some(seq) = next.sequence
            && let Some(item) = next.item.as_ref().filter(|item| !item.first)
        {
            let list = ArticleList::new(self.xe, next.size, seq.depth);
            // \addvspace chooses between \belowdisplayskip and
            // \itemsep. The new paragraph still contributes \parsep.
            if detached || item.sep > self.display_skips(&ps[r.paragraph], short).1 {
                return list.flex(seq.group, false, true);
            }
            let (add, remove) = list.flex(seq.group, false, false);
            return (plus + add, minus + remove);
        }
        (plus, minus)
    }

    fn display_elasticity(&self, p: &Paragraph, short_above: bool) -> (f32, f32) {
        let (plus, minus) = match p.composition.size {
            8 => (0.2 * self.em, 0.3 * self.em),
            9 => (0.3 * self.em, 0.4 * self.em),
            _ => self.display_flex.unwrap_or((0.3 * self.em, 0.4 * self.em)),
        };
        (plus, if short_above { 0. } else { minus })
    }

    fn display_skips(&self, p: &Paragraph, short: bool) -> (f32, f32) {
        if self.xe > 0 && matches!(p.composition.size, 8 | 9) {
            let [normal, above, below] = self.article_display(p.composition.size);
            return if short {
                (above.0 * PT, below.0 * PT)
            } else {
                (normal.0 * PT, normal.0 * PT)
            };
        }
        let compact = match (self.xe, p.composition.size) {
            (0, 9) => Some(0.9 * self.em),
            (0, 8) => Some(0.6 * self.em),
            _ => None,
        };
        if let Some(skip) = compact {
            (if short { 0. } else { skip }, skip)
        } else if short {
            (self.above_short, self.below_short)
        } else {
            (self.above, self.below)
        }
    }

    // jsclasses issues an extra \noindent in \@startsection. For
    // run-in headings it starts a paragraph before \@xsect starts
    // the text. The LuaTeX classes patch the kernel without this step.
    fn runin_parskip(&self, p: &Paragraph) -> f32 {
        if self.xe == 0 && !self.modern && !self.bx_xe && p.composition.runin {
            p.composition.parskip
        } else {
            0.
        }
    }

    pub(super) fn top_line(&self, r: &Row, ps: &[Paragraph], end: &Row) -> u64 {
        let p = &ps[r.paragraph];
        let em = self.em;
        if r.top_float {
            // Topskip belongs to the text column, below the float.
            return r.up + mp(self.caption_above(p.composition.role));
        }
        if p.composition.cover && p.composition.role == Body {
            let pitch = p
                .line_pitch
                .map_or(mp(self.leading), |n| u64::from(n.get()));
            let leading = mp(self.leading);
            let skip = mp(self.top_skip).saturating_add_signed(i64::from(p.composition.gap));
            return skip
                .saturating_sub(leading)
                .saturating_add(pitch.max(r.up + mp(PT)))
                .max(r.up);
        }
        if p.composition.role == LongCaption {
            return r.up;
        }
        if let Some(t) = r.table.as_deref().filter(|t| t.long) {
            if self.xe == 0 && t.repeat.is_none() && t.rules[0].1 == 0. {
                // An unruled continuation starts with the alignment's
                // row box. TeX pads a short strut up to topskip. A
                // repeated header or split rule supplies its own top.
                return r.up.max(mp(self.top_skip));
            }
            return r.up + t.repeat.map_or(0, |h| h.height);
        }
        if r.table.as_ref().is_some_and(|t| t.label.is_some()) {
            // PGF uses the bottom of the whole picture as its baseline.
            // We place rows relative to the first label, which can be
            // much closer to the upper edge than the normal topskip.
            let skip = if p.composition.float_start {
                0
            } else {
                mp(self.top_skip).saturating_sub(r.up + r.down)
            };
            return r.up + skip;
        }
        if r.table.as_ref().is_some_and(|t| t.parallel.is_some()) {
            return r.up.max(mp(self.top_skip));
        }
        if p.composition.listing_line == Some(true) && super::super::callout::listing_rules(p).0 {
            // The first box seen by \topskip is the rule. The code strut
            // follows it with no interline glue. Continuations have no rule.
            return mp(self.top_skip.max(3.4 * PT)) + r.up;
        }
        if let Some(t) = r.table.as_deref()
            && t.height > 0
            && p.composition.role == Cell
        {
            // A tabular is one vertically centered box. Topskip applies
            // to the baseline of the whole box, not its first row.
            let scale = p.composition.cell.map_or(1., super::table::Cell::scale);
            let axis = self.em * super::relative_size(p.composition.size).0 * scale * 0.25;
            let skip = if p.composition.float_start {
                0
            } else if t.empty_first_line && self.xe == 0 {
                mp(self.top_skip + self.line_skip())
            } else {
                mp(self.top_skip).saturating_sub(t.height / 2 + mp(axis))
            };
            return r.up + skip;
        }
        let extra = match p.composition.role {
            // Titlepage starts with an empty box, vfil, a 60pt skip
            // and the title baseline. The remaining space is shared
            // between vfil, the two stretches at the foot and raggedbottom.
            Title if self.cover => {
                let title = self.top_skip + 8.5 * em;
                let tail = self
                    .undated_title(ps[end.paragraph].composition.role)
                    .map_or(0., |(gap, _)| gap);
                let occupied =
                    title + (end.baseline - r.baseline) as f32 / 1000. + 1.5 * self.cv + tail;
                title + (self.height - occupied).max(0.) / 3.0001
            }
            Part if self.part_page => {
                // \null\vfil ... \vfil\newpage. The newpage contributes
                // the third share of fil glue. A starred part has no
                // number line and no intermediate vertical skip.
                let first = self.top_skip
                    + if p.composition.number.is_empty() {
                        self.cv * 33. / 16.
                    } else {
                        self.cv * 28. / 16. + self.part_number_gap()
                    };
                let extra = end.baseline.saturating_sub(r.baseline) as f32 / 1000.;
                let occupied = first + extra + end.down as f32 / 1000.;
                first + (self.height - occupied).max(0.) / 3.0001
            }
            Part if !p.composition.number.is_empty() => self.top_skip + self.part_number_gap(),
            Section | Subsection | SmallSection
                if self.xe == 0 && p.composition.heading_style.is_some() =>
            {
                // A preceding heading leaves \@nobreak set, even if the
                // following \needspace caused the break. In that case
                // \@startsection omits its null box and before-skip.
                if r.paragraph > 0
                    && !p.composition.new_page
                    && matches!(
                        ps[r.paragraph - 1].composition.role,
                        Section | Subsection | SmallSection
                    )
                {
                    self.top_skip
                } else {
                    let style = p.composition.heading_style.unwrap();
                    let pitch = p
                        .line_pitch
                        .map_or(self.leading, |n| n.get() as f32 / 1000.);
                    self.top_skip
                        + f32::from(style.above) * 0.000430556 * em
                        + p.composition.parskip
                        + pitch
                        - self.leading
                }
            }
            Section if self.columns && self.xe == 0 => self.top_skip + 0.6 * self.cv,
            Subsection | SmallSection if self.columns => self.top_skip,
            Section | Subsection | SmallSection
                if self.xe == 0 && (!self.custom || r.paragraph == 0 || p.composition.new_page) =>
            {
                // jsclasses starts a standalone heading with a null box,
                // then cancels one normal baseline. The box keeps the
                // heading's paragraph glue from being discarded at the top
                // of a page. Ordinary body paragraphs have no such box.
                self.top_skip + self.cv - self.leading
                    + p.composition.parskip
                    + p.line_pitch
                        .map_or(self.leading, |n| n.get() as f32 / 1000.)
            }
            Body if self.xe == 0 && p.composition.runin && r.glyphs.start == 0 => {
                self.top_skip + self.cv * 0.5 + p.composition.parskip + self.runin_parskip(p)
            }
            Title if self.xe > 0 => {
                // \twocolumn[\@maketitle] starts inside a vbox. Only
                // the main vertical list inserts topskip before \null.
                let top = if self.columns { 0. } else { self.top_skip };
                top + 2. * self.article_quad() + self.article_pitch(Title)
            }
            Title if self.columns => 4.5 * em,
            Title => self.top_skip + 4.5 * em,
            // In the double-column float no initial topskip precedes
            // the chapter number. Its Japanese box supplies the ascent.
            Chapter if self.columns => {
                2. * self.cv
                    + if p.composition.starred {
                        self.zw * 2.488 * 0.88
                    } else {
                        self.zw * 2.074 * 0.88 + self.cv + 3.3 * em
                    }
            }
            Chapter => {
                self.top_skip
                    + 2. * self.cv
                    + if p.composition.starred {
                        // jsclasses sets the Huge baseline to 33 TeX points.
                        3.3 * em
                    } else {
                        2. * self.cv + 4.5 * em
                    }
            }
            // A display entered from vertical mode starts an empty
            // paragraph. Topskip belongs to that line. A continued
            // alignment on another page does not start a new one.
            Display if r.paragraph == 0 || p.composition.new_par && !p.composition.ams_row => {
                let (above, _) = self.display_skips(p, self.short_opening(r, p));
                let pitch = u64::from(p.line_pitch.map_or(1, NonZeroU32::get));
                let line = self.line_skip();
                return mp(self.top_skip + above) + pitch.max(r.up + mp(line));
            }
            _ => self.top_skip,
        };
        r.up.max(mp(extra))
    }

    pub(in super::super) fn chain(
        &self,
        rows: &mut [Row],
        ps: &[Paragraph],
        shaped: &[Shaped],
        capacity: u64,
        page: bool,
    ) -> Result<Vec<usize>, Error> {
        let mut notes = 0u64;
        let mut breaks = vec![];

        let em = self.em;
        let point = self.tex_point();
        let table_line = self.line_skip();
        let mut after_display = 0.;
        let mut after_figure = 0.;
        let mut pre_float: Option<usize> = None;
        let mut outer_depth = None;
        let mut in_title = false;
        let mut title_note = false;
        for i in 0..rows.len() {
            let (rest, t) = rows.split_at_mut(i);
            let (r, tail) = t.split_first_mut().unwrap();
            // Keep insertions on the title, authors and date together.
            // Below, r.extra becomes cumulative across the entire document.
            let role = ps[r.paragraph].composition.role;
            let after_title_note = title_note;
            title_note =
                matches!(role, Title | Subtitle | Author | Date) && (title_note || r.extra != 0);
            notes = notes.checked_add(r.extra).ok_or(Error::Overflow)?;
            if page {
                r.extra = notes;
            }
            let p = &ps[r.paragraph];
            r.short_display = false;
            r.replaces_below_display = false;
            if role != Center {
                in_title = role == Headline;
            }
            if role == Box && page && r.table.is_none() {
                if rest.last().is_none_or(|prev| prev.paragraph != r.paragraph) {
                    r.up += mp(p.composition.side.unwrap_or(0.));
                }
                if tail
                    .first()
                    .is_none_or(|next| next.paragraph != r.paragraph)
                {
                    r.down += mp(p.composition.side.unwrap_or(0.));
                }
            }
            // The list label is painted separately but still belongs to
            // the first line box. Its parentheses can be the only depth
            // before an item that starts with a display.
            if p.composition.js_text
                && r.glyphs.start == 0
                && let Some(item) = &p.composition.item
            {
                let face = self.item_latin(&p.composition, item.em);
                let size = self.latin_size(item.em);
                for c in item.label.chars().filter(char::is_ascii_graphic) {
                    if let Some((up, down)) =
                        super::super::latin::dimensions(p, face, size, c.encode_utf8(&mut [0; 4]))
                    {
                        r.up = r.up.max(up);
                        r.down = r.down.max(down);
                    }
                }
            }
            // Displaced tags already contribute at their final offset.
            if p.composition.measure_tag
                && !p.tagged_equation()
                && shaped[r.paragraph].tag_offset == 0.
                && let Some((up, down)) = p.tag_dimensions()
            {
                r.up = r.up.max(up);
                r.down = r.down.max(down);
            }
            if p.composition.qed.is_some() && p.composition.tag.is_some() {
                // The equation number occupies the right margin.
                // amsthm lowers the box by one display baseline.
                r.down = r
                    .down
                    .max(u64::from(p.line_pitch.map_or(1, NonZeroU32::get)));
            }
            // \LT@makecaption spans a real alignment row. Its first
            // baseline sits at least \ht\@arstrutbox above the row's ink
            // boundary even when all title characters are short.
            if role == LongCaption && rest.last().is_none_or(|prev| prev.paragraph != r.paragraph) {
                let stretch = ps
                    .get(r.paragraph + 1)
                    .and_then(|p| p.composition.cell)
                    .and_then(|cell| cell.caption_stretch())
                    .unwrap_or(1.);
                let strut =
                    (p.line_pitch.map_or(1, NonZeroU32::get) as f32 * stretch).round() as u64;
                r.up = r.up.max(strut * 7 / 10);
            }
            if role == PlainCaption {
                // The caption package puts a strut at the two ends of
                // the paragraph. Intervening lines use the text's ink.
                let pitch = u64::from(p.line_pitch.map_or(1, NonZeroU32::get));
                if rest.last().is_none_or(|prev| prev.paragraph != r.paragraph) {
                    r.up = r.up.max(pitch * 7 / 10);
                }
                if tail
                    .first()
                    .is_none_or(|next| next.paragraph != r.paragraph)
                {
                    r.down = r.down.max(pitch * 3 / 10);
                }
            }
            if (p.composition.listing_line.is_some() || p.composition.listing_title == Some(false))
                && !r.table.as_ref().is_some_and(|t| t.parallel.is_some())
            {
                // The listings line strut has the same 7:3 split as the
                // caption package. The class's small caption uses ink.
                let pitch = u64::from(p.line_pitch.map_or(1, NonZeroU32::get));
                r.up = r.up.max(pitch * 7 / 10);
                r.down = r.down.max(pitch * 3 / 10);
            }
            if r.up + r.down > capacity {
                return Err(typeset::Error::NoPagination.into());
            }
            let Some(prev) = rest.last() else {
                if role == Display && detached_tag(r, ps, shaped) <= 0. {
                    r.short_display = self.short_opening(r, p);
                    after_display = self.display_skips(p, r.short_display).1;
                }
                continue;
            };
            if r.table.as_ref().is_some_and(|t| t.continuation) {
                r.baseline = prev.baseline;
                r.locked = true;
                continue;
            }
            let before = ps[prev.paragraph].composition.role;
            let first = prev.paragraph != r.paragraph;
            // longtable inserts the header as a vbox and unboxes the
            // body. Only the header replaces the enclosing prevdepth.
            // A closing rule or skip already consumed its last row's depth.
            match prev.table.as_deref() {
                Some(t) if t.long && t.parallel.is_none() => {
                    if t.repeat.is_none()
                        && r.table.as_ref().is_some_and(|next| next.repeat.is_some())
                    {
                        outer_depth = Some(t.trailing_depth);
                    }
                }
                _ => outer_depth = Some(prev.down),
            }
            let follows_top = first && super::floats::resumes(rest, ps);
            // A deferred top float already starts the new page. Only
            // \clearpage also flushes the float before the next text.
            let new_page = p.composition.new_page
                && (!follows_top || self.xe != 0 || p.composition.clear_page);
            if first && (new_page || r.top_float && !follows_top) {
                breaks.push(i);
                r.locked = false;
            }
            // \l@part ends with \nobreak. The entry immediately after
            // it belongs on the same contents page, even if the part
            // entry itself would fit on the preceding page.
            else if first
                && p.composition.contents.is_some()
                && ps[prev.paragraph]
                    .composition
                    .contents
                    .is_some_and(|line| line.part)
            {
                r.locked = true;
            }
            // The paragraph immediately before displayed math carries
            // TeX's predisplaypenalty of 10000. A break there would
            // strand the introduction with no equation.
            else if first
                && (self.xe > 0 || !self.custom)
                && role == Display
                && !self.empty_display_line(p, before)
                && matches!(before, Body | Statement | Entry)
            {
                r.locked = true;
            } else if first
                && (role == Rule
                    || matches!(
                        before,
                        Unit | Rule
                            | Part
                            | Chapter
                            | Section
                            | Subsection
                            | Sub
                            | Claim
                            | SmallSection
                    ))
            {
                // A closing \hrule followed by a skip and a heading
                // can end the page. Keep the line with the preceding
                // material and let the heading penalty score the cut.
                let closing_rule = self.xe == 0
                    && !self.custom
                    && before == Rule
                    && ps[prev.paragraph].composition.bare_rule
                    && p.composition.gap > 0
                    && p.composition.skip_flex != 0
                    && (matches!(role, Section | Subsection | SmallSection)
                        || role == Rule && p.composition.bare_rule);
                r.locked = !(closing_rule
                    || role == Rule && prev.table.as_ref().is_some_and(|t| t.parallel.is_some()));
            }
            // In article.cls the author is a top-aligned tabular. Its
            // final strut still contributes depth when the date is empty.
            let depth = if self.xe > 0 && !self.cover && before == Author && role != Author {
                prev.down.max(mp(0.30 * self.article_pitch(Author)))
            } else {
                prev.down
            };
            let extent = depth + r.up;
            let line_skip = self.line_skip();
            let clearance = extent + mp(line_skip);
            let pitch = if r.table.as_ref().is_some_and(|t| t.parallel.is_some())
                && let Some((pair, _)) = p.composition.pairs.last()
            {
                mp(self.body_pitch(pair.outer_size))
            } else {
                u64::from(p.line_pitch.map_or(1, NonZeroU32::get))
            };
            // The row is indivisible, but TeX computes the next
            // baselineskip from the detached tag's own baseline.
            let tag = mp(detached_tag(prev, ps, shaped));
            let baseline = pitch + tag;
            let mut step = if self.xe == 0 {
                baseline.max(clearance)
            } else if p.composition.ams_row && extent.abs_diff(baseline) <= mp(0.001 * em) {
                // Formula boxes round the two halves of an article
                // strut in thousandths of an em. Avoid adding an entire
                // lineskip when the rounded sum equals the nominal pitch.
                baseline
            } else if extent > baseline {
                clearance
            } else {
                baseline
            };
            if first {
                let interline = step;
                let parskip = p.composition.parskip;
                let mut v = parskip;
                let mut float_display = None;
                if ps[prev.paragraph].composition.listing_line.is_some()
                    && p.composition.listing_line != Some(false)
                    && prev.table.as_ref().is_none_or(|t| t.parallel.is_none())
                {
                    v += 6. * PT;
                }
                if role == Rule {
                    step = extent;
                    v = if p.composition.bare_rule {
                        0.
                    } else if ps[prev.paragraph].composition.short_rule || p.composition.gap != 0 {
                        self.rule_only
                    } else {
                        self.rule_before
                    };
                    if before == Display {
                        // A rule resets prevdepth but does not cancel the
                        // below-display glue already on the vertical list.
                        v += after_display;
                    }
                } else if before == Rule && role != Display {
                    step = extent;
                    if !ps[prev.paragraph].composition.bare_rule {
                        v += self.rule_after;
                    } else if self.xe == 0
                        && !self.columns
                        && !self.custom
                        && matches!(role, Section | Subsection | SmallSection)
                        && p.composition.heading_style.is_none()
                    {
                        // \hrule resets \prevdepth. The null box at the
                        // start of a jsclasses heading gets no baseline
                        // glue, but the negative body baseline remains.
                        step = pitch;
                        v -= self.leading;
                    }
                } else if role == Display {
                    // An in-text float interrupts the vertical list, but
                    // the text preceding it still sets \predisplaysize.
                    let inserted = self.xe == 0
                        && ps[prev.paragraph].composition.float_end
                        && !ps[prev.paragraph].composition.float_here
                        && !follows_top;
                    let prior_line = if inserted && !p.composition.new_par {
                        pre_float.map(|at| &rest[at])
                    } else {
                        Some(prev)
                    };
                    let short = self.short_display(r, prior_line, ps, shaped);
                    r.short_display = short;
                    // In vertical mode TeX first starts a paragraph,
                    // then adds an empty line before the display. Its
                    // depth is zero even for a very tall formula.
                    // After another display, the parent counter's link
                    // destination in subequations also occupies an empty
                    // text line before align starts its own display.
                    let empty = self.empty_display_line(p, before);
                    // Reuse that same decision during page breaking.
                    // Consecutive displays start with no preceding text.
                    // TeX keeps the previous below skip and chooses a new
                    // above skip. Rows in one AMS alignment share both.
                    let consecutive = before == Display && !p.composition.ams_row;
                    let below = if consecutive { after_display } else { 0. };
                    // Rows within an alignment take only the fixed jot.
                    v = if p.composition.ams_row {
                        self.jot
                    } else {
                        let (above, after) = self.display_skips(p, short);
                        // TeX's detached right number is the final box
                        // of the display and replaces its below skip.
                        after_display = if detached_tag(r, ps, shaped) > 0. {
                            0.
                        } else {
                            after
                        };
                        above
                    };
                    v += below;
                    if empty {
                        let line = mp(self.line_skip());
                        let heading = if before == Rule {
                            // A vertical rule sets TeX's prevdepth to
                            // ignore_depth. The empty box has no height.
                            if !ps[prev.paragraph].composition.bare_rule {
                                v += self.rule_after;
                            }
                            0
                        } else {
                            // The empty line belongs to the current font
                            // group, before everydisplay changes its pitch.
                            (mp(self.body_pitch(p.composition.size)) + tag).max(prev.down + line)
                        };
                        step = heading + pitch.max(r.up + line);
                        v += parskip;
                        float_display = Some((true, v));
                    } else if inserted {
                        float_display = Some((false, v + parskip));
                    }
                } else if before == Display {
                    v = after_display;
                    if let Some(fixed) =
                        self.display_heading_pitch(p, prev.down.saturating_sub(tag), pitch)
                    {
                        step = fixed + tag;
                    }
                    if role == Body
                        && (p.composition.new_par || self.xe == 0 && p.composition.runin)
                    {
                        v += parskip;
                    }
                }
                // quote starts a list. jsclasses' \@listi evaluates
                // \topsep at entry, with the outer \baselinestretch,
                // before a \small inside the quotation changes pitch.
                // center uses the previously stored trivlist skip.
                let quote_skip = if self.xe == 0 { self.leading } else { self.cv } * 0.5;
                if matches!(role, Center | Quote | Headline) {
                    if role == Quote && before == Quote && p.composition.quote_next {
                        v = 0.;
                    } else if matches!(before, Center | Headline) {
                        v = if role == Quote {
                            quote_skip + parskip
                        } else if self.xe == 0
                            && role == Center
                            && before == Center
                            && !in_title
                            && p.composition.gap != 0
                        {
                            // A centered \\[length] continues the paragraph.
                            // The group around a sized run ends before the
                            // break, leaving the enclosing baseline skip.
                            step = mp(self.body_pitch(p.composition.size)).max(clearance);
                            0.
                        } else if p.composition.gap == 0 {
                            0.
                        } else {
                            parskip
                        };
                    } else {
                        v += if role == Quote {
                            quote_skip
                        } else {
                            self.cv * 0.5
                        };
                    }
                } else if matches!(before, Center | Quote | Headline) {
                    v += if before == Quote {
                        quote_skip
                    } else {
                        self.cv * 0.5
                    };
                }
                if role == Picture && !p.composition.noindent {
                    // center is a trivlist. Its vertical glue follows
                    // addvspace, taking the maximum with a preceding display.
                    v = if before == Display {
                        v.max(0.8 * em)
                    } else {
                        v + 0.8 * em
                    };
                } else if before == Picture && !ps[prev.paragraph].composition.noindent {
                    // In jsclasses, the paragraph after the centered
                    // image has its own parskip in addition to topsep.
                    v = 0.8 * em
                        + if self.xe == 0 && role == Body {
                            parskip
                        } else {
                            0.
                        };
                }
                let scale = if p.composition.size == 9 { 0.9 } else { 1. };
                if matches!(role, Sub | Claim) {
                    v = if before == Display {
                        // A heading starts a real paragraph after addvspace.
                        r.replaces_below_display = self.sub_before * scale > v;
                        v.max(self.sub_before * scale) + parskip
                    } else {
                        v + self.sub_before * scale
                    };
                }
                if matches!(before, Sub | Claim) {
                    v += self.sub_after * scale;
                }
                if self.xe > 0
                    && p.composition.bib_label.is_some()
                    && ps[prev.paragraph].composition.bib_label.is_some()
                {
                    // article.cls implements thebibliography as a list.
                    let list = ArticleList::new(self.xe, p.composition.size, 0);
                    v = list.par()
                        + p.composition
                            .bib_sep
                            .map_or(list.item(), |gap| gap.resolve(pitch, point));
                } else if p.composition.hanging
                    && ps[prev.paragraph].composition.hanging
                    && let Some(gap) = p.composition.bib_sep
                {
                    v = gap.resolve(pitch, point);
                }
                if role == Part && !self.part_page {
                    v += 4. * 0.430556 * em;
                    if !p.composition.number.is_empty() {
                        step = mp(self.cv * 21. / 16. + self.part_number_gap());
                    }
                }
                if before == Part && !self.part_page {
                    v += 3. * 0.430556 * em;
                }
                if role == Box || before == Box {
                    v += 0.3 * em;
                }
                let closing_skip = if self.xe != 0 || self.columns {
                    0.
                } else if p.composition.after_statement {
                    p.composition.theorem_skip(self.em, self.cv * 0.5)
                } else {
                    p.composition.after_proof.unwrap_or(0) as f32 / 1000.
                };
                if matches!(role, Section | Subsection | SmallSection) {
                    if !matches!(before, Part | Section | Subsection | SmallSection) {
                        v += if let Some(style) = p.composition.heading_style {
                            f32::from(style.above) * 0.000430556 * em
                        } else if !self.columns {
                            self.cv
                        } else if role == Section {
                            0.6 * self.cv
                        } else {
                            0.
                        };
                    }
                    // Both the last formula and the enclosing trivlist
                    // end before the heading's null box. \addvspace
                    // replaces the display skip only with a larger one.
                    if before == Display {
                        r.replaces_below_display = closing_skip > after_display;
                        v += (closing_skip - after_display).max(0.);
                    } else {
                        v += closing_skip;
                    }
                    if matches!(before, Title | Subtitle | Author | Date) && !self.columns {
                        v = 2.3 * em + self.cv;
                    }
                }
                if self.columns {
                    if let Some(style) = ps[prev.paragraph].composition.heading_style {
                        v += f32::from(style.below) * 0.000430556 * em;
                    } else if before == Section {
                        v += 0.4 * self.cv;
                    }
                } else {
                    if let Some(style) = ps[prev.paragraph].composition.heading_style {
                        v += f32::from(style.below) * 0.000430556 * em;
                    } else if matches!(before, Section | Subsection)
                        && p.composition.contents.is_none()
                    {
                        v += 0.5 * self.cv;
                    }
                    if self.xe > 0
                        && p.composition.runin
                        && !matches!(before, Section | Subsection | SmallSection)
                    {
                        if before == Display {
                            // article.cls uses \addvspace for \paragraph.
                            // Keep the larger skip and its own elasticity.
                            v = after_display.max(3.25 * self.article_ex()) + parskip;
                        } else {
                            v += 3.25 * self.article_ex();
                        }
                    }
                }
                if role == SummaryTitle && matches!(before, Title | Subtitle | Author | Date) {
                    v = 2.3 * em;
                    if self.columns {
                        step = extent + mp(0.1 * em);
                    } else if self.xe == 0 && !self.cover && after_title_note {
                        // jsclasses inserts \@thanks after the final title
                        // skip. The abstract's opening center can no longer
                        // merge its topsep with that skip via \addvspace.
                        v += 0.5 * self.cv;
                    }
                }
                if before == SummaryTitle && role == Summary {
                    // center terminates with half a Cvs. The heading
                    // inserts -.5em in the optical 9 pt Roman font.
                    v = 0.5 * self.cv - 0.45 * em * 1.027771;
                }
                if self.book && self.xe == 0 {
                    if role == Summary && before != Summary {
                        v += self.cv * 0.5;
                    } else if before == Summary && role != Summary {
                        // topsep of the closing list plus \baselineskip.
                        v += self.cv * 1.5;
                    }
                }
                if before == Chapter {
                    v = 3. * self.cv;
                }
                if self.xe > 0 && p.composition.contents.is_some() {
                    v += self.article_heading_gap(before, &p.composition).0;
                } else if let Some(entry) = p.composition.contents.filter(|line| line.primary)
                    && (before != Chapter || self.book)
                {
                    // jsbook inserts a running mark after the contents
                    // title. Without that mark (jsreport), \addvspace
                    // coalesces with the chapter's larger 3 Cvs skip.
                    v += if entry.part { 2.25 * em } else { em };
                }
                if role == Subtitle {
                    v = 0.;
                }
                if role == Author && matches!(before, Title | Subtitle) {
                    v = if self.cover { 3. * em } else { 1.5 * em };
                }
                if role == Date && matches!(before, Title | Subtitle) {
                    v = if self.cover { 6.2 * em } else { 4.1 * em };
                }
                if role == Date && before == Author {
                    v = if self.cover {
                        1.5 * em
                    } else if self.columns {
                        em
                    } else {
                        0.9 * em
                    };
                }
                // A [t] tabular's depth includes all but its first row.
                // TeX then uses lineskip from the last strut to the actual
                // ascent of the next line. Older files use one Author
                // paragraph per row, newer ones have explicit line breaks.
                let multiline_author = before == Author
                    && (!self.cover || role == Date)
                    && self.xe == 0
                    && i >= 2
                    && ps[rest[i - 2].paragraph].composition.role == Author;
                if role == Date && multiline_author && !self.cover {
                    v = em;
                }
                // \@maketitle ends with a centered block and 1.5em of
                // vertical space. If the paper opens with a theorem,
                // \addvspace keeps the larger skip, just like body text.
                if matches!(before, Author | Title | Subtitle | Date)
                    && (role == Body || self.xe == 0 && role == Statement)
                {
                    v += 2.3 * em;
                }
                if !self.cover
                    && !matches!(role, Title | Subtitle | Author | Date)
                    && (!self.columns || role == SummaryTitle)
                    && let Some((gap, depth)) = self.undated_title(before)
                {
                    v += gap;
                    if role == SummaryTitle && !multiline_author {
                        let lineskip = mp(depth + 0.1 * em) + r.up;
                        step = if self.columns {
                            lineskip
                        } else {
                            pitch.max(lineskip)
                        };
                    }
                }
                if multiline_author
                    && (role == Date
                        || role == SummaryTitle
                        || matches!(role, Body | Statement) && !self.columns)
                    && let Some((_, depth)) = self.undated_title(before)
                {
                    step = mp(depth).max(prev.down) + mp(line_skip) + r.up;
                }
                if self.xe > 0 {
                    let ex = self.article_ex();
                    let par = parskip;
                    let front = matches!(before, Title | Subtitle | Author | Date);
                    let quad = self.article_quad();
                    // The center around the title contributes a normal
                    // \topsep + \partopsep. An empty author tabular still
                    // has a baseline. A missing date contributes no line.
                    let center = self.article_center_skip();
                    let author = if matches!(before, Title | Subtitle) {
                        1.5 * quad + self.article_pitch(Author) + par
                    } else {
                        0.
                    };
                    // The quotation uses the small list parameters. At the
                    // two adjacent lists \addvspace keeps the larger skip,
                    // with the new \parskip already included in the second.
                    let quotation = PT
                        * match self.xe {
                            11 => 9.,
                            12 => 12.,
                            _ => 6.,
                        };
                    // After \maketitle, \addvspace normally takes the
                    // larger skip. An intervening \vspace ends in zero
                    // glue, so both skips survive. Its own amount is
                    // added once below with the other explicit gaps.
                    let after_title = |next: f32| {
                        let tail = 1.5 * quad;
                        if p.composition.gap != 0 && !self.columns {
                            tail + next
                        } else {
                            tail.max(next)
                        }
                    };
                    if front && role == SummaryTitle {
                        v = author + center + after_title(center + par);
                    } else if front && role == Body {
                        v = author + center + 1.5 * quad + par;
                    } else if before == SummaryTitle && role == Summary {
                        // \vspace{-.5em} is measured in the bold face of
                        // the abstract label, before the quotation starts.
                        let bold_quad = match (self.article_font, self.xe) {
                            (None, _) => 1.,
                            (_, 10) => 1.18333,
                            _ => 1.15,
                        };
                        v = center.max(quotation + par)
                            - 0.5 * em * self.article_size(9) * bold_quad;
                    } else if before == Summary && role == Body {
                        v = quotation + par;
                    }
                    if role == Author && matches!(before, Title | Subtitle) {
                        v = 1.5 * quad + par;
                    }
                    if role == Date && !self.cover {
                        if matches!(before, Title | Subtitle) {
                            // An empty author still has a tabular baseline.
                            v = author + quad + par;
                            step = mp(self.leading);
                        } else if before == Author {
                            // \@date is large but the paragraph closes in
                            // normalsize. Use lineskip only for tall lines.
                            step = if extent > mp(self.leading) {
                                extent + mp(PT)
                            } else {
                                mp(self.leading)
                            };
                            v = quad + par;
                        }
                    }
                    if matches!(role, Section | Subsection | SmallSection) {
                        let head = if role == Section { 3.5 * ex } else { 3.25 * ex };
                        v = par
                            + if front {
                                author + center + after_title(head)
                            } else {
                                head
                            };
                        step = pitch.max(clearance);
                    }
                    if matches!(before, Section | Subsection | SmallSection) {
                        v = par + self.article_heading_gap(before, &p.composition).0;
                        step = interline;
                    }
                }
                // flushleft and flushright are trivlists. Account for the
                // outside skip once, including two adjacent environments.
                // With positive article paragraph spacing parskip.sty
                // removes both topsep and partopsep.
                let topsep = match self.xe {
                    0 => self.cv * 0.5,
                    11 => 9. * PT,
                    12 => 10. * PT,
                    _ => 8. * PT,
                };
                if role == Body
                    && before == Body
                    && (self.xe == 0 || self.parskip == 0.)
                    && p.flush_boundary(&ps[prev.paragraph])
                {
                    v += topsep;
                }
                let parsep = ArticleList::new(
                    self.xe,
                    p.composition.size,
                    p.composition.sequence.map_or(0, |seq| seq.depth),
                )
                .par();
                if first && (role == Caption || before == Caption) {
                    v = 0.5 * self.em + parskip;
                }
                if !matches!(before, Section | Subsection | SmallSection | Display)
                    && !matches!(role, Section | Subsection | SmallSection | Display)
                {
                    if p.composition.after_statement
                        || role == Statement && p.composition.proof.is_none()
                    {
                        v = v.max(p.composition.theorem_skip(self.em, topsep));
                    }
                }
                if !matches!(before, Section | Subsection | SmallSection)
                    && !matches!(role, Section | Subsection | SmallSection | Display)
                    && (before != Display || self.xe > 0)
                    && let Some(skip) = self.proof_skip(&p.composition)
                {
                    v = v.max(skip);
                }
                let prior = &ps[prev.paragraph].composition;
                // jsclasses resets the first-level list skips in \small
                // and \footnotesize. The enclosing paragraph contributes
                // its parskip once at each end. Within the list, parsep
                // replaces that parskip. Honor explicit enumitem lengths.
                let list_top = |block: &super::BlockStyle| {
                    if self.xe != 0 {
                        ArticleList::new(self.xe, block.size, block.sequence.map_or(0, |s| s.depth))
                            .top()
                    } else if matches!(block.size, 8 | 9)
                        || block.sequence.is_some_and(|s| {
                            s.outer > 0. || s.outer_bp > 0. || s.outer_default != 0
                        })
                    {
                        0.
                    } else {
                        topsep
                    }
                };
                // A positive heading skip in jsclasses inserts a null
                // box before its glue. The list's closing topsep is on
                // the other side of that box and cannot collapse into it.
                let end_list = |before: f32, gap: f32| {
                    if self.xe == 0
                        && matches!(role, Section | Subsection | SmallSection)
                        && p.composition
                            .heading_style
                            .map_or(!self.columns || role == Section, |s| s.above > 0)
                    {
                        // The inner list and the enclosing trivlist
                        // both end *before* the null box. \addvspace
                        // keeps the larger of their two final skips.
                        before + (gap - closing_skip).max(0.)
                    } else {
                        before.max(gap + parskip)
                    }
                };
                if let Some(seq) = p.composition.sequence {
                    // A list item can contain several ordinary paragraphs.
                    // Its \parsep applies between them and before the
                    // following item, even when the latter starts a link.
                    if (self.xe == 0 || seq.group.compact)
                        && !seq.first
                        && (before == Entry || before == Body && prior.sequence.is_some())
                        && matches!(role, Entry | Body)
                    {
                        v = (v - parskip).max(0.);
                    }
                    if let Some(item) = p.composition.item.as_ref() {
                        let opening = seq.group.top(item.em, list_top(&p.composition));
                        if item.first {
                            // A list on the proof heading's line has no
                            // separate topsep. Keep the proof's own skip.
                            // After a jsclasses heading \@nbitem also
                            // suppresses the opening topsep, not the end.
                            if self.xe != 0
                                || (!(seq.headed && p.composition.proof.is_some())
                                    && (self.columns
                                        || !matches!(before, Section | Subsection | SmallSection)))
                            {
                                v = v.max(opening + parskip);
                            }
                        } else if self.xe > 0 && before == Display {
                            v = v.max(item.sep) + if seq.group.compact { 0. } else { parsep };
                        } else {
                            // The preceding display already contributed
                            // its below-display skip, even at an item end.
                            v = v.max(item.sep + if seq.group.compact { 0. } else { parsep });
                        }
                        if before == Display && self.xe == 0 {
                            let skip = if item.first { opening } else { item.sep };
                            r.replaces_below_display = skip > after_display;
                        }
                    }
                } else if let Some(seq) = prior.sequence {
                    // A standalone proof box starts after the list's
                    // closing topsep, just like a following paragraph.
                    if seq.closing_skip() {
                        let em = prior.item.as_ref().map_or(self.em, |it| it.em);
                        let closing = seq.group.top(em, list_top(prior));
                        if before == Display && closing > after_display {
                            r.replaces_below_display = true;
                        }
                        v = end_list(v, closing);
                    }
                } else if let Some(item) = p.composition.item.as_ref() {
                    v = if item.first && before != Statement {
                        list_top(&p.composition) + parskip
                    } else {
                        item.sep + parsep
                    };
                } else if before == Entry && !p.composition.qed_row {
                    v = end_list(v, list_top(prior));
                }
                // The one-column jsclasses \paragraph also starts with a
                // null box. Add its positive skip *after* the preceding
                // list, theorem or proof has resolved its closing glue.
                if self.xe == 0
                    && !self.columns
                    && p.composition.runin
                    && !matches!(before, Section | Subsection | SmallSection)
                    && !prev.table.as_ref().is_some_and(|t| t.last)
                {
                    v += 0.5 * self.cv;
                }
                // amsthm ends a trivlist. The following ordinary
                // paragraph contributes a new parskip. Consecutive
                // theorem environments combine their list glue.
                if p.composition.after_statement && role == Body {
                    v = p.composition.theorem_skip(self.em, topsep).max(v) + parskip;
                }
                if r.table.as_ref().is_some_and(|t| t.parallel.is_some())
                    || prev.table.as_ref().is_some_and(|t| t.parallel.is_some())
                {
                    if r.table
                        .as_ref()
                        .is_some_and(|t| t.long && t.first && t.parallel.is_none())
                    {
                        // A longtable starts in vertical mode, even after
                        // side-by-side minipages. LTpre is the only glue.
                        step = extent;
                        v = self.table_skip;
                    } else if role == Rule || before == Rule {
                        step = extent;
                        v = 0.;
                    } else if self.xe == 0
                        && !self.columns
                        && matches!(role, Section | Subsection | SmallSection)
                        && r.table.is_none()
                        && p.composition
                            .heading_style
                            .is_none_or(|style| style.above > 0)
                    {
                        // jsclasses places a null box and backs up one
                        // body baseline before the section's own skip.
                        // A deep minipage changes the null box's lineskip,
                        // independently of the title's height and size.
                        let body = mp(self.leading);
                        step = pitch
                            + if prev.down > body {
                                prev.down - body + mp(line_skip)
                            } else {
                                0
                            };
                    } else {
                        step = if extent > pitch { clearance } else { pitch };
                        let after_heading = if self.xe == 0
                            && matches!(before, Section | Subsection | SmallSection)
                            && prev.table.is_none()
                        {
                            v - parskip
                        } else {
                            0.
                        };
                        v = after_heading
                            + if page && r.table.as_ref().is_some_and(|t| t.parallel.is_some()) {
                                p.composition
                                    .pairs
                                    .last()
                                    .map_or(0., |(pair, _)| pair.outer_skip)
                            } else {
                                parskip
                            };
                        if prev
                            .table
                            .as_ref()
                            .is_some_and(|t| t.long && t.last && t.parallel.is_none())
                        {
                            v += self.table_skip;
                        }
                        if ps[prev.paragraph].composition.listing_line.is_some()
                            && prev.table.as_ref().is_none_or(|t| t.parallel.is_none())
                        {
                            v += 6. * PT;
                        }
                    }
                    // The center environment surrounds the outer box. Its
                    // skips sit outside the frame and disappear at a break.
                    if [prev, &*r].iter().any(|line| {
                        line.table
                            .as_ref()
                            .and_then(|t| t.parallel.as_ref())
                            .is_some_and(|pos| pos.centered)
                    }) {
                        v += if self.xe == 0 {
                            self.cv * 0.5
                        } else {
                            self.article_center_skip()
                        };
                    }
                } else if role == Node && r.table.is_some() {
                    let heading = matches!(before, Section | Subsection | SmallSection);
                    let part = if heading {
                        (if self.xe == 11 || self.xe == 12 {
                            3.
                        } else {
                            2.
                        }) * PT
                    } else {
                        0.
                    };
                    // A diagram directly inside a minipage is an ordinary
                    // line box. A surrounding center/list supplies its own
                    // skips. Adding another topsep on both sides can force
                    // the opposite pane onto an entirely different page.
                    let inline = p.composition.pane_width().is_some() && !p.composition.float_start;
                    after_figure = if inline { 0. } else { topsep + part };
                    if !heading && !inline {
                        v = v.max(topsep + parskip);
                    }
                    step = extent + mp(line_skip);
                } else if before == Node && prev.table.is_some() {
                    // A tikz-cd picture has a real depth. TikZ sketches
                    // otherwise use the lower edge as their baseline.
                    step = if role == Caption
                        && let Some(depth) = prev.table.as_ref().and_then(|t| t.matrix_depth)
                    {
                        if depth + r.up > pitch {
                            clearance
                        } else {
                            prev.down + (pitch - depth)
                        }
                    } else if r.up > pitch {
                        extent + mp(line_skip)
                    } else {
                        prev.down + pitch
                    };
                    v = parskip
                        + if role == Caption {
                            0.5 * self.em
                        } else {
                            after_figure
                        };
                } else if let Some(t) = r.table.as_deref() {
                    step = if t.empty_first_line && self.xe == 0 {
                        // The empty line has zero height and depth. Its
                        // baseline belongs to the table's local size.
                        r.up + if prev.down > pitch {
                            prev.down + mp(table_line)
                        } else {
                            pitch
                        }
                    } else {
                        extent
                    };
                    v = if !t.first {
                        0.
                    } else if t.long && before == LongCaption {
                        // The caption's top-aligned parbox finishes with a
                        // full local baselineskip, outside arraystretch.
                        r.locked = true;
                        ps[prev.paragraph]
                            .line_pitch
                            .map_or(self.leading, |n| n.get() as f32 / 1000.)
                    } else if t.long {
                        // longtable uses a separate \vskip\LTpre. It
                        // follows the section's after-skip, even when
                        // there is no intervening paragraph.
                        self.long_table_pre(before, v - parskip)
                    } else if self.xe == 0 && before == Caption && p.composition.tied {
                        // A caption above a tabular inside the same float
                        // leaves \belowcaptionskip, not the center topsep.
                        self.caption_below(before) + table_line
                    } else if matches!(before, Section | Subsection | SmallSection)
                        || p.composition.cell.is_some_and(|cell| !cell.centered())
                    {
                        // A plain alignment has no center environment's
                        // list glue. Retain a preceding heading's own skip.
                        v + ps[prev.paragraph].composition.parskip + table_line
                    } else {
                        ps[prev.paragraph].composition.parskip + self.cv * 0.5 + table_line
                    };
                } else if prev.table.as_ref().is_some_and(|t| t.last) {
                    step = extent;
                    if prev.table.as_ref().is_some_and(|t| t.long) {
                        // The alignment ends the vertical box. The next
                        // paragraph gets a full baseline skip after LTpost.
                        step = prev.down + pitch.max(r.up);
                        // jsclasses inserts a null box then backs up a
                        // baseline before the heading's own before-skip.
                        // The null box uses the outer interline glue.
                        if self.xe == 0 && matches!(role, Section | Subsection | SmallSection) {
                            v += self.table_skip;
                            if p.composition
                                .heading_style
                                .map_or(!self.columns || role == Section, |s| s.above > 0)
                            {
                                let glue = outer_depth.map_or(0., |depth| {
                                    if depth > mp(self.leading) {
                                        line_skip
                                    } else {
                                        self.leading - depth as f32 / 1000.
                                    }
                                });
                                v += glue - self.leading;
                            }
                        } else {
                            v = self.table_skip + parskip;
                        }
                    } else if self.xe == 0 && role == Caption && p.composition.tied {
                        // \centering is a declaration inside a table.
                        // A deep tabular and its caption are separated
                        // only by \abovecaptionskip and \lineskip.
                        v = 0.5 * em + table_line;
                    } else if self.xe > 0 && p.composition.runin {
                        step = extent + mp(PT);
                        v = parskip + 3.25 * self.article_ex();
                    } else if self.xe == 0
                        && !self.columns
                        && matches!(role, Section | Subsection | SmallSection)
                    {
                        // The null box in jsclasses' \@startsection follows
                        // the deep tabular with \lineskip. The heading is
                        // a full baseline below that box. The before-skip
                        // cancels the negative baseline, leaving only the
                        // half-line at the end of a center environment.
                        step = prev.down + mp(table_line) + pitch.max(r.up);
                        let centered = ps[prev.paragraph]
                            .composition
                            .cell
                            .is_some_and(|c| c.centered());
                        v = parskip + if centered { self.cv * 0.5 } else { 0. };
                    } else {
                        if ps[prev.paragraph]
                            .composition
                            .cell
                            .is_some_and(|cell| cell.centered())
                        {
                            v += self.cv * 0.5;
                        }
                        v += table_line;
                    }
                } else if first && role == LongCaption {
                    step = extent;
                    v = self.long_table_pre(before, v - parskip);
                }
                if role == Body {
                    v += self.runin_parskip(p);
                }
                if p.composition.tied && !p.composition.new_page {
                    r.locked = true;
                }
                // In-text floats are inserted as a vertical box with
                // intextsep on both sides. No baselineskip above the box.
                // The line after the float resumes the earlier prevdepth.
                let after_float = ps[prev.paragraph].composition.float_end;
                if p.composition.float_start {
                    if !after_float {
                        pre_float = Some(i - 1);
                    }
                    // float.sty's [H] is an ordinary in-place vbox. It
                    // participates in interline glue, unlike a float insert.
                    step = if p.composition.float_here && self.xe == 0 {
                        clearance
                    } else {
                        extent
                    };
                    v = self.intext_sep() + self.caption_above(role);
                    if after_float {
                        v += self.intext_sep() + self.caption_below(before);
                    }
                } else if p.composition.plain_caption() {
                    // article.cls inserts an ordinary hbox after the
                    // skip, retaining the preceding line's depth.
                    step = if role == ArticleCaption {
                        interline
                    } else {
                        extent
                    };
                    v = self.caption_above(role);
                } else if self.xe == 0
                    && p.composition.float_end
                    && !p.composition.centered
                    && before == Center
                    && role == Body
                {
                    // A plain explanatory paragraph inside the same
                    // figure inherits \@parboxrestore's zero parskip.
                    // \centering here is a declaration, not a center list.
                    v = 0.;
                } else if after_float {
                    let depth = if ps[prev.paragraph].composition.float_here && self.xe == 0 {
                        0
                    } else {
                        pre_float.map_or(0, |at| rest[at].down)
                    };
                    let float_skip = self.intext_sep() + self.caption_below(before);
                    if let Some((empty, above)) = float_display {
                        // Resume prevdepth at the next line. An empty line
                        // contributes its own baseline and resets the
                        // depth before the formula.
                        let line = mp(line_skip);
                        let (lead, depth) = if empty {
                            let body = mp(self.body_pitch(p.composition.size));
                            (body.saturating_sub(depth).max(line), 0)
                        } else {
                            (0, depth)
                        };
                        step = prev.down + lead + pitch.saturating_sub(depth).max(r.up + line);
                        v = float_skip + above;
                    } else {
                        step = prev.down + pitch.saturating_sub(depth).max(r.up);
                        v = float_skip + parskip;
                    }
                    if self.xe == 0 && role == Statement {
                        // An in-text insertion ends with a penalty. The
                        // following trivlist still gets its own topsep.
                        // float.sty's [H] ends with glue instead, so
                        // \addvspace keeps the larger of the two skips.
                        let opening = self
                            .proof_skip(&p.composition)
                            .unwrap_or_else(|| p.composition.theorem_skip(self.em, topsep));
                        v += if prior.float_here {
                            (opening - self.intext_sep()).max(0.)
                        } else {
                            opening
                        };
                    } else if matches!(role, Section | Subsection | SmallSection) {
                        v += self.cv;
                    } else if self.xe == 0 && p.composition.runin {
                        step = prev.down + pitch.max(r.up);
                        v += self.cv * 0.5 + self.runin_parskip(p);
                    }
                }
                if r.table.as_ref().is_none_or(|t| t.parallel.is_none()) {
                    if p.composition.listing_line == Some(false)
                        && ps[prev.paragraph].composition.listing_line.is_some()
                    {
                        // Consecutive line struts fit exactly. TeX only
                        // inserts lineskip when their sum exceeds the pitch.
                        step = if extent > pitch { clearance } else { pitch };
                    } else if p.composition.listing_line == Some(true)
                        && ps[prev.paragraph].composition.listing_title.is_some()
                    {
                        step = if extent > pitch { clearance } else { pitch };
                        v = 3. * PT;
                    } else if p.composition.listing_title.is_some() {
                        // \lst@MakeCaption resets paragraph spacing before
                        // it calls either the class or the package.
                        v = 9. * PT;
                    }
                }
                // listings builds its top rule on a separate line and
                // backs up by one pitch minus the rule box. The following
                // strut is joined with zero interline glue. Minipages
                // include their own frame in pane_metrics().
                let margin = mp(3.4 * PT);
                if p.composition.listing_line == Some(true)
                    && super::super::callout::listing_rules(p).0
                    && r.table.as_ref().is_none_or(|t| t.parallel.is_none())
                {
                    step = r.up + margin + mp(line_skip);
                }
                // The bottom rule starts at the last strut's depth with
                // \nointerlineskip. Its own depth replaces \prevdepth
                // when measuring the paragraph that follows.
                if ps[prev.paragraph].composition.listing_line.is_some()
                    && prev.table.as_ref().is_none_or(|t| t.parallel.is_none())
                    && super::super::callout::listing_rules(&ps[prev.paragraph]).1
                {
                    step = prev.down
                        + if r.up + margin > pitch {
                            r.up + margin + mp(line_skip)
                        } else {
                            pitch
                        };
                }
                let glue = p.composition.gap as f32 / 1000. + v;
                // Explicit negative space may eat interline glue only.
                step = step
                    .saturating_add_signed((glue * 1000.).round() as i64)
                    .max(extent);
            } else if !p.line_gaps.is_empty() {
                // The line builder stores positive explicit skips before
                // the next line and subtracts negative ones from its pitch.
                // Apply the class magnification only to that adjustment.
                let nominal = r.pitch.map_or(pitch, |n| u64::from(n.get()));
                let extra = nominal as i64 - pitch as i64 + r.before as i64;
                let delta = (extra as f64 * f64::from(point / PT)).round() as i64;
                step = step.saturating_add_signed(delta).max(extent);
            }
            if follows_top {
                // Two boxes in the top list share floatsep. The following
                // text column starts with textfloatsep and a fresh topskip.
                let gap = if r.top_float {
                    r.locked = true;
                    12. * PT
                } else if self.xe > 0 {
                    20. * PT
                } else {
                    2. * em
                };
                step = prev.down + self.caption_skip(before) + mp(gap) + self.top_line(r, ps, r);
            }
            r.baseline = prev.baseline.checked_add(step).ok_or(Error::Overflow)?;
        }
        // A figure is one TeX vbox. The paragraph boundary before
        // the caption is already tied, but a multi-line caption has
        // internal breakpoints too. Leave oversized groups splittable.
        let mut figure = None;
        for i in 0..rows.len() {
            let row = &rows[i];
            let b = &ps[row.paragraph].composition;
            if b.float_start && (i == 0 || rows[i - 1].paragraph != row.paragraph) {
                figure = (b.float_here || self.can_float() && b.float_top.is_some()).then_some(i);
            }
            if b.float_end
                && rows.get(i + 1).is_none_or(|r| r.paragraph != row.paragraph)
                && let Some(first) = figure.take()
            {
                let height = rows[first].up
                    + row.baseline.saturating_sub(rows[first].baseline)
                    + row.down
                    + self.caption_skip(b.role);
                if height <= capacity {
                    for r in &mut rows[first + 1..=i] {
                        r.locked = true;
                    }
                }
            }
        }
        Ok(breaks)
    }

    fn intext_sep(&self) -> f32 {
        match self.xe {
            0 => 1.2 * self.em,
            12 => 14. * PT,
            _ => 12. * PT,
        }
    }

    pub(super) fn caption_above(&self, role: Role) -> f32 {
        match role {
            ArticleCaption => 10. * PT,
            PlainCaption if self.xe > 0 => 10. * PT,
            PlainCaption | Caption => 0.5 * self.em,
            _ => 0.,
        }
    }

    fn caption_below(&self, role: Role) -> f32 {
        if self.xe == 0 && matches!(role, PlainCaption | Caption) {
            0.5 * self.em
        } else {
            0.
        }
    }

    pub(super) fn caption_skip(&self, role: Role) -> u64 {
        mp(self.caption_below(role))
    }

    fn long_table_pre(&self, before: Role, gap: f32) -> f32 {
        if self.xe == 0 && matches!(before, Section | Subsection | SmallSection) {
            self.table_skip + gap
        } else {
            self.table_skip
        }
    }

    pub(super) fn reservation(&self, prev: &Row, next: &Row, ps: &[Paragraph]) -> u64 {
        if prev.paragraph == next.paragraph {
            return 0;
        }
        let block = &ps[next.paragraph].composition;
        if block.need_lines == 0 {
            return 0;
        }
        // A later size change or the first line of a listing cannot
        // retroactively change the baselineskip used by needspace.
        // The package removes the last skip from the vertical list,
        // then adds it to the requested amount before testing the goal.
        mp(self.body_pitch(block.need_size) * f32::from(block.need_lines))
            .saturating_add_signed(i64::from(block.need_gap))
    }

    // A non-discardable null box precedes the heading. Its before-skip
    // therefore contributes to page building even as the first block.
    // A positive before-skip makes jsclasses' \@startsection insert
    // \null followed by \vspace*{-\baselineskip}. The display's depth
    // only affects the step to this zero-height box. The heading starts
    // a fresh baseline, even when the formula extends below the line.
    fn display_heading_pitch(&self, p: &Paragraph, depth: u64, pitch: u64) -> Option<u64> {
        let role = p.composition.role;
        if self.xe != 0
            || !(matches!(role, Section | Subsection | SmallSection)
                || !self.columns && role == Body && p.composition.runin)
        {
            return None;
        }
        let positive = p
            .composition
            .heading_style
            .map_or(!self.columns || role == Section, |s| s.above > 0);
        if !positive {
            return None;
        }
        let body = mp(self.leading);
        Some(pitch + (depth + mp(self.line_skip())).saturating_sub(body))
    }

    fn heading_flex(&self, p: &Paragraph) -> (f32, f32) {
        if let Some(style) = p.composition.heading_style {
            let ex = 0.000430556 * self.em;
            (f32::from(style.stretch) * ex, f32::from(style.shrink) * ex)
        } else {
            // The jsclasses Cdp strut has depth .12zw.
            (0.06 * self.zw, 0.024 * self.zw)
        }
    }

    pub(in super::super) fn paginate(
        &self,
        rows: &mut [Row],
        ps: &[Paragraph],
        shaped: &[Shaped],
        height: NonZeroU32,
        penalties: super::super::book::ParagraphPenalties,
        goals: &super::super::cuts::Goals,
    ) -> Result<Vec<Region>, Error> {
        let capacity = u64::from(height.get());
        self.pairs(rows, ps, shaped, capacity)?;
        let paginate = |rows: &mut [Row]| self.pages(rows, ps, shaped, capacity, penalties, goals);
        if self.can_float() && ps.iter().any(|p| p.composition.float_top.is_some()) {
            return self.place_floats(rows, ps, capacity, goals, paginate);
        }
        paginate(rows)
    }

    // Fixed lesson sheets normally have emergency space between lines.
    // For an author-forced break, try the actual TeX display glue first.
    // Inspect only the selected sheet, and only when it needs compression.
    fn lesson_display_shrink(
        &self,
        rows: &[Row],
        ps: &[Paragraph],
        shaped: &[Shaped],
        gaps: &mut [u64],
    ) -> (u64, u64) {
        let mut trailing = (0., 0.);
        for (i, row) in rows.iter().enumerate() {
            let p = &ps[row.paragraph];
            let b = &p.composition;
            let mut amount = if row.replaces_below_display || b.ams_row {
                0.
            } else {
                trailing.1
            };
            trailing = (0., 0.);
            if b.role == Display {
                let short = row.short_display;
                let (above, after) = self.display_skips(p, short);
                let (_, normal) = self.display_elasticity(p, false);
                if !b.ams_row && i > 0 && !short {
                    amount += normal.min(above);
                }
                if detached_tag(row, ps, shaped) <= 0. {
                    // An explicit short skip is a fixed length. The
                    // class default has its own minus 4pt component.
                    let below = if !short || matches!(b.size, 8 | 9) {
                        normal
                    } else if (after - 0.9 * self.em).abs() <= 1e-4 {
                        0.4 * self.em
                    } else {
                        0.
                    }
                    .min(after);
                    trailing = (after, below);
                }
            }
            let room = i.checked_sub(1).map(|k| &rows[k]).map_or(0, |prev| {
                (row.baseline - prev.baseline).saturating_sub(prev.down + row.up)
            });
            gaps[i] = mp(amount).min(room);
        }
        (mp(trailing.0), mp(trailing.1))
    }

    fn pages(
        &self,
        rows: &mut [Row],
        ps: &[Paragraph],
        shaped: &[Shaped],
        capacity: u64,
        penalties: super::super::book::ParagraphPenalties,
        goals: &super::super::cuts::Goals,
    ) -> Result<Vec<Region>, Error> {
        let em = self.em;
        let mut breaks = self.chain(rows, ps, shaped, capacity, true)?;
        let costs = |i: usize| {
            let block = &ps[i].composition;
            // article.cls and jsclasses set both registers to
            // 4000 inside thebibliography. A two-line entry pays both.
            // Keep stricter document-level prohibitions in force.
            if (block.js_text || self.xe > 0) && block.bib_label.is_some() {
                super::super::book::ParagraphPenalties {
                    club: penalties.club.max(4_000),
                    widow: penalties.widow.max(4_000),
                    ..penalties
                }
            } else {
                penalties
            }
        };
        super::super::cuts::paragraph_costs(rows, costs, |i| {
            let next = &ps[i].composition;
            next.role == Display && !next.new_par && !next.starts_page()
        });
        if self.columns {
            return self.column_regions(rows, ps, capacity);
        }
        #[cfg(feature = "layout-trace")]
        if layout_trace::japanese() {
            layout_trace::record_js(
                serde_json::json!({"kind": "page-search", "method": "jsclasses"}),
            );
        }
        breaks.push(rows.len());
        let mut start = 0;
        let mut lines = Vec::new();
        let mut display_gaps = Vec::new();
        for stop in breaks {
            while start < stop {
                let a = &rows[start];
                let first = self.top_line(a, ps, &rows[stop - 1]);
                let pending_depth = |r: &Row| {
                    // amsmath ends an alignment row with a penalty
                    // and zero glue. The glue has already committed
                    // the final box's depth at the postdisplay break.
                    // A one-row align has only the first-row marker.
                    // mathpar uses a boxed display without this final glue.
                    let b = &ps[r.paragraph].composition;
                    if self.xe == 0 && !self.custom && (b.ams_row || b.ams_first && !b.mathpar) {
                        return 0;
                    }
                    r.table
                        .as_deref()
                        .filter(|t| t.long)
                        .map_or(r.down, |t| t.trailing_depth)
                        .min(mp(self.top_skip) / 2)
                };
                let used = |end: usize| {
                    let r = &rows[end - 1];
                    let b = &ps[r.paragraph].composition;
                    let below = if (b.float_here || self.can_float())
                        && b.float_end
                        && (end == stop || rows[end].paragraph != r.paragraph)
                    {
                        // The last line's depth and \belowcaptionskip are
                        // inside the box. Only \intextsep can be discarded.
                        r.down + self.caption_skip(b.role)
                    } else {
                        r.down - pending_depth(r)
                    };
                    first
                        + (r.baseline - a.baseline)
                        + below
                        + super::super::cuts::insertion(rows, start, r)
                };
                // Prefer the author's explicit break. When it misses by a
                // small amount, shrink inter-block glue before considering
                // another sheet. Never scale glyphs or overlap two boxes.
                let mut last = start;
                let mut same_page_fallback = None;
                let mut elastic = 0;
                let mut stretch = 0;
                let mut best = i32::MAX;
                let mut break_depth = 0;
                let mut tail_shrink = 0;
                let mut named_skip = None;
                let mut spare = Vec::new();
                let mut auto_float = false;
                // Only the first footnote on the page contributes the
                // insertion skip (16pt plus 5pt minus 2pt in jsclasses).
                let has_notes =
                    |end: usize| self.xe == 0 && rows[end - 1].note_rule.0 as usize > start;
                let foot_shrink = mp(0.2 * em);
                for end in start + 1..=stop {
                    let capacity = goals.sheet(capacity, start, end).0;
                    let at = end - 1;
                    let mut skip = 0;
                    let mut packing_shrink = 0;
                    if at == start && a.glyphs.start == 0 && self.xe == 0 && !self.custom {
                        let p = &ps[a.paragraph];
                        let b = &p.composition;
                        let heading = matches!(b.role, Section | Subsection | SmallSection);
                        let follows_heading = b.heading_style.is_some()
                            && !b.new_page
                            && a.paragraph > 0
                            && matches!(
                                ps[a.paragraph - 1].composition.role,
                                Section | Subsection | SmallSection
                            );
                        if (heading && !follows_heading) || b.role == Body && b.runin {
                            let (plus, minus) = self.heading_flex(p);
                            stretch += mp(plus);
                            skip = mp(minus).min(first.saturating_sub(a.up));
                        } else if b.role == Display && !b.ams_row && (a.paragraph == 0 || b.new_par)
                        {
                            let (plus, minus) = self.display_elasticity(p, !b.ams_first);
                            stretch += mp(plus);
                            skip = mp(minus);
                        }
                    }
                    if at > start {
                        let r = &rows[at];
                        let prev = &rows[at - 1];
                        let a = ps[r.paragraph].composition.role;
                        let b = ps[prev.paragraph].composition.role;
                        let extent = prev.down + r.up + mp(0.07 * em);
                        // Only custom fixed-page notes deliberately squeeze a page.
                        // Ordinary jsclasses paragraphs have zero parskip shrink.
                        if self.xe > 0 && prev.paragraph != r.paragraph {
                            let next = &ps[r.paragraph].composition;
                            let between_refs = next.bib_label.is_some()
                                && ps[prev.paragraph].composition.bib_label.is_some();
                            // article.cls adds 0pt plus 1pt to a new
                            // paragraph. The stretch affects TeX's page
                            // costs even on ragged-bottom pages. A display
                            // and the continuation of its sentence share
                            // one paragraph, as do rows of an alignment.
                            if next.class_parskip
                                && next.sequence.is_none()
                                && !between_refs
                                && match a {
                                    Body => {
                                        b != Display
                                            || next.new_par
                                            || next.after_statement
                                            || next.proof.is_some()
                                            || next.after_proof.is_some()
                                    }
                                    Statement | Section | Subsection | SmallSection => true,
                                    Display => next.new_par && !next.ams_row,
                                    _ => false,
                                }
                            {
                                stretch += mp(PT);
                            }
                            let (plus, minus) = if a == Display || b == Display {
                                let (grow, shrink) =
                                    if b == Display && !(a == Display && next.ams_row) {
                                        self.article_display_flex(at - 1, false, rows, ps, shaped)
                                    } else {
                                        (0., 0.)
                                    };
                                let (add, remove) = if a == Display {
                                    self.article_display_flex(at, true, rows, ps, shaped)
                                } else {
                                    (0., 0.)
                                };
                                (grow + add, shrink + remove)
                            } else if between_refs {
                                ArticleList::new(self.xe, next.size, 0)
                                    .inner_flex(next.bib_sep.is_none())
                            } else if next.contents.is_some()
                                || matches!(b, Section | Subsection | SmallSection)
                            {
                                // \@nobreak suppresses the next heading's
                                // preskip, including a run-in \paragraph.
                                (self.article_heading_gap(b, next).1, 0.)
                            } else if next.runin || matches!(a, Section | Subsection | SmallSection)
                            {
                                (self.article_ex(), 0.2 * self.article_ex())
                            } else if next.proof.is_some() || next.after_proof.is_some() {
                                self.proof_flex()
                            } else if let Some(seq) = next.sequence {
                                ArticleList::new(self.xe, next.size, seq.depth).flex(
                                    seq.group,
                                    seq.first,
                                    next.item.is_some(),
                                )
                            } else if let prior = &ps[prev.paragraph].composition
                                && let Some(seq) = prior.sequence
                                && seq.closing_skip()
                            {
                                ArticleList::new(self.xe, prior.size, seq.depth)
                                    .flex(seq.group, true, false)
                            } else if matches!(a, Entry | Statement | Center | Node)
                                || matches!(b, Entry | Center | Node)
                                || next.after_statement
                            {
                                let (grow, shrink) = match self.xe {
                                    10 => (2., 4.),
                                    11 => (3., 5.),
                                    _ => (4., 6.),
                                };
                                let gap = if a == Statement {
                                    next.theorem_before
                                } else {
                                    next.theorem_after
                                };
                                let ratio = match gap {
                                    Some(super::TheoremGap::MilliEm(_)) => 0.,
                                    Some(super::TheoremGap::HalfTopSep) => 0.5,
                                    None => 1.,
                                };
                                (ratio * grow * PT, ratio * shrink * PT)
                            } else {
                                (0., 0.)
                            };
                            // \@maketitle closes a center in vertical mode.
                            // Its \topsep + \partopsep precedes the fixed
                            // 1.5em skip and can shrink independently of
                            // any heading or list that follows the title.
                            let (plus, minus) = if matches!(b, Title | Subtitle | Author | Date)
                                && !matches!(a, Title | Subtitle | Author | Date)
                            {
                                let (grow, shrink) = match self.xe {
                                    11 => (4., 6.),
                                    12 => (6., 8.),
                                    _ => (3., 5.),
                                };
                                (plus + grow * PT, minus + shrink * PT)
                            } else {
                                (plus, minus)
                            };
                            if !r.table.as_ref().is_some_and(|t| t.continuation) {
                                skip = (r.baseline - prev.baseline)
                                    .saturating_sub(prev.down + r.up)
                                    .min(mp(minus));
                                stretch += mp(plus);
                            }
                        } else if self.custom
                            && !matches!(a, Rule | Unit | Headline | Part | Chapter)
                            && b != Rule
                            && b != Unit
                        {
                            let distance = r.baseline - prev.baseline;
                            let limit = if prev.paragraph == r.paragraph {
                                mp(0.12 * em)
                            } else {
                                mp(0.45 * em)
                            };
                            skip = distance.saturating_sub(extent).min(limit);
                        } else if prev.paragraph != r.paragraph && !self.custom && self.xe == 0 {
                            // Non-zero shrink components of the natural
                            // display and list skips (jsclasses.dtx).
                            // The default topsep is fixed in jsclasses.
                            // A short display has no shrink above it. Only
                            // its below skip can pay for a tighter page.
                            let pitch =
                                u64::from(ps[r.paragraph].line_pitch.map_or(1, NonZeroU32::get));
                            let tag = mp(detached_tag(prev, ps, shaped));
                            let heading = if b == Display {
                                self.display_heading_pitch(
                                    &ps[r.paragraph],
                                    prev.down.saturating_sub(tag),
                                    pitch,
                                )
                            } else {
                                None
                            };
                            let fixed = if let Some(fixed) = heading {
                                fixed + tag
                            } else if a == Rule && b == Display {
                                prev.down + r.up
                            } else {
                                (pitch + tag).max(prev.down + r.up + mp(0.1 * em))
                            };
                            let space = (r.baseline - prev.baseline).saturating_sub(fixed);
                            let (plus, minus) = if let Some(line) =
                                ps[r.paragraph].composition.contents
                            {
                                // The primary entries use one jsc@mpt, the
                                // dotted lines use a fifth of that amount.
                                (if line.primary { 0.1 * em } else { 0.02 * em }, 0.)
                            } else if a == Display && ps[r.paragraph].composition.ams_row {
                                // Inter-row jot in one align is fixed. Only the outer
                                // display skips can stretch or shrink with the page.
                                (0., 0.)
                            } else if a == Display || b == Display {
                                // A second consecutive display starts
                                // with a short skip. Keep its stretch as
                                // well as the full below skip of the first.
                                // The empty line before a fresh display
                                // is not shrinkable space. Treat its
                                // zero above skip independently of the
                                // space occupied by the line itself.
                                let next = &ps[r.paragraph];
                                let (above, shrink) = if a == Display {
                                    self.display_elasticity(next, r.short_display)
                                } else {
                                    (0., 0.)
                                };
                                let (below, reduce) = if b == Display
                                    && !r.replaces_below_display
                                    && detached_tag(prev, ps, shaped) <= 0.
                                {
                                    self.display_elasticity(&ps[prev.paragraph], false)
                                } else {
                                    (0., 0.)
                                };
                                // The empty box separates the below-display
                                // glue from the heading's own before-skip.
                                let (plus, minus) = if heading.is_some() {
                                    self.heading_flex(next)
                                } else {
                                    (0., 0.)
                                };
                                (above + below + plus, shrink + reduce + minus)
                            } else if matches!(b, Section | Subsection | SmallSection) {
                                // \@nobreak suppresses the before-skip of
                                // an immediately following heading. The
                                // preceding after-skip is fixed for local
                                // styles, and zero for \subsubsection.
                                if b == SmallSection
                                    || ps[prev.paragraph].composition.heading_style.is_some()
                                {
                                    (0., 0.)
                                } else {
                                    (0.036 * self.zw, 0.)
                                }
                            } else if matches!(a, Section | Subsection | SmallSection) {
                                // The terminating proof skip is before
                                // the heading's null box. Both can stretch.
                                let proof = ps[r.paragraph].composition.after_proof.unwrap_or(0)
                                    as f32
                                    / 1000.;
                                let (plus, minus) = self.heading_flex(&ps[r.paragraph]);
                                (plus + proof, minus)
                            } else if ps[r.paragraph].composition.runin
                                && r.paragraph != prev.paragraph
                                && !self.columns
                            {
                                // The run-in skip has +0.5 Cdp and -0.2 Cdp.
                                let proof = ps[r.paragraph].composition.after_proof.unwrap_or(0);
                                (0.06 * self.zw + proof as f32 / 1000., 0.024 * self.zw)
                            } else if let Some(skip) = ps[r.paragraph]
                                .composition
                                .proof
                                .or(ps[r.paragraph].composition.after_proof)
                            {
                                // addvspace cancels the smaller skip, including its
                                // stretch. A theorem's fixed topsep usually wins.
                                let c = &ps[r.paragraph].composition;
                                if (c.after_statement || a == Statement && c.proof.is_none())
                                    && skip as u64 <= mp(c.theorem_skip(self.em, self.cv * 0.5))
                                {
                                    (0., 0.)
                                } else {
                                    (skip as f32 / 1000., 0.)
                                }
                            } else {
                                (0., 0.)
                            };
                            // \LTpre and \LTpost are each 12pt plus 4pt
                            // minus 4pt. Count the boundary only once,
                            // regardless of the number of cells in a row.
                            let table = if r.table.as_ref().is_some_and(|t| t.continuation) {
                                0.
                            } else if a == LongCaption
                                || b != LongCaption
                                    && r.table.as_ref().is_some_and(|t| t.long && t.first)
                                || prev.table.as_ref().is_some_and(|t| t.long && t.last)
                            {
                                self.table_skip / 3.
                            } else {
                                0.
                            };
                            stretch += mp(plus + table);
                            skip = space.min(mp(minus + table));
                        }
                        if prev.paragraph != r.paragraph
                            && !r.table.as_ref().is_some_and(|t| t.continuation)
                            && ps[r.paragraph].composition.skip_flex != 0
                        {
                            let available = (r.baseline - prev.baseline).saturating_sub(extent);
                            let extra = u64::from(ps[r.paragraph].composition.skip_flex);
                            stretch += extra;
                            skip = (skip + extra).min(available);
                        }
                        if self.xe == 0
                            && !self.custom
                            && prev.paragraph != r.paragraph
                            && !r.table.as_ref().is_some_and(|t| t.continuation)
                        {
                            let before = &ps[prev.paragraph].composition;
                            let after = &ps[r.paragraph].composition;
                            // \intextsep is 12pt plus/minus 2pt. listings
                            // uses \medskipamount outside the code itself.
                            // LaTeX subtracts the natural height of a top
                            // float from the column goal. Only after the
                            // break has been selected does \@cflt attach
                            // its box and flexible \textfloatsep.
                            let from_top = super::floats::resumes(&rows[..at], ps);
                            let float = if from_top {
                                // chain() replaces the entire gap, including
                                // the leading skip of an adjacent in-text float.
                                0
                            } else {
                                usize::from(after.float_start && !r.top_float)
                                    + usize::from(before.float_end)
                            };
                            // Each side contributes its own skip. A listing
                            // inside a minipage has already been boxed, but a
                            // listing outside it can still stretch and shrink.
                            let prior_box =
                                prev.table.as_ref().is_some_and(|t| t.parallel.is_some());
                            let next_box = r.table.as_ref().is_some_and(|t| t.parallel.is_some());
                            let ending = !prior_box
                                && before.listing_line.is_some()
                                && (next_box || after.listing_line != Some(false));
                            let opening = !next_box
                                && (after.listing_title.is_some()
                                    || after.listing_line == Some(true)
                                        && (prior_box || before.listing_title.is_none()));
                            // The class uses smallskipamount both above
                            // and below the listing title. caption.sty
                            // keeps only one flexible gap above the code.
                            let caption = opening && after.listing_title.is_some()
                                || !prior_box
                                    && !next_box
                                    && before.listing_title == Some(true)
                                    && after.listing_line == Some(true);
                            let listing = usize::from(ending) * 2
                                + usize::from(opening) * 2
                                + usize::from(caption);
                            let extra =
                                mp(float as f32 * self.table_skip / 6. + listing as f32 * PT);
                            if extra != 0 || from_top {
                                let available = (r.baseline - prev.baseline).saturating_sub(extent);
                                stretch += extra;
                                skip = (skip + extra).min(available);
                                if from_top {
                                    // Two top floats have \floatsep between them.
                                    let minus = if r.top_float { 0.2 } else { 0.4 };
                                    packing_shrink = mp(minus * em).min(available - skip);
                                }
                            }
                        }
                    }
                    spare.push(skip + packing_shrink);
                    elastic += skip;
                    if has_notes(end) && (at == start || !has_notes(at)) {
                        stretch += mp(0.5 * em);
                        elastic += foot_shrink;
                    }
                    // \LT@start checks that the head and at least one
                    // whole row fit, even if the preceding heading would
                    // normally keep the next line. It then clears
                    // \pageshrink while unboxing rows. \LT@output returns
                    // the final material to the page builder with its
                    // shrink intact for the paragraph or heading after it.
                    let in_table = rows[at].table.as_ref().is_some_and(|t| t.long);
                    #[cfg(feature = "layout-trace")]
                    if layout_trace::japanese() {
                        let bp = |n: u64| n as f64 / 1000.;
                        let r = &rows[at];
                        layout_trace::record_js(serde_json::json!({
                            "kind": "candidate", "page": lines.len() + 1, "first": start, "end": end,
                            "paragraph": r.paragraph, "role": format!("{:?}", ps[r.paragraph].composition.role),
                            "start": r.glyphs.start, "stop": r.glyphs.end,
                            "up": bp(r.up), "down": bp(r.down), "baseline": bp(first + r.baseline - a.baseline),
                            "total": bp(used(end)), "goal": bp(capacity), "stretch": bp(stretch),
                            "shrink": bp(elastic), "minus": bp(skip),
                            "locked": end < stop && rows[end].locked,
                        }));
                    }
                    // \@addtocurcol tests the natural page height plus
                    // the box and one \intextsep, strictly before any
                    // glue shrinks. A deferred [ht] box can then let
                    // the following text finish this page.
                    let block = &ps[rows[at].paragraph].composition;
                    if block.float_start
                        && (at == start || rows[at - 1].paragraph != rows[at].paragraph)
                    {
                        auto_float = self.can_float()
                            && at > start
                            && !rows[at].locked
                            && block.float_top == Some(super::TopPlacement::IfNeeded);
                    }
                    if auto_float
                        && block.float_end
                        && (end == stop || rows[end].paragraph != rows[at].paragraph)
                    {
                        auto_float = false;
                        if last > start && used(end) >= capacity {
                            break;
                        }
                    }
                    if used(end) > capacity + if in_table { 0 } else { elastic } {
                        break;
                    }
                    if end == stop {
                        // A named skip before \newpage contributes the last
                        // box's depth and its own glue before the forced
                        // penalty. If this would overflow, the ordinary
                        // breakpoint before that glue is still available.
                        let trailing = rows
                            .get(end)
                            .and_then(|r| ps[r.paragraph].composition.before_break)
                            .filter(|_| self.xe == 0 && !self.custom);
                        if let Some((gap, shrink)) = trailing {
                            let extra = pending_depth(&rows[at]) + u64::from(gap);
                            if used(end) + extra <= capacity + elastic + u64::from(shrink) {
                                last = end;
                                break_depth = extra;
                                tail_shrink = u64::from(shrink);
                                break;
                            }
                            if last > start
                                && page_cost(used(end), capacity, stretch, elastic, 0) > best
                            {
                                break;
                            }
                        }
                        last = end;
                        // \newpage, including the final \clearpage, inserts
                        // \vfil after the line depth has entered the total.
                        // The depth of a float is already in used(end).
                        break_depth = if self.xe == 0
                            && !self.custom
                            && !block.float_end
                            && (end == rows.len() || ps[rows[end].paragraph].composition.new_page)
                            && used(end) + pending_depth(&rows[at]) <= capacity + elastic
                        {
                            pending_depth(&rows[at])
                        } else {
                            0
                        };
                        break;
                    }
                    // Test the remaining height before adding the next
                    // heading or listing. A request on a fresh sheet never
                    // creates an empty page, even if it exceeds the sheet.
                    let request = self.reservation(&rows[at], &rows[end], ps);
                    if request != 0 {
                        // needspace inserts vertical glue before comparing
                        // with the goal. That moves the preceding box's
                        // pending depth into the page total, even for a
                        // centred minipage. Fixed floats include it already.
                        let here = &ps[rows[at].paragraph].composition;
                        let mut total = used(end);
                        if !(here.float_here || self.can_float() && here.float_end) {
                            total += pending_depth(&rows[at]);
                        }
                        if let Some(style) = here.heading_style {
                            total += mp(f32::from(style.below) * 0.000430556 * em);
                        }
                        let exact = ps[rows[end].paragraph].composition.exact_lines;
                        // An exact reservation compares with the page goal.
                        // An elastic reservation can also use the shrink
                        // available in preceding inter-paragraph glue.
                        if total + request > capacity + if exact { 0 } else { elastic } {
                            last = end;
                            break_depth = 0;
                            break;
                        }
                        // \needspace temporarily adds the requested
                        // stretch at its -100 penalty, then cancels it
                        // immediately. Even when all the requested lines
                        // fit, this break may beat an underfull page later
                        // in the same paragraph. It is legal immediately
                        // after another heading. \Needspace uses a direct
                        // comparison and contributes no such stretch.
                        if !exact && !(self.xe == 0 && self.custom) {
                            let cost = page_cost(
                                total,
                                capacity,
                                stretch.saturating_add(request),
                                elastic,
                                -100,
                            );
                            if cost < 100000 && cost <= best {
                                last = end;
                                best = cost;
                                break_depth = 0;
                            }
                        }
                    }
                    if self.xe == 0
                        && !self.custom
                        && let Some(t) = rows[end].table.as_ref().filter(|t| t.opening_height > 0)
                        && ps[rows[at].paragraph].composition.role != LongCaption
                    {
                        let top = (first
                            + (rows[end].baseline - a.baseline)
                            + super::super::cuts::insertion(rows, start, &rows[end]))
                        .saturating_sub(rows[end].up);
                        if top + t.opening_height > capacity {
                            if top < capacity {
                                last = end;
                                break_depth = 0;
                            } else {
                                // A zero penalty before \LTpre is another
                                // candidate, after the heading's afterskip.
                                let total = top.saturating_sub(mp(self.table_skip));
                                let cost = page_cost(total, capacity, stretch, elastic, 0);
                                if last == start || cost <= best {
                                    last = end;
                                    break_depth = total.saturating_sub(used(end)).min(elastic);
                                }
                            }
                            break;
                        }
                    }
                    // amsmath inserts \interdisplaylinepenalty between
                    // rows of the same align. An earlier legal break wins,
                    // however tight the preceding page becomes. Preserve
                    // the last fitting row for an oversized alignment on
                    // an otherwise empty sheet.
                    if self.xe == 0
                        && !self.custom
                        && ps[rows[end].paragraph].composition.ams_row
                        && ps[rows[at].paragraph].composition.role == Display
                    {
                        if best == i32::MAX {
                            last = end;
                        }
                        continue;
                    }
                    if rows[end].locked {
                        // A full-page tabular may fit only without the
                        // heading that asks to stay with it. Keep this
                        // cut as a last resort, never as a scored break.
                        if last == start && rows[end].table.as_ref().is_some_and(|t| t.height > 0) {
                            last = end;
                        }
                        continue;
                    }
                    if self.xe == 0
                        && !self.custom
                        && at > start
                        && rows[at].paragraph == rows[end].paragraph
                        && rows[at].paragraph != rows[at - 1].paragraph
                        && (ps[rows[at].paragraph].composition.runin
                            || matches!(
                                ps[rows[at - 1].paragraph].composition.role,
                                Section | Subsection | SmallSection
                            ))
                    {
                        // Both \@afterheading and the run-in branch of
                        // \@xsect set \clubpenalty to 10000. Do not leave
                        // one line of the new paragraph behind.
                        continue;
                    }
                    // Protect wrapped lines as well as paragraph boundaries.
                    // On an oversized group retain the last legal cut, but
                    // always prefer a break outside the group.
                    let next = &ps[rows[end].paragraph].composition;
                    if block.same_page_as(next) {
                        if rows[at].paragraph != rows[end].paragraph
                            || rows[end].page_penalty < 10_000
                        {
                            same_page_fallback = Some(end);
                        }
                        continue;
                    }
                    if self.xe == 0 && self.custom {
                        if used(end) <= capacity {
                            last = end;
                        }
                        continue;
                    }
                    // TeX minimises cubic badness plus a break penalty.
                    // A later break requiring a whole page of compressed
                    // glue should lose to a nearby natural one.
                    let penalty = if next.runin && rows[at].paragraph != rows[end].paragraph {
                        -300
                    } else if rows[at].paragraph == rows[end].paragraph {
                        rows[end].page_penalty
                    } else if next.contents.is_some_and(|line| line.primary) {
                        if self.xe == 0 && self.part_page {
                            -301
                        } else {
                            -300
                        }
                    } else if self.xe == 0
                        && ps[rows[at].paragraph]
                            .composition
                            .contents
                            .is_some_and(|line| line.chapter)
                    {
                        // jsbook's \@highpenalty discourages a break
                        // immediately after the chapter title.
                        301
                    } else if matches!(next.role, Section | Subsection | SmallSection) {
                        -300
                    } else if matches!(next.role, Statement | Entry | Node)
                        || next.after_statement
                        || next.after_proof.is_some()
                        || (next.js_text || self.xe > 0)
                            && next.bib_label.is_some()
                            && block.bib_label.is_some()
                    {
                        -51
                    } else {
                        0
                    };
                    if penalty >= 10_000 {
                        continue;
                    }
                    // A named skip before a heading or an amsthm trivlist
                    // offers an unpenalised break. Only the subsequent
                    // penalty includes the previous line's depth and the
                    // flexible skip in the page total.
                    let (gap, flex) = if self.xe == 0
                        && !self.custom
                        && (penalty == -300 || penalty == -51 && next.role == Statement)
                        && next.skip_flex != 0
                        && next.gap > 0
                        && rows[at].paragraph != rows[end].paragraph
                    {
                        let gap = next.gap as u64;
                        (gap, u64::from(next.skip_flex).min(gap))
                    } else {
                        (0, 0)
                    };
                    let mut cost = page_cost(
                        used(end),
                        capacity,
                        stretch,
                        elastic,
                        if gap > 0 { 0 } else { penalty },
                    );
                    let mut depth = 0;
                    if gap > 0 {
                        let extra = pending_depth(&rows[at]) + gap;
                        let after = page_cost(
                            used(end) + extra,
                            capacity,
                            stretch + flex,
                            elastic + flex,
                            penalty,
                        );
                        if after <= cost && used(end) + extra <= capacity + elastic + flex {
                            cost = after;
                            depth = extra;
                        }
                    } else if penalty == -300
                        && rows[at].table.as_ref().is_some_and(|t| t.long && t.last)
                    {
                        // The zero penalty at the end of the table
                        // precedes LTpost. At the following heading's
                        // penalty the glue is cancelled, but the depth
                        // of the last alignment row is in the total.
                        let row = page_cost(used(end), capacity, stretch, elastic, 0);
                        let extra = pending_depth(&rows[at]);
                        cost = page_cost(used(end) + extra, capacity, stretch, elastic, penalty);
                        if row < cost {
                            cost = row;
                        } else {
                            depth = extra;
                        }
                    }
                    if self.xe == 0
                        && next.labelled_statement
                        && rows[end].paragraph != rows[at].paragraph
                        && !matches!(
                            ps[rows[at].paragraph].composition.role,
                            Section | Subsection | SmallSection | Display
                        )
                    {
                        // In a labelled trivlist the label's write node lies
                        // after the fixed topsep. The following glue offers a
                        // second legal breakpoint, after the previous depth
                        // has entered the page total. Without it the first
                        // line of a theorem can steal a line on this page.
                        let extra = pending_depth(&rows[at]) + gap + mp(0.5 * self.cv);
                        let after = page_cost(
                            used(end) + extra,
                            capacity,
                            stretch + flex,
                            elastic + flex,
                            0,
                        );
                        if after <= cost {
                            // Pack the page at the same breakpoint we
                            // priced. The fixed skip can force earlier
                            // display glue to shrink on this page.
                            depth = extra;
                            cost = after;
                        }
                    }
                    #[cfg(feature = "layout-trace")]
                    if layout_trace::japanese() {
                        layout_trace::record_js(serde_json::json!({
                            "kind": "cost", "page": lines.len() + 1, "end": end,
                            "penalty": penalty, "cost": cost,
                        }));
                    }
                    if cost <= best {
                        last = end;
                        best = cost;
                        break_depth = depth;
                        if flex > 0 && depth > 0 {
                            named_skip = Some((end, flex));
                        }
                    }
                }
                if last == start {
                    last = same_page_fallback.ok_or(typeset::Error::NoPagination)?;
                }
                let (capacity, compact) = goals.sheet(capacity, start, last);
                if self.xe == 0
                    && self.custom
                    && self.display_flex.is_some()
                    && !compact
                    && last == stop
                    && (last == rows.len() || ps[rows[last].paragraph].composition.new_page)
                    && !ps[rows[last - 1].paragraph].composition.float_end
                {
                    // TeX has added the final depth by the time \vfil
                    // is inserted. Keep the existing emergency fit when
                    // normal display skips alone cannot absorb the excess.
                    let depth = pending_depth(&rows[last - 1]);
                    let display_end = ps[rows[last - 1].paragraph].composition.role == Display;
                    let total = used(last);
                    if total + depth > capacity || display_end {
                        display_gaps.resize(last - start, 0);
                        let (gap, shrink) = self.lesson_display_shrink(
                            &rows[start..last],
                            ps,
                            shaped,
                            &mut display_gaps,
                        );
                        let available = display_gaps.iter().sum::<u64>()
                            + if has_notes(last) { foot_shrink } else { 0 };
                        // At \newpage the last display's depth and below
                        // skip have both been added. If they do not fit,
                        // the earlier postdisplay penalty is still a valid
                        // cut. It discards the skip and leaves depth pending.
                        let forced = total + depth + gap <= capacity + available + shrink;
                        if forced || display_end && total <= capacity + available {
                            spare[..last - start].copy_from_slice(&display_gaps);
                            if forced {
                                break_depth = depth + gap;
                                tail_shrink = shrink;
                            }
                        }
                    }
                }
                let need = if compact {
                    spare[..last - start].iter().sum()
                } else {
                    (used(last) + break_depth).saturating_sub(capacity)
                };
                if let Some((end, flex)) = named_skip
                    && last == end
                    && break_depth > 0
                {
                    tail_shrink = flex;
                }
                let insertion_shrink = tail_shrink + if has_notes(last) { foot_shrink } else { 0 };
                #[cfg(feature = "layout-trace")]
                if layout_trace::japanese() {
                    let elastic = spare[..last - start].iter().sum::<u64>() + insertion_shrink;
                    layout_trace::record_js(serde_json::json!({
                        "kind": "chosen", "page": lines.len() + 1, "first": start, "end": last,
                        "total": (used(last) + break_depth) as f64 / 1000.,
                        "shrink": elastic as f64 / 1000., "need": need as f64 / 1000.,
                        "ratio": if elastic == 0 { 0. } else { -(need as f64 / elastic as f64) },
                    }));
                }
                let mut first_fill = 0;
                let fills = (start..last)
                    .filter(|&i| {
                        ps[rows[i].paragraph].composition.fill_before
                            && (i == start || rows[i].paragraph != rows[i - 1].paragraph)
                    })
                    .count();
                if self.xe == 0
                    && self.can_float()
                    && start > 0
                    && last == stop
                    && fills == 0
                    && ps[a.paragraph].composition.float_start
                    && ps[a.paragraph].composition.float_top.is_some()
                    && ps[rows[last - 1].paragraph].composition.float_end
                    && rows
                        .get(last)
                        .is_some_and(|r| ps[r.paragraph].composition.clear_page)
                    && rows[start + 1..last].iter().all(|r| r.locked)
                {
                    // The single deferred box on a float-only page is
                    // centred by equal \@fptop and \@fpbot glue.
                    first_fill = capacity.saturating_sub(used(last)) / 2;
                } else if fills > 0 {
                    let end = &rows[last - 1];
                    let occupied = first
                        + (end.baseline - a.baseline)
                        + end.down
                        + ps[end.paragraph].composition.bottom_gap
                        + super::super::cuts::insertion(rows, start, end);
                    let rest = capacity.saturating_sub(occupied);
                    let mut n = 0u64;
                    if ps[rows[start].paragraph].composition.fill_before {
                        first_fill = rest / fills as u64;
                    }
                    let mut prior = None;
                    for r in &mut rows[start..last] {
                        if prior != Some(r.paragraph) && ps[r.paragraph].composition.fill_before {
                            n += 1;
                        }
                        prior = Some(r.paragraph);
                        r.baseline += rest * n / fills as u64;
                    }
                }
                let mut top_shrink = 0;
                if need > 0 {
                    // The note box stays at the bottom. Only the other
                    // gaps contribute to the shift of a body baseline.
                    let elastic = spare[..last - start].iter().sum::<u64>() + insertion_shrink;
                    if need > elastic {
                        return Err(typeset::Error::NoPagination.into());
                    }
                    // Row baselines are relative to the first one.
                    // Move the origin by its share only once.
                    let reduction = |sum: u64| {
                        (u128::from(need) * u128::from(sum) / u128::from(elastic)) as u64
                    };
                    top_shrink = reduction(spare[0]);
                    let mut sum = 0;
                    for (r, gap) in rows[start..last].iter_mut().zip(spare) {
                        sum += gap;
                        r.baseline -= reduction(sum) - top_shrink;
                    }
                }
                rows[start].up = first + first_fill - top_shrink;
                lines.push(Region {
                    end: last,
                    top: 0,
                    bottom: capacity,
                    right: false,
                    new_page: true,
                });
                start = last;
            }
        }
        Ok(lines)
    }
}
