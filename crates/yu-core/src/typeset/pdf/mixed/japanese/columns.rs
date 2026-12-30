//! jsclasses uses a full-width box for the title, a pre-title abstract
//! and each chapter opening. Both columns on the same page then start
//! at the bottom of that box. Keep the natural baseline chain from
//! vertical.rs and reset topskip independently in each column.
use super::super::{columns::Region, cuts::insertion, typeset};
use super::{Error, PageStyle, Paragraph, Role, Row};

impl PageStyle {
    // An empty author tabular still advances a baseline, but only a
    // nonempty row contributes strut depth. With no date, the final
    // \vskip 1em and the center's \addvspace coalesce.
    fn column_title_end(&self, role: Role) -> Option<(f32, f32)> {
        use Role::*;
        if self.xe == 0 {
            return self.undated_title(role);
        }
        if !matches!(role, Title | Subtitle | Author) {
            return None;
        }
        let quad = self.article_quad();
        let pitch = self.article_pitch(Author);
        let center = self.article_center_skip().max(quad);
        Some(if role == Author {
            (center, 0.3 * pitch)
        } else {
            (center + 1.5 * quad + pitch, 0.)
        })
    }

    pub(super) fn column_regions(
        &self,
        rows: &mut [Row],
        ps: &[Paragraph],
        height: u64,
    ) -> Result<Vec<Region>, Error> {
        let mut regions = Vec::new();
        let mut top = 0;
        let mut right = false;
        let mut new_page = true;
        let mut start = 0;
        let para = |r: &Row| &ps[r.paragraph];
        while start < rows.len() {
            let first = &rows[start];
            let p = para(first);
            let span = p.full_width;
            if span || (p.composition.clear_page && first.glyphs.start == 0) {
                right = false;
                top = 0;
                new_page = true;
            }
            let mut stop = start + 1;
            let mut forced_stop = true;
            while let Some(row) = rows.get(stop) {
                let next = para(row);
                if span != next.full_width
                    || (next.composition.new_page && row.paragraph != rows[stop - 1].paragraph)
                {
                    break;
                }
                if !span && row.baseline - first.baseline > height {
                    // The row past the search window can still belong
                    // to the same paragraph or protected group.
                    forced_stop = false;
                    break;
                }
                stop += 1;
            }
            let up = self.top_line(first, ps, &rows[stop - 1]);
            let mut end = start;
            let mut bottom = 0;
            let mut same_page_fallback = None;
            for idx in start..stop {
                let r = &rows[idx];
                // A vbox includes the last depth. In the main vertical
                // list TeX holds it over, up to the class's maxdepth.
                let depth = if span
                    && idx + 1 == stop
                    && !self.cover
                    && let Some((_, depth)) = self.column_title_end(para(r).composition.role)
                {
                    (depth * 1000.).round() as u64
                } else if span {
                    r.down
                } else {
                    r.down.saturating_sub((self.top_skip * 500.) as u64)
                };
                let used =
                    top + up + (r.baseline - first.baseline) + depth + insertion(rows, start, r);
                if used > height {
                    break;
                }
                let boundary = idx + 1 == stop && forced_stop;
                if boundary || !rows[idx + 1].locked {
                    if !boundary
                        && para(r)
                            .composition
                            .same_page_as(&para(&rows[idx + 1]).composition)
                    {
                        same_page_fallback = Some((idx + 1, used));
                        continue;
                    }
                    end = idx + 1;
                    bottom = used;
                    if end < stop && !span && self.reservation(r, &rows[end], ps) > height - used {
                        break;
                    }
                }
            }
            if end == start {
                // A short remaining column below a tall title can be empty.
                if top > 0 && !span {
                    new_page = true;
                    right = false;
                    top = 0;
                    continue;
                }
                (end, bottom) = same_page_fallback.ok_or(typeset::Error::NoPagination)?;
            }
            rows[start].up = up;
            regions.push(Region {
                end,
                top,
                bottom: if span { bottom } else { height },
                right,
                new_page,
            });
            if span {
                let last = para(&rows[end - 1]);
                // \\@topnewpage subtracts dbltextfloatsep from the float
                // and the output routine restores it before both columns.
                let gap = match last.composition.role {
                    Role::Chapter => 3. * self.cv,
                    Role::Summary => 1.5 * self.em,
                    Role::Date if self.xe > 0 => {
                        self.article_center_skip() + 1.5 * self.article_quad()
                    }
                    Role::Title | Role::Subtitle | Role::Author if self.xe > 0 => {
                        1.5 * self.article_quad()
                    }
                    _ => 0.5 * self.cv + 1.5 * self.em,
                };
                let tail = if self.cover {
                    0.
                } else {
                    self.column_title_end(last.composition.role)
                        .map_or(0., |(gap, _)| gap)
                };
                top = bottom + ((gap + tail) * 1000.).round() as u64;
                new_page = false;
            } else {
                if right {
                    top = 0;
                }
                new_page = right;
                right = !right;
            }
            start = end;
        }
        Ok(regions)
    }
}
