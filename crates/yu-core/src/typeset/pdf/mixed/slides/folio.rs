//! Beamer's counter advances on a continued frame, but not on a pause.
//! Its value is unknown until every line and table has been measured.
use super::super::{Error, Page, Paragraph, Point, Settings, Shaper, japanese};
use super::{Flow, Frame, SlideFonts, tex};

#[derive(Clone, Copy, PartialEq)]
pub(in super::super) struct Counter {
    restart: bool,
    hidden: bool,
    extra: bool,
}

pub(super) fn assign(frames: &mut [Frame]) {
    if !frames.iter().any(|f| f.counter.is_some()) {
        return;
    }
    for group in frames.chunk_by_mut(|_, next| !next.counter.is_some_and(|v| v.restart)) {
        let mut n = 0;
        for f in &mut *group {
            f.number = n + 1;
            n += f.continuations.max(1);
        }
        for f in group {
            f.total = n;
        }
    }
}

impl Flow {
    pub(in super::super) fn folio(
        &self,
        canvas: &mut dyn Page,
        shapers: &[Shaper],
        index: usize,
        step: usize,
        s: &Settings,
    ) -> Result<(), Error> {
        let f = &self.frames[index];
        let Some(counter) = f.counter.filter(|v| !v.hidden) else {
            return Ok(());
        };
        let n = f.number + if f.continuations > 0 { step } else { 0 };
        let text = format!("{n} / {}", f.total);
        // Beamer's frame-number footline ends in a one-em kern and
        // 1.4 pt of glue below a strut with depth .3 of its baseline.
        let face = if counter.extra { 14 } else { 0 };
        let font = shapers.get(face).ok_or(Error::Font)?;
        let (mut glyphs, _) = font.label(&text)?;
        // The template uses \,/\, rather than two interword spaces.
        // CMSS8 has a wider fontdimen6 than the nominal font size.
        let quad = if counter.extra { 1.062515 } else { 1. };
        for g in &mut glyphs {
            if &text[g.text_range.clone()] == " " {
                g.x_advance = quad / 6.;
            }
        }
        let advance: f32 = glyphs.iter().map(|g| g.x_advance).sum();
        let (em, lead) = if s.size <= 10. { (5., 6.) } else { (6., 7.) };
        let unit = 72. / 72.27;
        let size = em * unit;
        let x = s.width - size * (quad + advance);
        let y = s.height - (lead * 0.3 + 1.4) * unit;
        canvas.text(Point::from_xy(x, y), &glyphs, face, &text, size, [0; 3]);
        Ok(())
    }
}

impl Paragraph {
    pub fn frame_counter(&mut self, restart: bool, hidden: bool, fonts: SlideFonts) {
        self.slide_counter = Some(Counter {
            restart,
            hidden,
            extra: fonts.extra,
        });
    }

    pub(in super::super) fn paint_continuation(
        &self,
        canvas: &mut dyn Page,
        shapers: &[Shaper],
        step: usize,
        at: Point,
        left: f32,
        edge: Point,
    ) -> Result<(), Error> {
        let Some(tex::Heading::Roman(face)) = self.slide_format.and_then(|s| s.heading) else {
            return Ok(());
        };
        let text = japanese::roman(step + 1).to_ascii_uppercase();
        let font = shapers.get(face).ok_or(Error::Font)?;
        let (glyphs, advance) = font.label(&text)?;
        let size = self.composition.quad;
        let start = at.x + size / 3.;
        let width = advance as f32 * size / font.face.units_per_em() as f32;
        let ink = self
            .colors
            .first()
            .filter(|c| c.0 == 0)
            .map_or([0; 3], |c| c.1);
        let origin = if start + width > edge.x {
            Point::from_xy(
                left,
                at.y + self
                    .line_pitch
                    .map_or(size * 1.25, |n| n.get() as f32 / 1000.),
            )
        } else {
            Point::from_xy(start, at.y)
        };
        canvas.text(origin, &glyphs, face, &text, size, ink);
        Ok(())
    }
}
