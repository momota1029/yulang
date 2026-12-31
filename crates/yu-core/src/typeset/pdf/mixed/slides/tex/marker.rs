//! Beamer's rounded inner theme places a projected number inside a
//! two-ex PGF box. The box is aligned to the right of the label column,
//! not to the left of the following text. See beamerbaseauxtemplates.
use super::{Content, Paragraph, flow::Setting};
use crate::typeset::pdf::mixed::SlideBall;
use krilla::geom::Point;

const PT: f32 = 72. / 72.27;

#[derive(Clone, Copy, PartialEq)]
pub(super) enum Kind {
    Default,
    Explicit,
    Ball { number: bool, gray: bool },
}

impl Kind {
    pub(super) fn read(word: Option<&str>) -> Self {
        match word {
            Some("item-label") => Self::Explicit,
            Some(key @ ("number-ball" | "number-ball-gray" | "item-ball" | "item-ball-gray")) => {
                Self::Ball {
                    number: key.starts_with("number-"),
                    gray: key.ends_with("-gray"),
                }
            }
            _ => Self::Default,
        }
    }

    pub(super) fn projected(self) -> bool {
        matches!(self, Self::Ball { .. })
    }

    pub(super) fn validate(self, p: &Paragraph) -> Result<(), String> {
        let Self::Ball { number, .. } = self else {
            return Ok(());
        };
        // A marker replaces only text up to the first label glue.
        // Reject a malformed layout tag instead of hiding the body run.
        if let Some((name, _)) = p.text.split_once('\u{fffc}')
            && p.runs
                .iter()
                .any(|r| r.start == name.len() && matches!(r.content, Content::Glue(_)))
        {
            let label = name.trim_start();
            if (number && !label.is_empty() && label.bytes().all(|b| b.is_ascii_digit()))
                || (!number && label == "•")
            {
                return Ok(());
            }
        }
        Err("invalid projected Beamer list marker".into())
    }
}

impl Setting {
    // Center the shaped marker on the sphere. The word following the
    // glue starts on the same body grid, irrespective of digit count.
    pub(super) fn projected_gap(self, width: f32) -> f32 {
        let ex = self.quad() * PT * (4. / 9.);
        let half = if matches!(self.marker, Kind::Ball { number: true, .. }) {
            ex
        } else {
            0.53 * ex
        };
        (0.5 * self.list_quad() * PT + half - 0.5 * width).max(0.)
    }
}

impl Paragraph {
    /// Preserve the ordinary text run for the number. An itemize marker
    /// has no text: the projection itself supplies the visible bullet.
    pub(in crate::typeset::pdf::mixed) fn slide_ball(
        &self,
        start: usize,
        left: f32,
        right: f32,
        baseline: f32,
        size: f32,
    ) -> Option<SlideBall> {
        let flow = self.slide_format?.flow?;
        let Kind::Ball { number, gray } = flow.marker else {
            return None;
        };
        if start != self.text.len() - self.text.trim_start().len() {
            return None;
        }
        let scale = size / flow.projected_size();
        let ex = flow.quad() * scale * (4. / 9.);
        let (rise, unit) = if number {
            (0.65 * ex, 1.75 * ex)
        } else {
            (0.53 * ex + 0.2 * scale, ex)
        };
        Some(SlideBall {
            center: Point::from_xy((left + right) * 0.5, baseline - rise),
            unit,
            gray,
            digit: number.then_some(baseline - rise - 0.5 * scale + 0.5 * size * (59. / 90.)),
        })
    }
}
