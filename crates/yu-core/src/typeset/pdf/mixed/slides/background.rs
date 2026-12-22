//! Full-bleed layers use the final sheet width. A placed diagram has an
//! integer panel for text flow and cannot reach a fractional page edge.
use super::super::{Error, Page, Paragraph};
use std::{num::NonZeroU32, str::SplitAsciiWhitespace};

type Ink = [u8; 3];

#[derive(Clone, PartialEq)]
pub(in super::super) struct Stripe {
    height: u32,
    track: Ink,
    progress: Option<(u32, NonZeroU32, Ink)>,
}

fn rgb(fields: &mut SplitAsciiWhitespace<'_>) -> Result<Ink, &'static str> {
    let mut channel = || {
        fields
            .next()
            .and_then(|s| s.parse().ok())
            .ok_or("invalid slide colour")
    };
    Ok([channel()?, channel()?, channel()?])
}

impl Paragraph {
    /// RGB [top height-in-millipoints RGB [progress frame total RGB]].
    /// A frame and all its reveal steps share the same background.
    pub fn set_slide_background(&mut self, spec: &str) -> Result<(), &'static str> {
        let mut fields = spec.split_ascii_whitespace();
        let color = rgb(&mut fields)?;
        let stripe = match fields.next() {
            None => None,
            Some("top") => {
                let height = fields
                    .next()
                    .and_then(|s| s.parse().ok())
                    .filter(|n| (1..=72_000).contains(n))
                    .ok_or("invalid slide stripe height")?;
                let track = rgb(&mut fields)?;
                let progress = match fields.next() {
                    None => None,
                    Some("progress") => {
                        let frame = fields
                            .next()
                            .and_then(|s| s.parse::<u32>().ok())
                            .ok_or("invalid slide progress")?;
                        let total = fields
                            .next()
                            .and_then(|s| s.parse::<NonZeroU32>().ok())
                            .filter(|n| frame <= n.get())
                            .ok_or("invalid slide progress")?;
                        Some((frame, total, rgb(&mut fields)?))
                    }
                    _ => return Err("unexpected slide stripe field"),
                };
                if fields.next().is_some() {
                    return Err("unexpected slide progress field");
                }
                Some(Box::new(Stripe {
                    height,
                    track,
                    progress,
                }))
            }
            _ => return Err("unexpected slide colour field"),
        };
        self.slide_fill = Some(color);
        self.slide_stripe = stripe;
        Ok(())
    }

    pub(in super::super) fn paint_background(
        &self,
        canvas: &mut dyn Page,
        width: f32,
        height: f32,
    ) -> Result<(), Error> {
        for (w, h, ink) in self.slide_background(width, height) {
            canvas.rule(0., 0., w, h, ink)?;
        }
        Ok(())
    }

    /// Top-left rectangles, back to front. PDF and editable exports share
    /// the same checked strip height and fractional progress width.
    pub fn slide_background(
        &self,
        width: f32,
        height: f32,
    ) -> impl Iterator<Item = (f32, f32, [u8; 3])> {
        let sheet = self.slide_fill.map(|ink| (width, height, ink));
        let track = self
            .slide_stripe
            .as_ref()
            .map(|s| (width, (s.height as f32 / 1000.).min(height), s.track));
        let progress = self.slide_stripe.as_ref().and_then(|s| {
            let (frame, total, ink) = s.progress?;
            let fraction = f64::from(frame) / f64::from(total.get());
            (frame > 0).then_some((width * fraction as f32, track?.1, ink))
        });
        [sheet, track, progress].into_iter().flatten()
    }
}

#[test]
fn a_stripe_keeps_the_logical_frame_and_rejects_invalid_lengths_and_ratios() {
    let mut p = Paragraph::default();
    let spec = "14 27 42 top 1993 30 40 50 progress 1 3 0 128 255";
    p.set_slide_background(spec).unwrap();
    assert_eq!(p.slide_fill, Some([14, 27, 42]));
    let stripe = p.slide_stripe.as_deref().unwrap();
    assert_eq!(stripe.height, 1993);
    assert_eq!(
        stripe.progress,
        Some((1, NonZeroU32::new(3).unwrap(), [0, 128, 255]))
    );
    for bad in [
        spec.replace("1993", "0"),
        spec.replace("1993", "999999"),
        spec.replace("1 3", "4 3"),
        spec.replace("1 3", "0 0"),
        spec.replace("255", "256"),
        format!("{spec} 7"),
        "12 34 56 top 55 55".into(),
    ] {
        assert!(p.set_slide_background(&bad).is_err(), "{bad}");
        assert!(p.slide_stripe.is_some());
    }
    p.set_slide_background("10 11 12 top 1500 2 3 4").unwrap();
    assert!(p.slide_stripe.as_deref().unwrap().progress.is_none());
    p.set_slide_background("0 0 0").unwrap();
    assert!(p.slide_stripe.is_none());
}
