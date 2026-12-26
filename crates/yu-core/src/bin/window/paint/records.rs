//! P and T come from std::mark::drawing. A sets the opacity of subsequent
//! records in this frame for std::window::present_overlay. A game object can
//! straddle the viewport edge, so paper layout's containment check does not
//! apply here. The GPUI canvas clips the commands to the viewport.
use super::{Images, Sprite};
use std::sync::Arc;

pub(super) enum Item {
    Sprite {
        image: Arc<Sprite>,
        transform: [f32; 6],
    },
    Opacity(f32),
    Path {
        width: f32,
        ink: u32,
        fill: Option<u32>,
        dash: Option<[f32; 2]>,
        segments: Vec<Segment>,
    },
    Text {
        anchor: [f32; 2],
        size: f32,
        ink: u32,
        align: f32,
        text: String,
    },
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub(super) enum Segment {
    Move([f32; 2]),
    Line([f32; 2]),
    Cubic([f32; 2], [f32; 2], [f32; 2]),
    Close,
}

pub(super) fn parse(
    record: &str,
    images: &Images,
    mut emit: impl FnMut(Item) -> Result<(), &'static str>,
) -> Result<(), &'static str> {
    let mut f = Fields(record);
    match f.word()? {
        "I" => {
            let id = f.word()?.parse().map_err(|_| "invalid sprite identifier")?;
            let image = images.get(id).ok_or("unknown sprite identifier")?;
            let transform = f.matrix()?;
            if !f.0.is_empty() {
                return Err("expected a sprite identifier and six matrix entries");
            }
            emit(Item::Sprite { image, transform })
        }
        "G" => {
            // Share the transform across a horizontal row of cells. The
            // translation is the first center, even for an empty first cell.
            let [a, b, c, d, x, y] = f.matrix()?;
            let stride = f.number()?;
            if stride <= 0. {
                return Err("expected positive tile width");
            }
            for (column, word) in f.0.split(' ').enumerate() {
                if word == "0" {
                    continue;
                }
                let id = word.parse().map_err(|_| "invalid tile identifier")?;
                let image = images.get(id).ok_or("unknown tile identifier")?;
                let offset = stride * column as f32;
                let (u, v) = (x + a * offset, y + b * offset);
                if u.abs() > i32::MAX as f32 || v.abs() > i32::MAX as f32 {
                    return Err("tile position out of range");
                }
                emit(Item::Sprite {
                    image,
                    transform: [a, b, c, d, u, v],
                })?;
            }
            Ok(())
        }
        "A" => {
            let opacity = f.number()?;
            if !f.0.is_empty() || !(0.0..=1.0).contains(&opacity) {
                return Err("expected an opacity in [0,1]");
            }
            emit(Item::Opacity(opacity))
        }
        "P" => emit(f.path()?),
        "T" => {
            let anchor = f.point()?;
            let size = f.number()?;
            let ink = f.color()?;
            let align = match f.word()? {
                "start" => 0.,
                "center" => 0.5,
                "end" => 1.,
                _ => return Err("invalid text alignment"),
            };
            if size <= 0. || f.0.is_empty() || f.0.chars().any(char::is_control) {
                return Err("expected a positive text size and one nonempty line");
            }
            emit(Item::Text {
                anchor,
                size,
                ink,
                align,
                text: f.0.to_owned(),
            })
        }
        _ => Err("expected a path (P), text (T), sprite (I), tile row (G) or opacity (A)"),
    }
}

struct Fields<'a>(&'a str);

impl<'a> Fields<'a> {
    fn matrix(&mut self) -> Result<[f32; 6], &'static str> {
        Ok([
            self.number()?,
            self.number()?,
            self.number()?,
            self.number()?,
            self.number()?,
            self.number()?,
        ])
    }

    fn path(&mut self) -> Result<Item, &'static str> {
        let width = self.number()?;
        let ink = self.color()?;
        let fill = if let Some(rest) = self.0.strip_prefix("-1 -1 -1 ") {
            self.0 = rest;
            None
        } else {
            Some(self.color()?)
        };
        if width < 0. || (width == 0. && fill.is_none()) {
            return Err("expected a stroke or fill");
        }
        let dash = match [self.number()?, self.number()?] {
            [0., 0.] => None,
            [a, b] if a > 0. && b > 0. && width > 0. => Some([a, b]),
            _ => return Err("invalid dash and gap"),
        };
        let mut segments = Vec::new();
        let mut start = [0., 0.];
        let mut current = None;
        let mut visible = false;
        let mut length = 0.;
        let distance = |[x, y]: [f32; 2], [u, v]: [f32; 2]| (x - u).abs() + (y - v).abs();
        while !self.0.is_empty() {
            let (segment, to, span) = match (self.word()?, current) {
                ("M", _) if current.is_none() || visible => {
                    start = self.point()?;
                    visible = false;
                    (Segment::Move(start), Some(start), 0.)
                }
                ("L", Some(p)) => {
                    let q = self.point()?;
                    (Segment::Line(q), Some(q), distance(p, q))
                }
                ("C", Some(p)) => {
                    let (a, b, q) = (self.point()?, self.point()?, self.point()?);
                    let span = distance(p, a) + distance(a, b) + distance(b, q);
                    (Segment::Cubic(a, b, q), Some(q), span)
                }
                ("Z", Some(p)) if visible => (Segment::Close, None, distance(p, start)),
                _ => return Err("invalid path segment"),
            };
            current = to;
            length += span;
            visible |= span > 0.;
            segments.push(segment);
        }
        if !visible {
            return Err("empty path");
        }
        // GPUI advances the dash position by repeated f32 addition. Bound the
        // number of steps using the control polygons so even tiny dashes make
        // progress and don't exhaust the tessellator's u16 vertex range.
        if let Some([a, b]) = dash
            && length / a.min(b) > 8192.
        {
            return Err("too many dashes");
        }
        Ok(Item::Path {
            width,
            ink,
            fill,
            dash,
            segments,
        })
    }

    fn word(&mut self) -> Result<&'a str, &'static str> {
        let (word, rest) = self.0.split_once(' ').unwrap_or((self.0, ""));
        self.0 = rest;
        if word.is_empty() {
            return Err("incomplete record");
        }
        Ok(word)
    }

    fn number(&mut self) -> Result<f32, &'static str> {
        let value = self.word()?.parse::<f32>().map_err(|_| "invalid number")?;
        if value.abs() <= i32::MAX as f32 {
            Ok(value)
        } else {
            Err("number out of range")
        }
    }

    fn point(&mut self) -> Result<[f32; 2], &'static str> {
        Ok([self.number()?, self.number()?])
    }

    fn color(&mut self) -> Result<u32, &'static str> {
        let mut channel = || self.word()?.parse::<u8>().map_err(|_| "invalid RGB color");
        Ok(u32::from_be_bytes([0, channel()?, channel()?, channel()?]))
    }
}
