//! One drawing occupies a single display object. The record order is the
//! paint order. A TAB starts each item so label text never becomes path data.
mod label;
pub use label::PlacedLabel;
mod path;
mod qr;
pub use path::{Path, Segment};

pub struct Drawing<L> {
    pub w: f64,
    pub h: f64,
    /// The lower border of a padded QR code lies below the baseline.
    pub depth: f64,
    pub parts: Vec<Part<L>>,
    pub cost: usize,
}

pub enum Part<L> {
    Path(Path),
    Label(L),
}

pub type Ink = [u8; 3];

#[derive(Clone, Copy)]
pub enum Align {
    Start,
    Center,
    End,
}

pub struct Label<'a> {
    pub at: [f64; 2],
    /// Clockwise degrees about the alignment point in drawing space.
    pub turn: f64,
    pub size: f64,
    pub color: Ink,
    pub align: Align,
    pub text: &'a str,
}

impl<L> Drawing<L> {
    // Native targets shape labels before layout. In the HTML flow, SVG
    // lays out text in the reader's font and counts Unicode scalars.
    pub fn read<'a>(
        spec: &'a str,
        limit: usize,
        mut prepare: impl FnMut(Label<'a>, [f64; 2]) -> Result<(L, usize), String>,
    ) -> Result<Self, String> {
        let mut records = spec.split('\t');
        let mut dims = Fields(records.next().unwrap_or(""));
        let w = dims.positive()?;
        let h = dims.positive()?;
        if !dims.0.is_empty() {
            return Err("extra drawing dimensions".into());
        }
        let mut parts = Vec::new();
        let mut depth = 0_f64;
        let mut remaining = limit;
        for record in records {
            let mut f = Fields(record);
            let part = match f.word()? {
                "Q" => Part::Path(qr::read(f, [w, h], 0., &mut remaining)?),
                "Qp" => {
                    let padding = f.positive()?;
                    depth = depth.max(padding);
                    Part::Path(qr::read(f, [w, h], padding, &mut remaining)?)
                }
                "P" => Part::Path(Path::read(f, [w, h], &mut remaining)?),
                op @ ("T" | "Tt") => {
                    let turn = if op == "Tt" {
                        f.number(false)? % 360.
                    } else {
                        0.
                    };
                    let label = Label::read(f, [w, h], turn)?;
                    if label.text.chars().count() > remaining {
                        return Err("too many visible marks".into());
                    }
                    let (value, glyphs) = prepare(label, [w, h])?;
                    remaining = remaining
                        .checked_sub(glyphs.max(1))
                        .ok_or("too many visible marks")?;
                    Part::Label(value)
                }
                _ => return Err("invalid drawing record".into()),
            };
            parts.push(part);
        }
        if parts.is_empty() {
            return Err("empty drawing".into());
        }
        Ok(Self {
            w,
            h,
            depth,
            parts,
            cost: limit - remaining,
        })
    }
}

impl<'a> Label<'a> {
    fn read(mut f: Fields<'a>, [w, h]: [f64; 2], turn: f64) -> Result<Self, &'static str> {
        let [x, y] = f.point()?;
        if !(0.0..=w).contains(&x) || !(0.0..=h).contains(&y) {
            return Err("label anchor outside drawing");
        }
        let size = f.positive()?;
        let color = f.color()?;
        let align = match f.word()? {
            "start" => Align::Start,
            "center" => Align::Center,
            "end" => Align::End,
            _ => return Err("invalid drawing label alignment"),
        };
        let text = f.0;
        if text.is_empty() || text.chars().any(char::is_control) {
            return Err("invalid drawing label text");
        }
        Ok(Self {
            at: [x, y],
            turn,
            size,
            color,
            align,
            text,
        })
    }
}

struct Fields<'a>(&'a str);

impl<'a> Fields<'a> {
    fn word(&mut self) -> Result<&'a str, &'static str> {
        let (word, rest) = self.0.split_once(' ').unwrap_or((self.0, ""));
        self.0 = rest;
        (!word.is_empty())
            .then_some(word)
            .ok_or("incomplete drawing record")
    }

    fn color(&mut self) -> Result<Ink, &'static str> {
        let mut channel = || {
            self.word()?
                .parse::<u8>()
                .map_err(|_| "invalid drawing color")
        };
        Ok([channel()?, channel()?, channel()?])
    }

    fn point(&mut self) -> Result<[f64; 2], &'static str> {
        Ok([self.number(false)?, self.number(false)?])
    }

    fn positive(&mut self) -> Result<f64, &'static str> {
        let size = self.number(true)?;
        (size > 0.)
            .then_some(size)
            .ok_or("expected positive drawing dimension")
    }

    // The unit is a thousandth of an em, not a coordinate lattice.
    // Keep finite fractions through layout, checking the same numeric
    // range as integral drawings before converting the display extent.
    fn number(&mut self, length: bool) -> Result<f64, &'static str> {
        let raw = self
            .word()?
            .parse::<f64>()
            .map_err(|_| "invalid drawing number")?;
        if !(f64::from(i32::MIN)..=f64::from(i32::MAX)).contains(&raw) {
            return Err("drawing number out of range");
        }
        if length && raw < 0. {
            return Err("invalid drawing length");
        }
        Ok(raw)
    }
}

// Exponential notation keeps tiny transform residuals compact in both SVG
// attributes and the Path2D command stream. Integers keep their short form.
pub struct SvgNumber(pub f64);

impl std::fmt::Display for SvgNumber {
    fn fmt(&self, out: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let Self(n) = *self;
        if n != 0. && n.abs() < 1e-4 {
            write!(out, "{n:e}")
        } else {
            write!(out, "{n}")
        }
    }
}

#[cfg(test)]
mod tests;
