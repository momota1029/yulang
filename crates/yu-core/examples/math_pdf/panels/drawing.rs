//! One drawing occupies a single display object. The record order is the
//! paint order. A TAB starts each item so label text never becomes path data.
mod label;
pub use label::PlacedLabel;
mod path;
pub use path::{Path, Segment};

pub struct Drawing<L> {
    pub w: i32,
    pub h: i32,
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
    pub at: [i32; 2],
    pub size: i32,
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
        mut prepare: impl FnMut(Label<'a>, [i32; 2]) -> Result<(L, usize), String>,
    ) -> Result<Self, String> {
        let mut records = spec.split('\t');
        let mut dims = Fields(records.next().unwrap_or(""));
        let w = dims.positive()?;
        let h = dims.positive()?;
        if !dims.0.is_empty() {
            return Err("extra drawing dimensions".into());
        }
        let mut parts = Vec::new();
        let mut remaining = limit;
        for record in records {
            let mut f = Fields(record);
            let part = match f.word()? {
                "P" => Part::Path(Path::read(f, [w, h], &mut remaining)?),
                "T" => {
                    let label = Label::read(f, [w, h])?;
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
            parts,
            cost: limit - remaining,
        })
    }
}

impl<'a> Label<'a> {
    fn read(mut f: Fields<'a>, [w, h]: [i32; 2]) -> Result<Self, &'static str> {
        let [x, y] = f.point()?;
        if !(0..=w).contains(&x) || !(0..=h).contains(&y) {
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

    fn point(&mut self) -> Result<[i32; 2], &'static str> {
        Ok([self.number(false)?, self.number(false)?])
    }

    fn positive(&mut self) -> Result<i32, &'static str> {
        let size = self.number(true)?;
        (size > 0)
            .then_some(size)
            .ok_or("expected positive drawing dimension")
    }

    // Evaluate fractional transforms in Yulang. Quantize only their final
    // results here, once, to the same thousandth-em grid as math objects.
    fn number(&mut self, length: bool) -> Result<i32, &'static str> {
        let raw = self
            .word()?
            .parse::<f64>()
            .map_err(|_| "invalid drawing number")?;
        if !(f64::from(i32::MIN)..=f64::from(i32::MAX)).contains(&raw) {
            return Err("drawing number out of range");
        }
        let rounded = raw.round() as i32;
        if length && (raw < 0. || (raw > 0. && rounded == 0)) {
            return Err("invalid drawing length");
        }
        Ok(rounded)
    }
}

#[cfg(test)]
mod tests;
