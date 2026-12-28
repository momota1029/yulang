//! Physical listing margins and gaps. Accept only literal lengths shared
//! with the exporter, so fence metadata never becomes arbitrary TeX.
use super::PT;

#[derive(Clone, Copy, PartialEq)]
pub struct Length {
    value: f32,
    unit: &'static str,
}

impl Length {
    pub fn read(s: &str) -> Option<Self> {
        let unit = ["pt", "bp", "em", "mm", "cm", "in"]
            .into_iter()
            .find(|u| s.ends_with(u))?;
        let digits = s.strip_suffix(unit)?;
        if !digits.bytes().all(|b| b.is_ascii_digit() || b == b'.') {
            return None;
        }
        let value = digits.parse::<f32>().ok()?;
        let max = match unit {
            "em" => 12.,
            "mm" => 40.,
            "cm" => 4.,
            "in" => 1.5,
            _ => 120.,
        };
        (value <= max).then_some(Self { value, unit })
    }

    pub(super) fn points(self, em: f32) -> f32 {
        self.value
            * match self.unit {
                "pt" => PT,
                "em" => em,
                "mm" => 72. / 25.4,
                "cm" => 72. / 2.54,
                "in" => 72.,
                _ => 1.,
            }
    }
}

impl std::fmt::Display for Length {
    fn fmt(&self, out: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(out, "{}{}", self.value, self.unit)
    }
}

#[derive(Clone, Copy, PartialEq, Default)]
pub struct Margins {
    pub indent: Option<Length>,
    pub sep: Option<Length>,
}

impl Margins {
    pub fn read(info: &str) -> Self {
        let mut m = Self::default();
        for field in info.split_ascii_whitespace() {
            match field.split_once('=') {
                Some(("indent", raw)) => m.indent = Length::read(raw),
                Some(("sep", raw)) => m.sep = Length::read(raw),
                _ => {}
            }
        }
        m
    }
}
