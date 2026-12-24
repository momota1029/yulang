//! Checked vocabulary shared by the formula reader and the MathML consumers.
//! The rendered attribute contains only these column codes and signed integers.
pub fn columns(spec: &str) -> Option<usize> {
    let mut count = 0;
    let mut boundary = false;
    for b in spec.bytes() {
        match b {
            b'c' | b'l' | b'r' => {
                count += 1;
                boundary = false;
            }
            b'|' | b'@' if !boundary => boundary = true,
            _ => return None,
        }
    }
    (1..=64).contains(&count).then_some(count)
}

pub fn span(s: &str) -> Option<usize> {
    let n = s.parse().ok()?;
    ((2..=64).contains(&n) && s.bytes().all(|b| b.is_ascii_digit())).then_some(n)
}

/// Gap before the next row in thousandths of a TeX point, mm, or em.
/// Keep the unit through export so the TeX engine can use the current font.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct Gap {
    pub value: i32,
    pub unit: u8,
}

impl Gap {
    const UNITS: [&'static str; 3] = ["pt", "mm", "em"];

    pub fn checked(value: i32, unit: u8) -> Option<Self> {
        let limit = *[100_000, 35_000, 10_000].get(usize::from(unit))?;
        (-limit..=limit)
            .contains(&value)
            .then_some(Self { value, unit })
    }

    pub fn parse(s: &str, from_tex: bool) -> Option<Self> {
        let s = s.trim();
        let (number, unit) = Self::UNITS
            .iter()
            .enumerate()
            .find_map(|(i, suffix)| s.strip_suffix(suffix).map(|n| (n.trim_end(), i as u8)))
            .or_else(|| (!from_tex).then_some((s, 0)))?;
        if !number
            .strip_prefix(['+', '-'])
            .unwrap_or(number)
            .bytes()
            .all(|b| b.is_ascii_digit() || b == b'.')
        {
            return None;
        }
        let value = number.parse::<f64>().ok()?;
        let gap = Self::checked((value * 1000.).round() as i32, unit)?;
        ((value - f64::from(gap.value) / 1000.).abs() < 1e-8).then_some(gap)
    }

    pub fn length(self, tex: bool) -> String {
        let suffix = if self.unit == 0 && !tex {
            ""
        } else {
            Self::UNITS[usize::from(self.unit)]
        };
        format!("{}{suffix}", f64::from(self.value) / 1000.)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn validate_array_attributes_before_typesetting() {
        assert_eq!(columns("@l|c@r@"), Some(3));
        for s in [
            "",
            "|",
            "c||r",
            "@@l",
            "l@|c",
            "c' ",
            "c\\relax",
            &"c".repeat(65),
        ] {
            assert_eq!(columns(s), None);
        }
        for s in [
            "2",
            "NaNpt",
            "1pt plus 1pt",
            ".0123mm",
            "1e1pt",
            "-11em",
            "++1mm",
        ] {
            assert_eq!(Gap::parse(s, true), None, "{s}");
        }
        for s in ["-2pt", "-0.2em", "1mm"] {
            let gap = Gap::parse(s, true).unwrap();
            assert_eq!(gap.length(true), s);
            assert_eq!(Gap::parse(&gap.length(false), false), Some(gap));
        }
        assert_eq!(span("2"), Some(2));
        assert_eq!(span("65"), None);
        assert_eq!(span("+2"), None);
    }
}
