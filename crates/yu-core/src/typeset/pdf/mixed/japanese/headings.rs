//! A named heading carries its presentation separately from its level and
//! text. The PDF and LaTeX writers consume the same checked numeric fields.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct HeadingStyle {
    pub large: bool,
    pub keep: u16,
    // Thousandths of the surrounding x-height.
    pub above: u16,
    pub below: u16,
    pub stretch: u16,
    pub shrink: u16,
}

pub fn heading_style(spec: &str) -> Result<(&str, u8, HeadingStyle), &'static str> {
    let mut words = spec.split_ascii_whitespace();
    let name = words.next().ok_or("missing heading name")?;
    if !(1..=48).contains(&name.len()) || !name.bytes().all(|b| b.is_ascii_alphabetic()) {
        return Err("invalid heading name");
    }
    let level = words
        .next()
        .and_then(|n| n.parse::<u8>().ok())
        .filter(|n| (1..=8).contains(n))
        .ok_or("invalid heading level")?;
    let large = match words.next() {
        Some("large") => true,
        Some("normal") => false,
        _ => return Err("invalid heading size"),
    };
    let mut number = |max: u16| {
        words
            .next()
            .and_then(|n| n.parse::<u16>().ok())
            .filter(|&n| n <= max)
            .ok_or("invalid heading dimensions")
    };
    let style = HeadingStyle {
        large,
        keep: number(1024)?,
        above: number(24000)?,
        below: number(24000)?,
        stretch: number(24000)?,
        shrink: number(24000)?,
    };
    if words.next().is_some() {
        return Err("extra heading parameters");
    }
    Ok((name, level, style))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn local_heading_measurements_are_bounded_data() {
        let s = "topic 4 large 6 2000 800 500 200";
        let (name, level, style) = heading_style(s).unwrap();
        assert_eq!(
            (name, level, style.above, style.shrink),
            ("topic", 4, 2000, 200)
        );
        for bad in [r"topic}\input{x", "topic/x", "topic-", "#1"] {
            assert!(heading_style(&s.replace("topic", bad)).is_err());
        }
        for bad in [
            "8 huge 4 0 0 0 0",
            "0 large 5 1 1 1 1",
            "1 normal 1025 3 4 5 6",
            "1 large 2 0 0 0 24001",
            "4 normal 1 2 3 4 5 extra",
        ] {
            assert!(heading_style(&format!("topic {bad}")).is_err());
        }
    }
}
