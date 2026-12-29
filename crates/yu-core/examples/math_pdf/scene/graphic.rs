//! In-flow raster figures use the current column and share the same
//! sibling-only file resolver as placed slide images.
use super::{Image, valid_image_name};
use std::collections::HashMap;
use std::fmt::Write;

pub(crate) type Dimensions = HashMap<String, (u32, u32)>;

// Only the size of a known resource can affect layout or export. No
// filenames from this auxiliary input are emitted or opened.
pub(crate) fn dimensions(data: &str) -> Dimensions {
    if data.len() > 96 * 1024 {
        return Dimensions::new();
    }
    let mut sizes = serde_json::from_str::<Dimensions>(data).unwrap_or_default();
    sizes.retain(|name, (w, h)| {
        (1..=8192).contains(w) && (1..=8192).contains(h) && valid_image_name(name)
    });
    sizes
}

#[derive(Clone, Copy)]
pub(crate) enum Height {
    Points(f32),
    TextPercent(f32),
}

impl std::fmt::Display for Height {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Points(n) => write!(f, "{n}"),
            Self::TextPercent(n) => write!(f, "{n}%"),
        }
    }
}

pub(crate) struct Graphic<'a> {
    pub name: &'a str,
    pub percent: f32,
    pub points: f32,
    pub height: Height,
    pixels: (u32, u32),
}

impl<'a> Graphic<'a> {
    pub fn parse(spec: &'a str) -> Result<Self, &'static str> {
        let mut parts = spec.splitn(6, ' ');
        let mut number = |min: f32, max: f32| {
            parts
                .next()
                .and_then(|n| n.parse::<f32>().ok())
                .filter(|n| (min..=max).contains(n))
                .ok_or("invalid graphic size")
        };
        let percent = number(0.01, 1000.)?;
        let points = number(0., 10000.)?;
        let raw = parts.next().ok_or("missing graphic height")?;
        let height = if let Some(percent) = raw.strip_suffix('%') {
            Height::TextPercent(
                percent
                    .parse::<f32>()
                    .ok()
                    .filter(|n| (0.01..=100.).contains(n))
                    .ok_or("invalid relative graphic height")?,
            )
        } else {
            Height::Points(
                raw.parse::<f32>()
                    .ok()
                    .filter(|n| (0.0..=10000.).contains(n))
                    .ok_or("invalid graphic height")?,
            )
        };
        let mut dim = || {
            parts
                .next()
                .and_then(|n| n.parse::<u32>().ok())
                .filter(|&n| n <= 8192)
                .ok_or("invalid graphic dimensions")
        };
        let pixels = (dim()?, dim()?);
        let name = parts
            .next()
            .filter(|n| valid_image_name(n))
            .ok_or("expected a sibling PNG, JPEG or one-page PDF filename")?;
        Ok(Self {
            name,
            percent,
            points,
            height,
            pixels,
        })
    }

    pub(super) fn fit(&self, (column, page): (f32, f32)) -> Result<Image, &'static str> {
        if !(1.0..=10000.).contains(&column) || !(1.0..=10000.).contains(&page) {
            return Err("invalid graphic area");
        }
        let bound = if self.points > 0. {
            self.points
        } else {
            column * self.percent / 100.
        };
        // Leave space for a caption and the normal vertical skips on a
        // fresh page. Oversize figures shrink proportionally.
        let max_height = page * 0.9;
        let limit = match self.height {
            Height::Points(0.) => max_height,
            Height::Points(points) => points.min(max_height),
            Height::TextPercent(percent) => page * percent / 100.,
        };
        let (w, h) = match self.pixels {
            (0, _) | (_, 0) => (4, 3),
            v => v,
        };
        let scale = (column.min(bound) / w as f32).min(limit / h as f32);
        Ok(Image {
            name: self.name.into(),
            panel: None,
            viewport: None,
            x: 0,
            y: 0,
            width: (w as f32 * scale).max(1.),
            height: (h as f32 * scale).max(1.),
        })
    }
}

// Dimensions are a hint for line breaking, never a new image name or a
// command. The PDF writer validates and budgets the actual image separately.
pub(crate) fn measure(commands: &mut String, mut lookup: impl FnMut(&str) -> Option<(u32, u32)>) {
    if !commands.contains("graphic ") {
        return;
    }
    let mut out = String::with_capacity(commands.len());
    for line in commands.split_inclusive('\n') {
        if let Some(spec) = line.trim_end_matches('\n').strip_prefix("graphic ")
            && let Ok(g) = Graphic::parse(spec)
            && let Some((w @ 1..=8192, h @ 1..=8192)) = lookup(g.name)
        {
            write!(
                out,
                "graphic {} {} {} {w} {h} {}",
                g.percent, g.points, g.height, g.name
            )
            .unwrap();
            if line.ends_with('\n') {
                out.push('\n');
            }
        } else {
            out.push_str(line);
        }
    }
    *commands = out;
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn only_bounded_sibling_dimensions_can_affect_figure_layout() {
        let data =
            r#"{"page 3.pdf":[600,800],"../bad.png":[8,8],"zero.png":[0,4],"huge.png":[8193,1]}"#;
        assert_eq!(
            dimensions(data),
            Dimensions::from([("page 3.pdf".into(), (600, 800))])
        );
        assert!(dimensions("invalid").is_empty());
        let padded = format!("{}{}", data, " ".repeat(96 * 1024));
        assert!(dimensions(&padded).is_empty());
    }

    #[test]
    fn relative_height_is_recomputed_after_measuring_an_image_and_resizing_the_page() {
        let mut lines = String::from("graphic 100 0 84% 0 0 page 3.pdf\n");
        measure(&mut lines, |_| Some((600, 800)));
        assert_eq!(lines, "graphic 100 0 84% 600 800 page 3.pdf\n");
        let g = Graphic::parse(lines.trim().strip_prefix("graphic ").unwrap()).unwrap();
        let full = g.fit((500., 700.)).unwrap();
        let small = g.fit((500., 400.)).unwrap();
        assert_eq!(full.millipoints(), (441000, 588000));
        assert_eq!(small.millipoints(), (252000, 336000));
        let narrow = g.fit((120., 700.)).unwrap();
        assert_eq!(narrow.millipoints(), (120000, 160000));
        let fractional = g.fit((120.375, 700.)).unwrap();
        assert_eq!(fractional.millipoints(), (120375, 160500));
        for value in ["0%", "-1%", "101%", "NaN%", "20%%", "inf"] {
            assert!(Graphic::parse(&format!("100 0 {value} 0 0 a.png")).is_err());
        }
    }

    #[test]
    fn measure_and_move_a_figure_with_its_paragraph() {
        let mut lines = String::from("paragraph\ngraphic 50 0 0 0 0 two words.png\nparagraph\n");
        measure(&mut lines, |name| {
            (name == "two words.png").then_some((600, 200))
        });
        let g = Graphic::parse(
            lines
                .lines()
                .nth(1)
                .unwrap()
                .strip_prefix("graphic ")
                .unwrap(),
        )
        .unwrap();
        let img = g.fit((480., 600.)).unwrap();
        assert_eq!(img.millipoints(), (240000, 80000));
        assert_eq!(img.origin(37., 52.), (37., 52.));
        let img = g.fit((240., 600.)).unwrap();
        assert_eq!(img.millipoints(), (120000, 40000));
        assert!(Graphic::parse("100 0 0 0 0 ../a.png").is_err());
        assert!(Graphic::parse("NaN 0 0 0 0 a.png").is_err());
        assert!(Graphic::parse("60 0 0 0 0 a.png\nparagraph").is_err());
    }
}
