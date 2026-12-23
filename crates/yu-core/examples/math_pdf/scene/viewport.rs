//! The source image is shared and remains unchanged. The same viewport is
//! used for the PDF clipping path, canvas sampling, TeX and DrawingML.
use super::valid_image_name;

#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Viewport {
    pub rect: [f32; 4],
    pub bottom: bool,
    pub trim: [f32; 4],
}

fn region(s: &str) -> Result<([f32; 4], &str), &'static str> {
    let mut fields = s.splitn(5, ' ');
    let mut rect = [0.; 4];
    for v in &mut rect {
        let n = fields
            .next()
            .and_then(|t| t.parse::<u32>().ok())
            .filter(|&v| v <= 2_000_000)
            .ok_or("invalid slide coordinate")?;
        *v = n as f32 / 1000.;
    }
    let [x, y, w, h] = rect;
    if w < 0.001 || h < 0.001 || x + w > 2000. || y + h > 2000. {
        return Err("invalid slide extent");
    }
    Ok((rect, fields.next().ok_or("missing slide object")?))
}

pub fn rectangle(s: &str) -> Result<([f32; 4], [u8; 3]), &'static str> {
    let (rect, data) = region(s)?;
    let mut iter = data.split_ascii_whitespace();
    let mut color = [0; 3];
    for c in &mut color {
        *c = iter
            .next()
            .and_then(|v| v.parse().ok())
            .ok_or("invalid rectangle colour")?;
    }
    if iter.next().is_some() {
        return Err("unexpected rectangle field");
    }
    Ok((rect, color))
}

impl Viewport {
    pub fn parse(s: &str) -> Result<(Self, &str), &'static str> {
        let (rect, data) = region(s)?;
        let mut f = data.splitn(6, ' ');
        let bottom = match f.next() {
            Some("stretch") => false,
            Some("bottom") => true,
            _ => return Err("invalid slide picture fit"),
        };
        let mut trim = [0.; 4];
        for v in &mut trim {
            let n = f
                .next()
                .and_then(|t| t.parse::<u32>().ok())
                .filter(|&v| v < 1_000_000)
                .ok_or("invalid image trim")?;
            *v = n as f32 / 1_000_000.;
        }
        let [l, t, r, b] = trim;
        if l + r > 0.9999 || t + b > 0.9999 || bottom && trim != [0.; 4] {
            return Err("invalid clipped image extent");
        }
        let name = f
            .next()
            .filter(|v| valid_image_name(v))
            .ok_or("expected a sibling PNG, JPEG or one-page PDF filename")?;
        Ok((Self { rect, bottom, trim }, name))
    }

    pub fn destination(self, (iw, ih): (u32, u32)) -> [f64; 4] {
        let [x, y, w, h] = self.rect.map(f64::from);
        if !self.bottom {
            return [x, y, w, h];
        }
        let (a, b) = (f64::from(iw), f64::from(ih));
        let k = (w / a).min(h / b);
        [x + (w - a * k) / 2., y + h - b * k, a * k, b * k]
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn fractional_picture_and_strict_fields() {
        let (v, name) =
            Viewport::parse("1500 0 40000 30000 stretch 250000 0 125000 200000 fig 1.jpg").unwrap();
        assert_eq!(name, "fig 1.jpg");
        assert_eq!(v.trim, [0.25, 0., 0.125, 0.2]);
        assert_eq!(v.destination((1200, 900)), [1.5, 0., 40., 30.]);
        assert!(Viewport::parse("0 0 1000 1000 stretch 0 400000 0 600000 fig.png").is_err());
        assert!(Viewport::parse("0 0 1000 1000 stretch 0 0 0 0 ../t.png").is_err());
        assert!(rectangle("0 0 1000 1000 0 256 0").is_err());
        assert_eq!(
            rectangle("0 1000 1000 250 255 0 0").unwrap(),
            ([0., 1., 1., 0.25], [255, 0, 0])
        );
    }
}
