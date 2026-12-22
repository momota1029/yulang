//! QR codes stay as editable text until drawing preparation. Produce
//! ordinary vector paths so all backends use the same matrix and border.
use super::{Fields, Path, Segment};
use qrcodegen::{QrCode, QrCodeEcc};

pub(super) fn read(
    mut f: Fields<'_>,
    [width, height]: [f64; 2],
    padding: f64,
    remaining: &mut usize,
) -> Result<Path, &'static str> {
    let offset = f.number(true)?;
    if offset + height > width {
        return Err("QR code outside drawing");
    }
    let text = f.0;
    if text.is_empty() || text.len() > 4096 || text.chars().any(char::is_control) {
        return Err("invalid QR payload");
    }
    let qr = QrCode::encode_text(text, QrCodeEcc::Medium).map_err(|_| "QR payload too long")?;
    // Each side needs an unprinted quiet zone four modules wide. Horizontal
    // runs avoid hairline seams and share a single black fill operation.
    let n = qr.size();
    if padding * 2. >= height {
        return Err("QR padding leaves no space for the symbol");
    }
    let quiet = padding.max(height * 4. / f64::from(n + 8));
    let unit = (height - quiet * 2.) / f64::from(n);
    let pos = |x: i32, y: i32| {
        [
            offset + quiet + unit * f64::from(x),
            quiet + unit * f64::from(y),
        ]
    };
    let mut segments = Vec::new();
    for y in 0..n {
        let mut x = 0;
        while x < n {
            if !qr.get_module(x, y) {
                x += 1;
                continue;
            }
            let start = x;
            while x < n && qr.get_module(x, y) {
                x += 1;
            }
            *remaining = remaining.checked_sub(4).ok_or("too many visible marks")?;
            segments.extend([
                Segment::Move(pos(start, y)),
                Segment::Line(pos(x, y)),
                Segment::Line(pos(x, y + 1)),
                Segment::Line(pos(start, y + 1)),
                Segment::Close,
            ]);
        }
    }
    Ok(Path {
        width: 0.,
        ink: [0; 3],
        fill: Some([0; 3]),
        dash: None,
        segments,
    })
}
