//! One document-wide policy. Text after the numeric fields is separated
//! by tabs so fixed titles and folio decorations preserve spaces.
use yu_core::typeset::pdf::{
    Settings,
    mixed::book::{Book, Folio, Head, TextFrame},
};

pub(super) fn read(spec: &str) -> Result<Book, &'static str> {
    let mut fields = spec.split('\t');
    let mut numbers = fields.next().unwrap_or_default().split_whitespace();
    let mut pt = || {
        numbers
            .next()
            .and_then(|s| s.parse::<f32>().ok())
            .filter(|x| x.is_finite() && *x >= 0.)
            .ok_or("invalid paper dimension in points")
    };
    let settings = Settings {
        width: pt()?,
        height: pt()?,
        margin_x: pt()?,
        margin_y: pt()?,
        japanese: true,
        ..Settings::default()
    };
    let mut book = Book::symmetric(settings);
    book.outside = pt()?;
    book.bottom = pt()?;
    book.settings.leading = pt()?;
    book.first = numbers
        .next()
        .and_then(|s| s.parse().ok())
        .ok_or("invalid first page number")?;
    let mut flag = || {
        numbers
            .next()
            .and_then(|s| s.parse().ok())
            .ok_or("invalid first page flag")
    };
    book.hide_first_head = flag()?;
    book.hide_first_folio = flag()?;
    book.position = match numbers.next() {
        Some("none") => {
            book.settings.folios = false;
            Folio::Right
        }
        Some("left") => Folio::Left,
        Some("right") => Folio::Right,
        Some("center") => Folio::Center,
        Some("inside") => Folio::Inside,
        Some("outside") => Folio::Outside,
        Some("running") => Folio::Running(0),
        _ => return Err("invalid folio position"),
    };
    if let Some(mode) = numbers.next() {
        if mode != "grid" {
            return Err("unknown paper measure");
        }
        let mut natural = || {
            numbers
                .next()
                .and_then(|s| s.parse::<u32>().ok())
                .filter(|&n| n > 0)
                .ok_or("expected positive integer in text frame")
        };
        book.settings.size = natural()? as f32;
        book.frame = Some(TextFrame {
            ascent: natural()?.try_into().map_err(|_| "invalid grid ascent")?,
            width: natural()?,
            height: natural()?,
            trim_open: numbers
                .next()
                .and_then(|s| s.parse().ok())
                .ok_or("invalid opening bracket policy")?,
        });
    }
    let mut head = || match fields.next() {
        Some("none") => Ok(Head::Off),
        Some("chapter") => Ok(Head::Chapter),
        Some("section") => Ok(Head::Section),
        Some(s) => s
            .strip_prefix("fixed ")
            .map(|t| Head::Fixed(t.into()))
            .ok_or("invalid running head"),
        _ => Err("missing running head"),
    };
    book.verso = head()?;
    book.recto = head()?;
    book.prefix = fields.next().ok_or("missing folio prefix")?.into();
    book.suffix = fields.next().ok_or("missing folio suffix")?.into();
    if numbers.next().is_some() || fields.next().is_some() {
        return Err("extra paper fields");
    }
    Ok(book)
}
