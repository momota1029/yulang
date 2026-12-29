//! One document-wide policy. Text after the numeric fields is separated
//! by tabs so fixed titles and folio decorations preserve spaces.
use yu_core::typeset::pdf::{
    Settings,
    mixed::book::{
        Book, BreakAlgorithm, BreakPolicy, Folio, Head, HyphenPatterns, LineBalance, LineSettings,
        Microtype, Overfull, ParagraphPenalties, TextFrame,
    },
};

pub(super) fn read(spec: &str) -> Result<Book, &'static str> {
    let mut fields = spec.split('\t');
    let mut numbers = fields
        .next()
        .unwrap_or_default()
        .split_whitespace()
        .peekable();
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
    let mut mode = numbers.next();
    if mode == Some("grid") {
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
        mode = numbers.next();
    }
    if mode == Some("breaks") {
        let mut algorithm = || match numbers.next() {
            Some("tex") => Ok(BreakAlgorithm::Tex),
            Some("yumark") => Ok(BreakAlgorithm::Yumark),
            _ => Err("invalid line or page break algorithm"),
        };
        book.breaks = Some(BreakPolicy {
            lines: algorithm()?,
            pages: algorithm()?,
            broken_penalty: numbers
                .next()
                .and_then(BreakPolicy::parse_broken_penalty)
                .ok_or("invalid hyphenated page break policy")?,
            ragged_bottom: numbers
                .next()
                .and_then(|s| s.parse().ok())
                .ok_or("invalid page bottom alignment")?,
            emergency_stretch: numbers
                .next()
                .and_then(|s| s.parse().ok())
                .filter(|n| (0.0..=14400.).contains(n))
                .ok_or("invalid emergency stretch")?,
            paragraphs: numbers
                .next_if(|s| s.starts_with("penalties="))
                .map(|s| ParagraphPenalties::parse(&s["penalties=".len()..]))
                .transpose()?,
            line_settings: {
                let mut settings = numbers
                    .next_if(|s| s.starts_with("linecosts="))
                    .map(|s| LineSettings::parse(&s["linecosts=".len()..]))
                    .transpose()?
                    .unwrap_or_default();
                settings.overfull = match numbers.next_if(|s| s.starts_with("overfull=")) {
                    None => Overfull::Auto,
                    Some("overfull=tex") => Overfull::Tex,
                    Some("overfull=reflow") => Overfull::Reflow,
                    _ => return Err("invalid overfull setting"),
                };
                settings.display_breaks = match numbers.next_if(|s| s.starts_with("displays=")) {
                    None => None,
                    Some("displays=tex") => Some(BreakAlgorithm::Tex),
                    Some("displays=yumark") => Some(BreakAlgorithm::Yumark),
                    _ => return Err("invalid display break algorithm"),
                };
                if let Some(field) = numbers.next_if(|s| s.starts_with("hyphen-patterns=")) {
                    settings.hyphen_patterns =
                        HyphenPatterns::parse(&field["hyphen-patterns=".len()..])?;
                }
                if let Some(field) = numbers.next_if(|s| s.starts_with("balance=")) {
                    settings.balance = LineBalance::parse(&field["balance=".len()..])?;
                }
                if let Some(field) = numbers.next_if(|s| s.starts_with("hyphen-limit=")) {
                    let n = field["hyphen-limit=".len()..]
                        .parse::<u32>()
                        .ok()
                        .filter(|&n| n <= 10_000)
                        .ok_or("invalid hyphen limit")?;
                    settings.hyphen_limit = Some(n);
                }
                settings
            },
            microtype: {
                let token = numbers.next();
                book.lmodern = token == Some("lmodern");
                Microtype::parse(if book.lmodern { numbers.next() } else { token })?
            },
        });
    } else if mode.is_some() {
        return Err("unknown paper measure");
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

#[test]
fn the_print_stream_keeps_breaks_separate_from_the_grid_and_running_heads() {
    let read = |options: &str| {
        read(&format!(
            "612 792 72 72 72 72 12 1 true false running{options}\tfixed New page\tnone\t\t"
        ))
    };
    assert_eq!(read("").unwrap().breaks, None);
    assert!(!read("").unwrap().lmodern);
    assert!(
        read(" breaks tex tex 10000 false 0 lmodern")
            .unwrap()
            .lmodern
    );
    let text = read(" breaks tex tex 10000 false 0 lmodern expansion").unwrap();
    assert!(text.lmodern && text.breaks.unwrap().microtype.expansion);
    assert!(read(" breaks tex tex 10000 false 0 lmodern lmodern").is_err());
    let book = read(" grid 10 840 359 582 false breaks tex yumark true true 1.5").unwrap();
    assert_eq!(book.frame.unwrap().width, 359);
    assert_eq!(
        book.breaks,
        Some(BreakPolicy {
            lines: BreakAlgorithm::Tex,
            pages: BreakAlgorithm::Yumark,
            broken_penalty: 0,
            paragraphs: None,
            line_settings: LineSettings::default(),
            ragged_bottom: true,
            emergency_stretch: 1.5,
            microtype: Microtype::default(),
        })
    );
    assert_eq!(
        read(" breaks tex tex false false 0").unwrap().breaks,
        Some(BreakPolicy::TEX)
    );
    for n in [-9999, -1, 0, 250, 10000] {
        let book = read(&format!(" breaks yumark tex {n} false 0")).unwrap();
        assert_eq!(book.breaks.unwrap().broken_penalty, n);
    }
    for (mode, protrusion, expansion) in [
        ("microtype", true, true),
        ("protrusion", true, false),
        ("expansion", false, true),
    ] {
        let book = read(&format!(" breaks tex tex 10000 false 0 {mode}")).unwrap();
        assert_eq!(
            book.breaks.unwrap().microtype,
            Microtype {
                protrusion,
                expansion
            }
        );
    }
    let line = "-1,300,3,10000,0,650,22,12000,25000,-12";
    let mixed = read(&format!(
        " breaks tex yumark 0 false 2 penalties=150,40,0 linecosts={line} lmodern expansion"
    ))
    .unwrap();
    assert!(mixed.lmodern);
    let policy = mixed.breaks.unwrap();
    assert_eq!(policy.line_settings, LineSettings::parse(line).unwrap());
    assert_eq!(policy.line_settings.hyphen, 10000);
    assert_eq!(policy.line_settings.explicit_hyphen, 0);
    assert_eq!(policy.line_settings.final_hyphen, -12);
    for (name, value) in [("tex", Overfull::Tex), ("reflow", Overfull::Reflow)] {
        let book = read(&format!(" breaks tex yumark 0 false 0 overfull={name}")).unwrap();
        assert_eq!(book.breaks.unwrap().line_settings.overfull, value);
    }
    assert_eq!(policy.paragraphs.unwrap().widow, 40);
    assert!(policy.microtype.expansion);
    let balanced = read(&format!(
        " breaks yumark tex 10000 false 2 linecosts={line} overfull=tex displays=tex hyphen-patterns=ams balance=0,2000,100000000 hyphen-limit=2 lmodern"
    )).unwrap();
    let settings = balanced.breaks.unwrap().line_settings;
    assert_eq!(policy.line_settings.balance, LineBalance::YUMARK);
    assert_eq!(
        settings.balance,
        LineBalance {
            line: 0,
            hyphen: 2000,
            consecutive: 100_000_000
        }
    );
    assert_eq!(settings.overfull, Overfull::Tex);
    assert_eq!(settings.display_breaks, Some(BreakAlgorithm::Tex));
    assert_eq!(settings.hyphen_patterns, HyphenPatterns::Ams);
    assert_eq!(policy.line_settings.display_breaks, None);
    assert_eq!(policy.line_settings.hyphen_patterns, HyphenPatterns::Auto);
    assert_eq!(settings.hyphen_limit, Some(2));
    assert_eq!(policy.line_settings.hyphen_limit, None);
    assert!(balanced.lmodern);
    for invalid in [
        " breaks yumark tex 0 false 0 balance=1,2",
        " breaks yumark tex 0 false 0 hyphen-limit=10001",
        " breaks tex tex 0 false 0 hyphen-limit=-1",
        " breaks yumark tex 0 false 0 balance=1,2,3,4",
        " breaks yumark tex 0 false 0 balance=1,-1,3",
        " breaks yumark tex 0 false 0 balance=100000001,2,3",
        " breaks tex tex 10000 false 0 linecosts=1,2,3",
        " breaks tex tex 10000 false 0 overfull=unknown",
        " breaks tex tex 10000 false 0 displays=unknown",
        " breaks tex tex 10000 false 0 hyphen-patterns=unknown",
        " breaks tex tex 0 false 0 linecosts=-2,200,1,50,40,0,0,0,0,0",
        " breaks tex tex 0 false 0 linecosts=-1,-1,1,50,40,0,0,0,0,0",
        " breaks tex tex 0 false 0 linecosts=-1,0,1,10001,40,0,0,0,0,0",
        " breaks tex tex 0 false 0 linecosts=100,200,1,50,1,0,0,0,0,0,0",
        " breaks tex tex 0 false 0 linecosts=100,200,1,50,1,0,0,-100000001,0,0",
        " breaks tex tex 10000 false 0 penalties=150,150",
        " breaks tex tex 10000 false 0 penalties=0,10001,50",
        " breaks tex tex 10000 false 0 penalties=100,0,-10000",
        " breaks tex tex 10000 false 0 penalties=0,0,0,0",
        " breaks tex tex 10000 false 0 microtype expansion",
        " breaks tex tex 10001 false 0",
        " breaks tex tex -10000 false 0",
        " breaks tex tex 99.1 false 0",
        " breaks unknown tex true true 0",
        " breaks tex auto true true 0",
        " breaks tex tex yes true 0",
        " breaks tex tex false false NaN",
        " breaks tex tex false false -1",
        " breaks tex tex false false 3 extra",
    ] {
        assert!(read(invalid).is_err());
    }
}
