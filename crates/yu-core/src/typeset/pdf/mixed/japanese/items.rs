//! enumitem label formats on native list items. The numbers are computed
//! after edits, and the marker is outside the text measure.
#[derive(Clone, PartialEq)]
pub(super) struct Item {
    pub first: bool,
    pub left: f32,
    pub sep: f32,
    pub label: String,
    pub em: f32,
    style: String,
    start: u32,
}

/// User-facing sizes are in em. Resolve them once the current body size
/// and the jsclasses Japanese character width are known.
#[derive(Clone, Copy, PartialEq)]
pub struct Sequence {
    pub margin: f32,
    pub spacing: f32,
    pub compact: bool,
    pub around: f32,
}

impl Sequence {
    pub fn read(data: &str) -> Result<(&str, u32, Self), &'static str> {
        let mut args = data.split_ascii_whitespace();
        let style = args.next().ok_or("missing list style")?;
        let start = args
            .next()
            .and_then(|s| s.parse::<u32>().ok())
            .filter(|n| (1..=100000).contains(n))
            .ok_or("invalid list start")?;
        let length = |s: Option<&str>, low| {
            s.and_then(|v| v.parse::<f32>().ok())
                .filter(|v| (low..=50.).contains(v))
                .ok_or("invalid list length")
        };
        let margin = length(args.next(), 0.)?;
        let spacing = length(args.next(), -1.)?;
        let compact = args
            .next()
            .and_then(|s| s.parse::<bool>().ok())
            .ok_or("invalid list spacing")?;
        let around = args.next().map_or(Ok(-1.), |s| length(Some(s), -1.))?;
        if args.next().is_some() {
            return Err("extra list settings");
        }
        Ok((
            style,
            start,
            Self {
                margin,
                spacing,
                compact,
                around,
            },
        ))
    }

    pub(super) fn top(self, em: f32, default: f32) -> f32 {
        if self.around >= 0. {
            self.around * em
        } else if self.compact {
            0.
        } else {
            default
        }
    }
}

#[derive(Clone, Copy, PartialEq)]
pub(super) struct Member {
    pub group: Sequence,
    pub outer: f32,
    pub outer_default: u8,
    pub first: bool,
    pub last: bool,
}

impl Member {
    pub fn left(&self, em: f32, default: f32) -> f32 {
        let local = if self.group.margin > 0. {
            self.group.margin * em
        } else {
            default
        };
        local + self.outer * em + f32::from(self.outer_default) * default
    }

    pub fn label(&self, label: String, left: f32, em: f32, sep: f32) -> Item {
        let sep = if self.group.spacing >= 0. {
            self.group.spacing * em
        } else if self.group.compact {
            0.
        } else {
            sep
        };
        Item {
            label,
            left,
            em,
            sep,
            first: self.first,
            style: String::new(),
            start: 1,
        }
    }
}

#[test]
fn ordered_list_spacing_is_bounded_and_can_override_compact() {
    let (_, _, s) = Sequence::read("(a) 1 2 0.25 true 0.4").unwrap();
    assert_eq!(s.top(10., 9.), 4.);
    let (_, _, s) = Sequence::read("decimal 1 0 -1 false").unwrap();
    assert_eq!(s.top(10., 9.), 9.);
    for invalid in ["NaN", "-2", "inf", "51", "0 extra"] {
        assert!(Sequence::read(&format!("decimal 1 0 -1 false {invalid}")).is_err());
    }
}

/// Validated style shared by the native renderer and the LaTeX exporter.
pub struct ListSpec<'a> {
    pub style: &'a str,
    pub left: f32,
    pub sep: f32,
    pub start: u32,
}

impl<'a> ListSpec<'a> {
    pub fn read(data: &'a str) -> Result<Self, &'static str> {
        let mut words = data.split_ascii_whitespace();
        let style = words.next().ok_or("missing label style")?;
        if !matches!(
            style,
            "bullet" | "decimal" | "alpha" | "Alpha" | "alpha-dot" | "paren" | "right"
        ) {
            return Err("invalid list marker");
        }
        let mut take = |limit| {
            words
                .next()
                .and_then(|s| s.parse::<u32>().ok())
                .filter(|&n| n <= limit)
                .ok_or("invalid list option")
        };
        let left = take(288000)? as f32 / 1000.;
        let sep = take(288000)? as f32 / 1000.;
        let start = take(100001)?;
        if words.next().is_some() || start == 0 || left <= 0. {
            return Err("invalid list dimensions");
        }
        Ok(Self {
            style,
            left,
            sep,
            start,
        })
    }
}
impl Item {
    pub fn read(first: bool, data: &str) -> Result<Self, &'static str> {
        let ListSpec {
            style,
            left,
            sep,
            start,
        } = ListSpec::read(data)?;
        Ok(Self {
            first,
            left,
            sep,
            start,
            em: 0.,
            label: String::new(),
            style: style.into(),
        })
    }
    pub fn number(&mut self, counter: &mut u32, em: f32) {
        if self.first || *counter == 0 {
            *counter = self.start;
        }
        self.em = em;
        let n = *counter;
        let c = char::from(b'a' + ((n - 1) % 26) as u8);
        self.label = match self.style.as_str() {
            "alpha" => format!("({c})"),
            "Alpha" => format!("({})", c.to_ascii_uppercase()),
            "alpha-dot" => format!("{c}."),
            "paren" => format!("({n})"),
            "right" => format!("{n})"),
            "bullet" => "•".into(),
            _ => format!("{n}."),
        };
        *counter = counter.saturating_add(1);
    }
}
