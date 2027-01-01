//! enumitem label formats on native list items. The numbers are computed
//! after edits, and the marker is outside the text measure.
use super::super::{SlideFonts, latin, list};
use super::{Alignment, Book, Content, PT, Paragraph};

// The standard article class sets the list skips together in \@listi,
// \@listii and \@listiii. The same glue controls natural baselines and
// page breaking. Entries are (width, stretch, shrink) in TeX points.
#[derive(Clone, Copy)]
pub(super) struct ArticleList {
    top: (f32, f32, f32),
    par: (f32, f32, f32),
    item: (f32, f32, f32),
}

impl ArticleList {
    pub fn new(class: u8, size: u8, depth: u8) -> Self {
        let (top, par) = match (depth, class, size) {
            (_, 0, _) => ((0., 0., 0.), (0., 0., 0.)),
            (0, 10, 8) => ((3., 1., 1.), (2., 1., 1.)),
            (0, 10, 9) | (0, 11, 8) => ((4., 2., 2.), (2., 1., 1.)),
            (0, 11, 9) | (0, 12, 8) => ((6., 2., 2.), (3., 2., 1.)),
            (0, 10, _) => ((8., 2., 4.), (4., 2., 1.)),
            (0, 11, _) | (0, 12, 9) => ((9., 3., 5.), (4.5, 2., 1.)),
            (0, _, _) => ((10., 4., 6.), (5., 2.5, 1.)),
            (1, 10, _) => ((4., 2., 1.), (2., 1., 1.)),
            (1, 11, _) => ((4.5, 2., 1.), (2., 1., 1.)),
            (1, _, _) => ((5., 2.5, 1.), (2.5, 1., 1.)),
            _ => ((if class == 12 { 2.5 } else { 2. }, 1., 1.), (0., 0., 0.)),
        };
        Self {
            top,
            par,
            item: if depth < 2 { par } else { top },
        }
    }

    pub fn top(self) -> f32 {
        self.top.0 * PT
    }
    pub fn par(self) -> f32 {
        self.par.0 * PT
    }
    pub fn item(self) -> f32 {
        self.item.0 * PT
    }

    pub fn flex(self, group: Sequence, boundary: bool, new_item: bool) -> (f32, f32) {
        if group.compact || boundary && group.around.is_some() {
            return (0., 0.);
        }
        if boundary {
            return (self.top.1 * PT, self.top.2 * PT);
        }
        self.inner_flex(new_item && group.spacing.is_none())
    }

    pub fn inner_flex(self, default_item: bool) -> (f32, f32) {
        let (_, mut plus, mut minus) = self.par;
        // An item begins a paragraph. An explicit itemsep replaces
        // the item's glue alone, leaving parsep in effect.
        if default_item {
            plus += self.item.1;
            minus += self.item.2;
        }
        (plus * PT, minus * PT)
    }
}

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

/// An em belongs to the actual text face at the start of the list.
/// A point retains its physical size, including inside a theorem.
#[derive(Debug, Clone, Copy, PartialEq)]
pub enum ListLength {
    Em(f32),
    Pt(f32),
}

impl ListLength {
    fn read(raw: Option<&str>, margin: bool) -> Result<Option<Self>, &'static str> {
        let raw = raw.ok_or("missing list length")?;
        if let Some(number) = raw.strip_suffix("pt") {
            return number
                .parse::<f32>()
                .ok()
                .filter(|v| (0.0..=500.).contains(v))
                .map(|n| Some(Self::Pt(n)))
                .ok_or("invalid list length");
        }
        // The original numeric format uses zero for class margins
        // and negative values for class spacing.
        let low = if margin { 0. } else { -1. };
        let n = raw
            .parse::<f32>()
            .ok()
            .filter(|v| (low..=50.).contains(v))
            .ok_or("invalid list length")?;
        Ok((n > 0. || !margin && n == 0.).then_some(Self::Em(n)))
    }

    pub(super) fn bp(self, em: f32) -> f32 {
        match self {
            Self::Pt(n) => n * PT,
            Self::Em(n) => n * em,
        }
    }
}

impl std::fmt::Display for ListLength {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Pt(n) => write!(f, "{n}pt"),
            Self::Em(n) => write!(f, "{n}em"),
        }
    }
}

#[derive(Clone, Copy, PartialEq)]
pub struct Sequence {
    pub margin: Option<ListLength>,
    pub spacing: Option<ListLength>,
    pub compact: bool,
    pub around: Option<ListLength>,
}

impl Sequence {
    /// Explicit enumitem lengths use the theorem body's quad. The
    /// class labelsep stays fixed, as does an explicit upright marker.
    pub(super) fn in_body(data: &str) -> Result<(Self, bool), &'static str> {
        let Some((shape @ ("italic" | "upright-body"), rest)) = data.split_once(' ') else {
            return Self::read(data).map(|(_, _, s)| (s, false));
        };
        let (em, spec) = rest.split_once(' ').ok_or("missing list body em")?;
        let q = em
            .parse::<f32>()
            .ok()
            .filter(|q| (0.5..=2.).contains(q))
            .ok_or("invalid list body em")?;
        let (_, _, mut group) = Self::read(spec)?;
        for field in [&mut group.margin, &mut group.spacing, &mut group.around] {
            if let Some(ListLength::Em(value)) = field {
                *value *= q;
            }
        }
        Ok((group, shape == "italic"))
    }

    pub fn read(data: &str) -> Result<(&str, u32, Self), &'static str> {
        let mut args = data.split_ascii_whitespace();
        let style = args.next().ok_or("missing list style")?;
        let start = args
            .next()
            .and_then(|s| s.parse::<u32>().ok())
            .filter(|n| (1..=100000).contains(n))
            .ok_or("invalid list start")?;
        let margin = ListLength::read(args.next(), true)?;
        let spacing = ListLength::read(args.next(), false)?;
        let compact = args
            .next()
            .and_then(|s| s.parse::<bool>().ok())
            .ok_or("invalid list spacing")?;
        let around = match args.next() {
            Some(s) => ListLength::read(Some(s), false)?,
            None => None,
        };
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
        if let Some(length) = self.around {
            length.bp(em)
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
    pub outer_bp: f32,
    pub outer_default: u8,
    pub depth: u8,
    pub closing: Option<u8>,
    pub first: bool,
    pub last: bool,
    pub headed: bool,
}

impl Member {
    // A list that starts in a pending theorem/proof label inherits
    // LaTeX's \@noparlist. Its end does not add another \topsep.
    pub fn closing_skip(&self) -> bool {
        self.last && !self.headed
    }

    pub fn left(&self, em: f32, default: f32) -> f32 {
        let local = self.group.margin.map_or(default, |length| length.bp(em));
        local + self.outer * em + self.outer_bp + f32::from(self.outer_default) * default
    }

    pub fn label(&self, label: String, left: f32, em: f32, sep: f32) -> Item {
        let sep = if let Some(length) = self.group.spacing {
            length.bp(em)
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

#[derive(Clone, Copy, PartialEq)]
pub(super) struct Quote {
    fixed: bool,
    first: bool,
    last: bool,
    size: u8,
}

impl Quote {
    pub fn read(name: &str, text: &str) -> Result<Self, &'static str> {
        let (range, size) = text.rsplit_once(' ').ok_or("missing quote size")?;
        let (first, last) = match range {
            "first" => (true, false),
            "first end" => (true, true),
            "next" => (false, false),
            "next end" => (false, true),
            _ => return Err("invalid quote range"),
        };
        Ok(Self {
            fixed: name == "quotation",
            first,
            last,
            size: size
                .parse()
                .ok()
                .filter(|n| matches!(n, 6..=10 | 12 | 14 | 17 | 20 | 22))
                .ok_or("invalid quote size")?,
        })
    }
}

/// In amsart the four left margins are measured in the upright text
/// face once, using counter 13. Local enumitem overrides in em use
/// the current font's quad (including the italic face of a theorem).
pub(super) fn article(
    book: &Book,
    roman: bool,
    fonts: SlideFonts,
    indent: u32,
) -> impl FnMut(&mut Paragraph) + use<> {
    let design = book.settings.size.round() as u8;
    let (size, pitch) = super::table::ams_dimensions(design, 10);
    let spread = book.settings.leading / pitch;
    let face = match design {
        _ if !roman => 0,
        8 => 4,
        9 if fonts.extra => 13,
        12 if fonts.extra => 12,
        _ => 2,
    };
    let margins = ["(13)", "(m)", "(xiii)", "(M)"]
        .map(|s| latin::marker_width(face, s, book.lmodern).unwrap_or(1.78) * size + 5. * PT);
    #[derive(Clone, Copy, Default)]
    struct Level {
        em: f32,
        left: f32,
        top: (u64, u64),
    }
    let mut levels = [Level::default(); 32];
    move |p| {
        // Both AMS quotation environments are anonymous lists. Their
        // margins are symmetric and only subsequent paragraphs indent.
        if let Some(q) = p.composition.article_quote {
            let outer = p
                .composition
                .sequence
                .map_or(0., |member| levels[usize::from(member.depth)].left);
            let left = if q.fixed {
                36. * PT
            } else {
                margins[0] + indent as f32 * PT
            };
            let gap = (pitch * 175.).round() as u64;
            if !p.display_math || p.article_summary {
                p.composition.side = Some(left + outer);
            }
            p.composition.left_only = false;
            p.block.indent = if q.first { 0 } else { indent };
            p.block.align = Alignment::Justify;
            if q.size != 10 {
                let local = super::table::ams_dimensions(design, q.size).1;
                p.line_pitch = std::num::NonZeroU32::new((local * spread * 1000.).round() as u32);
            }
            p.article_list = Some(Box::new(list::Article {
                face,
                size,
                left,
                before: if q.first { (gap, gap) } else { (0, 0) },
                after: if q.last { (gap, gap) } else { (0, 0) },
                last: q.last,
            }));
            return;
        }
        let Some(seq) = p.composition.sequence else {
            return;
        };
        let level = usize::from(seq.depth);
        let headed = p.composition.inline_label_end > 0;
        if seq.first {
            let italic = p
                .runs
                .iter()
                .find(|r| {
                    r.start >= p.composition.inline_label_end && matches!(r.content, Content::Text)
                })
                .is_some_and(|r| fonts.italic.is_some_and(|s| (s..s + 5).contains(&r.face)));
            let em = size
                * match (italic, design) {
                    (true, 8) => 1.097225,
                    (true, 9) => 1.049397,
                    (true, 10 | 11) => 1.022217,
                    (false, 8) => 1.062515,
                    (false, 9) => 1.027771,
                    (false, 12) => 0.9791565,
                    _ => 1.,
                };
            let outer = level.checked_sub(1).map_or(0., |i| levels[i].left);
            let left = outer
                + if let Some(length) = seq.group.margin {
                    length.bp(em)
                } else {
                    margins.get(level).copied().unwrap_or(10. * PT)
                        + if level == 0 { indent as f32 * PT } else { 0. }
                };
            let top = seq
                .group
                .top(em, if level == 0 { pitch * 0.175 } else { 0. });
            let gap = (top * 1000.).round() as u64;
            let plus = if seq.group.around.is_none() && !seq.group.compact {
                gap
            } else {
                0
            };
            levels[level] = Level {
                em,
                left,
                top: (gap, plus),
            };
        }
        let Level { em, left, top } = levels[level];
        // amsart installs \fullwidthdisplay in \everydisplay, restoring
        // the whole column even in a list. The abstract disables it.
        // Keep the list's vertical skips on both sides of the formula.
        if !p.display_math || p.article_summary {
            p.composition.side = Some(left);
            p.composition.left_only = true;
        }
        if headed {
            p.composition.hanging = true;
        }
        if p.item.is_some() || headed {
            p.block.indent = 0;
            p.block.align = Alignment::Justify;
        }
        let before = if headed {
            (0, 0)
        } else if seq.first {
            top
        } else if p.item.is_some() {
            let space = seq.group.spacing.map_or(0., |length| length.bp(em));
            ((space * 1000.).round() as u64, 0)
        } else {
            (0, 0)
        };
        // LaTeX closes the inner list first and retains the largest
        // intervening skip, preferring the first on ties.
        let mut after = (0, 0);
        if let Some(end) = seq.closing {
            for state in levels[usize::from(end)..=level].iter().rev() {
                if state.top.0 > after.0 {
                    after = state.top;
                }
            }
        }
        p.article_list = Some(Box::new(list::Article {
            face: if p.composition.italic_label {
                fonts.italic_face(size / PT).unwrap_or(face)
            } else {
                face
            },
            size,
            left,
            before,
            after,
            last: seq.last,
        }));
    }
}

#[test]
fn enumitem_lengths_follow_the_body_even_with_an_upright_label() {
    let (normal, italics) = Sequence::in_body("(a) 1 2 0.25 false 0.4").unwrap();
    assert!(!italics);
    let (adjusted, italics) = Sequence::in_body("italic 1.1 (a) 1 2 0.25 false 0.4").unwrap();
    assert!(italics);
    let (upright, italics) = Sequence::in_body("upright-body 1.1 (a) 1 2 0.25 false 0.4").unwrap();
    assert!(!italics && upright == adjusted);
    for (a, b) in [
        (upright.margin, normal.margin),
        (upright.spacing, normal.spacing),
        (upright.around, normal.around),
    ] {
        assert_eq!(a.unwrap().bp(1.), b.unwrap().bp(1.) * 1.1);
    }
    for quad in ["0", "2.1", "NaN", ""] {
        assert!(Sequence::in_body(&format!("italic {quad} (a) 1 2 0.25 false 0.4")).is_err());
    }
}

#[test]
fn point_lengths_do_not_scale_with_the_list_body() {
    let (group, italic) = Sequence::in_body("italic 1.1 ams 1 2 3pt false 5pt").unwrap();
    assert!(italic);
    for em in [8., 10.95, 12.] {
        assert_eq!(group.margin.unwrap().bp(em), 2.2 * em);
        assert_eq!(group.spacing.unwrap().bp(em), 3. * PT);
        assert_eq!(group.top(em, 8.), 5. * PT);
    }
    assert_eq!(group.around.unwrap().to_string(), "5pt");
    let (_, _, zero) = Sequence::read("ams 1 0pt -1 false 0pt").unwrap();
    assert_eq!(zero.margin, Some(ListLength::Pt(0.)));
    assert_eq!(zero.top(11., 4.), 0.);
    for bad in ["NaNpt", "infpt", "-1pt", "501pt", "1ptpt"] {
        assert!(Sequence::read(&format!("ams 1 0 {bad} false")).is_err());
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
