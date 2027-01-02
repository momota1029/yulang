//! Page policy for the mixed renderer. The line breaker uses full
//! width before the column marker and for spanning panels, and one column
//! otherwise. Only painting and destinations use the parity.
pub use super::super::words::Patterns as HyphenPatterns;
use super::{Error, Settings};

/// The Japanese metrics used with an AMS article. Both formats keep
/// the AMS paper, heading, baseline and page-breaking rules.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ArticleJapanese {
    Ptex,
    Uptex,
}

impl ArticleJapanese {
    pub fn parse(value: &str) -> Result<Self, &'static str> {
        match value {
            "platex" => Ok(Self::Ptex),
            "uplatex" => Ok(Self::Uptex),
            _ => Err("unknown AMS Japanese engine"),
        }
    }

    pub fn engine(self) -> &'static str {
        match self {
            Self::Ptex => "platex",
            Self::Uptex => "uplatex",
        }
    }
}

/// A signed change to one page goal, before the next paragraph.
/// Keep the two units separate until the current baseline is known.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct PageAdjustment {
    pub compact: bool,
    pub lines: f32,
    pub points: f32,
}

impl PageAdjustment {
    pub fn parse(spec: &str) -> Result<Self, &'static str> {
        let mut words = spec.split_ascii_whitespace();
        let compact = match words.next() {
            Some("normal") => false,
            Some("compact") => true,
            _ => return Err("invalid page adjustment mode"),
        };
        let mut length = |bound| {
            words
                .next()
                .and_then(|s| s.parse::<f32>().ok())
                .filter(|n| n.abs() <= bound)
                .ok_or("invalid page adjustment")
        };
        let lines = length(1024.)?;
        let points = length(8191.)?;
        if words.next().is_some() {
            return Err("extra page adjustment fields");
        }
        Ok(Self {
            compact,
            lines,
            points,
        })
    }
}

#[derive(Clone, Copy)]
pub struct Columns {
    pub start: usize,
    pub gutter: f32,
    pub before: u32,
}

/// Exact measure in points, before subtracting rounded page margins.
/// Ascent is the fraction of a text em above the baseline, in thousandths.
#[derive(Clone, Copy, PartialEq)]
pub struct TextFrame {
    pub width: u32,
    pub height: u32,
    pub ascent: u16,
    pub trim_open: bool,
}

/// Native page composition chosen by the document class. Independent of
/// the running head, the paper dimensions and the available fonts.
#[derive(Clone, Copy, PartialEq, Eq, Default)]
pub enum PageStyle {
    #[default]
    Standard,
    AmsArticle,
    Beamer,
}

/// AMS lengths in thousandths of a TeX point, before page scaling.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CaptionSettings {
    pub indent: u32,
    pub above: u32,
    pub below: u32,
}

impl Default for CaptionSettings {
    fn default() -> Self {
        Self {
            indent: 36_000,
            above: 12_000,
            below: 12_000,
        }
    }
}

impl CaptionSettings {
    pub fn parse(field: &str) -> Result<Self, &'static str> {
        let mut parts = field.split(',');
        let mut length = || {
            parts
                .next()
                .and_then(|part| part.parse::<f64>().ok())
                .filter(|v| (0.0..=120.).contains(v))
                .map(|v| (v * 1000.).round() as u32)
                .ok_or("invalid AMS caption length")
        };
        let result = Self {
            indent: length()?,
            above: length()?,
            below: length()?,
        };
        if parts.next().is_some() {
            return Err("unexpected AMS caption length");
        }
        Ok(result)
    }
}

/// Literal overrides in thousandths of a TeX point. The class owns
/// the stretch and shrink of a skip only when its value is absent.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct FloatSettings {
    pub in_text: Option<u32>,
    pub text_float: Option<u32>,
    pub between: Option<u32>,
}

impl FloatSettings {
    pub fn parse(field: &str) -> Result<Self, &'static str> {
        let mut parts = field.split(',');
        let mut length = || match parts.next().and_then(|v| v.parse::<f64>().ok()) {
            Some(-1.) => Ok(None),
            Some(v) if (0.0..=120.).contains(&v) => Ok(Some((v * 1000.).round() as u32)),
            _ => Err("invalid AMS float separation"),
        };
        let result = Self {
            in_text: length()?,
            text_float: length()?,
            between: length()?,
        };
        if parts.next().is_some() {
            return Err("unexpected AMS float separation");
        }
        Ok(result)
    }
}

/// The document class still owns its fonts, counters and margins.
/// The two searches may be changed independently of that class.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum BreakAlgorithm {
    #[default]
    Yumark,
    Tex,
}

/// Optical margin adjustment and text expansion are independent. Old
/// print streams have neither. Math boxes keep their own dimensions.
#[derive(Default, Clone, Copy, Debug, PartialEq, Eq)]
pub struct Microtype {
    pub protrusion: bool,
    pub expansion: bool,
}

impl Microtype {
    pub fn parse(field: Option<&str>) -> Result<Self, &'static str> {
        match field {
            None => Ok(Self::default()),
            Some("microtype") => Ok(Self {
                protrusion: true,
                expansion: true,
            }),
            Some("protrusion") => Ok(Self {
                protrusion: true,
                expansion: false,
            }),
            Some("expansion") => Ok(Self {
                protrusion: false,
                expansion: true,
            }),
            _ => Err("invalid optical spacing mode"),
        }
    }
}

/// Costs at the first and last internal line boundaries of a paragraph.
/// A two-line paragraph has just one boundary and pays both costs.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ParagraphPenalties {
    pub club: i32,
    pub widow: i32,
    pub display_widow: i32,
}

impl ParagraphPenalties {
    pub const LATEX: Self = Self {
        club: 150,
        widow: 150,
        display_widow: 50,
    };
    pub const AMS: Self = Self {
        club: 10_000,
        widow: 10_000,
        display_widow: 50,
    };
    pub const PAIRS: Self = Self {
        display_widow: 10_000,
        ..Self::AMS
    };

    pub fn parse(field: &str) -> Result<Self, &'static str> {
        let mut fields = field.split(',');
        let mut cost = || {
            fields
                .next()
                .and_then(|n| n.parse::<i32>().ok())
                .filter(|n| (-9_999..=10_000).contains(n))
                .ok_or("invalid paragraph penalty")
        };
        let settings = Self {
            club: cost()?,
            widow: cost()?,
            display_widow: cost()?,
        };
        if fields.next().is_some() {
            return Err("extra paragraph penalty");
        }
        Ok(settings)
    }
}

/// Last resort when the final pass would lose every feasible line.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Overfull {
    Auto,
    Tex,
    Reflow,
}

/// Additive costs in Yumark's English paragraph search. The consecutive
/// value replaces the ordinary hyphen cost after another divided word.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LineBalance {
    pub line: u32,
    pub hyphen: u32,
    pub consecutive: u32,
}

impl LineBalance {
    pub const YUMARK: Self = Self {
        line: 100,
        hyphen: 100,
        consecutive: 650,
    };

    pub fn parse(field: &str) -> Result<Self, &'static str> {
        let mut fields = field.split(',');
        let mut cost = || {
            fields
                .next()
                .and_then(|v| v.parse::<u32>().ok())
                .filter(|v| *v <= 100_000_000)
                .ok_or("invalid line balance")
        };
        let balance = Self {
            line: cost()?,
            hyphen: cost()?,
            consecutive: cost()?,
        };
        if fields.next().is_some() {
            return Err("extra line balance setting");
        }
        Ok(balance)
    }
}

/// Costs of the paragraph searches, independent of the page builder.
/// The first pass excludes automatic hyphens. A negative pretolerance
/// skips that pass. A break penalty of 10000 forbids its break.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LineSettings {
    pub pretolerance: i32,
    pub tolerance: i32,
    pub line: i32,
    pub hyphen: i32,
    pub explicit_hyphen: i32,
    pub relation: i32,
    pub binary: i32,
    pub adjacent: i32,
    pub double_hyphen: i32,
    pub final_hyphen: i32,
    pub overfull: Overfull,
    /// None inherits the document's display rules. A number may move
    /// off the line independently of a break in the formula itself.
    pub display_breaks: Option<BreakAlgorithm>,
    pub hyphen_patterns: HyphenPatterns,
    pub balance: LineBalance,
    /// Maximum consecutive lines ending in a divided word. Independent
    /// of the charge for a hyphen and the ban on breaking a page there.
    pub hyphen_limit: Option<u32>,
}

impl Default for LineSettings {
    fn default() -> Self {
        Self::LATEX
    }
}

impl LineSettings {
    // latex.ltx, "parameters".
    pub const LATEX: Self = Self {
        pretolerance: 100,
        tolerance: 200,
        line: 10,
        hyphen: 50,
        explicit_hyphen: 50,
        relation: 500,
        binary: 700,
        adjacent: 10_000,
        double_hyphen: 10_000,
        final_hyphen: 5_000,
        overfull: Overfull::Auto,
        display_breaks: None,
        hyphen_patterns: HyphenPatterns::Auto,
        balance: LineBalance::YUMARK,
        hyphen_limit: None,
    };

    pub fn parse(field: &str) -> Result<Self, &'static str> {
        let mut fields = field.split(',');
        let mut read = |range: std::ops::RangeInclusive<i32>| {
            fields
                .next()
                .and_then(|n| n.parse().ok())
                .filter(|n| range.contains(n))
                .ok_or("invalid line break setting")
        };
        let settings = Self {
            pretolerance: read(-1..=10_000)?,
            tolerance: read(0..=10_000)?,
            line: read(-9_999..=10_000)?,
            hyphen: read(-9_999..=10_000)?,
            explicit_hyphen: read(-9_999..=10_000)?,
            relation: read(-9_999..=10_000)?,
            binary: read(-9_999..=10_000)?,
            adjacent: read(-100_000_000..=100_000_000)?,
            double_hyphen: read(-100_000_000..=100_000_000)?,
            final_hyphen: read(-100_000_000..=100_000_000)?,
            overfull: Overfull::Auto,
            display_breaks: None,
            hyphen_patterns: HyphenPatterns::Auto,
            balance: LineBalance::YUMARK,
            hyphen_limit: None,
        };
        if fields.next().is_some() {
            return Err("extra line break setting");
        }
        Ok(settings)
    }
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub struct BreakPolicy {
    pub lines: BreakAlgorithm,
    pub pages: BreakAlgorithm,
    /// Page penalty after a line ending in a divided word. 10000 binds
    /// the next line. This is independent of the line hyphenation cost.
    pub broken_penalty: i32,
    /// None retains the document class's policy for older print streams.
    pub paragraphs: Option<ParagraphPenalties>,
    pub line_settings: LineSettings,
    pub ragged_bottom: bool,
    /// Extra stretch available on the emergency line-breaking pass, in em.
    pub emergency_stretch: f32,
    pub microtype: Microtype,
}

impl Default for BreakPolicy {
    fn default() -> Self {
        Self {
            lines: BreakAlgorithm::Yumark,
            pages: BreakAlgorithm::Yumark,
            ..Self::TEX
        }
    }
}

impl BreakPolicy {
    pub const TEX: Self = Self {
        lines: BreakAlgorithm::Tex,
        pages: BreakAlgorithm::Tex,
        broken_penalty: 10_000,
        paragraphs: None,
        line_settings: LineSettings::LATEX,
        ragged_bottom: false,
        emergency_stretch: 0.,
        microtype: Microtype {
            protrusion: false,
            expansion: false,
        },
    };

    /// The first version of the paper and LaTeX streams used booleans.
    pub fn parse_broken_penalty(field: &str) -> Option<i32> {
        match field {
            "true" => Some(0),
            "false" => Some(10_000),
            s => s.parse().ok().filter(|n| (-9_999..=10_000).contains(n)),
        }
    }
}

pub struct Book {
    pub page_adjustments: Vec<(usize, PageAdjustment)>,
    pub floats: FloatSettings,
    pub composition: Option<super::japanese::PageStyle>,
    pub slide_guide: Option<String>,
    pub article_guide: Option<String>,
    pub style: PageStyle,
    /// Use Latin Modern text metrics for the AMS article and running heads.
    pub lmodern: bool,
    /// None uses the class default, also for older print streams.
    pub breaks: Option<BreakPolicy>,
    pub frame: Option<TextFrame>,
    pub columns: Option<Columns>,
    /// margin_x is the binding margin and margin_y is the top margin.
    pub settings: Settings,
    pub outside: f32,
    pub bottom: f32,
    pub first: u32,
    pub verso: Head,
    pub recto: Head,
    pub position: Folio,
    pub prefix: String,
    pub suffix: String,
    pub hide_first_head: bool,
    pub hide_first_folio: bool,
}

pub enum Head {
    Off,
    Fixed(String),
    Chapter,
    Section,
}

#[derive(Clone, Copy)]
pub enum Folio {
    Left,
    Center,
    Right,
    Inside,
    Outside,
    /// Center the first folio below the text, then use outer running folios.
    Running(usize),
}

#[derive(Clone, PartialEq)]
pub enum Heading {
    Chapter(String),
    Section(String),
}

impl Book {
    pub fn symmetric(settings: Settings) -> Self {
        let title = || {
            settings
                .running_title
                .clone()
                .map_or(Head::Off, Head::Fixed)
        };
        Self {
            page_adjustments: Vec::new(),
            composition: None,
            floats: FloatSettings::default(),
            slide_guide: None,
            article_guide: None,
            style: PageStyle::Standard,
            breaks: None,
            lmodern: false,
            frame: None,
            columns: None,
            outside: settings.margin_x,
            bottom: settings.margin_y,
            first: 1,
            verso: title(),
            recto: title(),
            settings,
            position: Folio::Right,
            prefix: String::new(),
            suffix: String::new(),
            hide_first_head: false,
            hide_first_folio: false,
        }
    }

    pub(super) fn policy(&self) -> BreakPolicy {
        self.breaks.unwrap_or_else(|| match self.style {
            PageStyle::AmsArticle => BreakPolicy::TEX,
            _ => BreakPolicy::default(),
        })
    }

    /// Left edges by page parity, body width and lower edge, in points.
    /// The Wasm preview is compiled as a separate adapter crate.
    #[doc(hidden)]
    pub fn preview_area(&self) -> ([f32; 2], f32, f32) {
        (
            [self.left(0), self.left(1)],
            self.width() as f32,
            self.settings.margin_y + self.height(),
        )
    }

    pub(crate) fn width(&self) -> f64 {
        if let Some(js) = &self.composition {
            if js.ptex_computer_modern()
                && let Some(w) = js.scanned_width
            {
                return w;
            }
            return f64::from(js.width);
        }
        self.frame.map_or_else(
            || {
                f64::from(self.settings.width)
                    - f64::from(self.settings.margin_x)
                    - f64::from(self.outside)
            },
            |f| {
                if self.style == PageStyle::AmsArticle {
                    f64::from(self.settings.width)
                        - f64::from(self.settings.margin_x)
                        - f64::from(self.outside)
                } else {
                    f64::from(f.width)
                }
            },
        )
    }

    pub(crate) fn height(&self) -> f32 {
        if let Some(js) = &self.composition {
            return js.height;
        }
        self.frame.map_or_else(
            || self.settings.height - (self.settings.margin_y + self.bottom),
            |f| {
                if self.style == PageStyle::AmsArticle {
                    self.settings.height - (self.settings.margin_y + self.bottom)
                } else {
                    f.height as f32
                }
            },
        )
    }

    pub(super) fn validate(&self) -> Result<(), Error> {
        if let Some(js) = &self.composition {
            js.validate(self)?;
        } else if let Some(f) = self.frame {
            let s = &self.settings;
            // Margins travel through the PDF backend as single precision points.
            let fits = |paper: f32, near: f32, body: u32, far: f32| {
                // The AMS frame stores the nearest whole-point grid;
                // its margins carry the exact TeX measure in PDF points.
                let tolerance = if self.style == PageStyle::AmsArticle {
                    0.501
                } else {
                    0.002
                };
                (near + body as f32 + far - paper).abs() <= tolerance
            };
            if !(1..1000).contains(&f.ascent)
                || !fits(s.width, s.margin_x, f.width, self.outside)
                || !fits(s.height, s.margin_y, f.height, self.bottom)
                || self.height() < s.size
            {
                return Err(Error::Geometry);
            }
        }
        if !self.outside.is_finite()
            || self.outside < 0.
            || !self.bottom.is_finite()
            || self.bottom < 0.
            || self.height() <= 0.
            || self.width() <= 0.
        {
            return Err(Error::Geometry);
        }
        Ok(())
    }

    pub(super) fn number(&self, index: usize) -> u64 {
        u64::from(self.first) + index as u64
    }

    pub(crate) fn left(&self, index: usize) -> f32 {
        if self.number(index) % 2 == 1 {
            self.settings.margin_x
        } else if let Some(js) = &self.composition {
            js.even
        } else {
            self.outside
        }
    }

    /// Default ink clearance used by both native and preview publishers.
    pub fn line_clearance(&self) -> f32 {
        if self.style == PageStyle::AmsArticle {
            // amsart sets both lineskip and lineskiplimit to one TeX
            // point. Use the page breaker's grid before the minimum
            // clearance is rounded up, independently of the folio.
            super::tex_pitch(1_000) as f32 / 1_000.
        } else if matches!(self.position, Folio::Running(_)) {
            1.
        } else {
            2.
        }
    }

    pub(super) fn head(&self, index: usize) -> &Head {
        if index == 0 && self.hide_first_head {
            &Head::Off
        } else if self.number(index) % 2 == 1 {
            &self.recto
        } else {
            &self.verso
        }
    }

    pub(super) fn folio(&self, index: usize) -> Option<(String, f32)> {
        if !self.settings.folios || (index == 0 && self.hide_first_folio) {
            return None;
        }
        let n = self.number(index);
        let align = match self.position {
            Folio::Left => 0.,
            Folio::Center => 0.5,
            Folio::Right => 1.,
            Folio::Running(_) if index == 0 => 0.5,
            Folio::Outside | Folio::Running(_) => (n % 2) as f32,
            Folio::Inside => 1. - (n % 2) as f32,
        };
        Some((format!("{}{n}{}", self.prefix, self.suffix), align))
    }
}

#[derive(Default, Clone, Copy)]
pub(super) struct Titles<'a> {
    chapter: Option<&'a str>,
    section: Option<&'a str>,
}

impl<'a> Titles<'a> {
    /// Show the first chapter on this page and its first section. Carry
    /// the final pair to the next page, even on a page without a header.
    pub fn advance(&mut self, marks: impl Iterator<Item = &'a Heading>) -> Self {
        let mut shown = *self;
        let mut chapters = 0;
        let mut section_seen = false;
        for mark in marks {
            match mark {
                Heading::Chapter(text) => {
                    chapters += 1;
                    self.chapter = Some(text);
                    self.section = None;
                    if chapters == 1 {
                        shown = *self;
                        section_seen = false;
                    }
                }
                Heading::Section(text) => {
                    self.section = Some(text);
                    if chapters <= 1 && !section_seen {
                        shown.section = Some(text);
                        section_seen = true;
                    }
                }
            }
        }
        shown
    }

    pub fn pick(&self, head: &'a Head) -> Option<&'a str> {
        match head {
            Head::Off => None,
            Head::Fixed(text) => Some(text),
            Head::Chapter => self.chapter,
            Head::Section => self.section,
        }
    }
}

/// Keep short titles legible when even a reduced running head would
/// cover the folio. Only the painted copy is abbreviated. Prefer a word
/// boundary and never split a combining sequence in an unspaced title.
pub(super) fn abbreviate(text: &str, fraction: f32) -> String {
    use unicode_segmentation::UnicodeSegmentation;
    let budget = ((text.len() as f32 * fraction) as usize).saturating_sub(3);
    let end = text
        .grapheme_indices(true)
        .map(|(offset, _)| offset)
        .take_while(|&i| i <= budget)
        .last()
        .unwrap_or_default();
    let prefix = &text[..end];
    let limit = prefix
        .rfind(char::is_whitespace)
        .filter(|i| *i > end / 2)
        .unwrap_or(end);
    let short = prefix[..limit].trim_end_matches([' ', ',', '.', '-', ';']);
    format!("{short}...")
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn ams_line_clearance_uses_tex_points_even_without_running_folios() {
        let mut book = Book::symmetric(Settings::default());
        assert_eq!(book.line_clearance(), 2.);
        book.position = Folio::Running(0);
        assert_eq!(book.line_clearance(), 1.);
        book.style = PageStyle::AmsArticle;
        for position in [Folio::Running(0), Folio::Center] {
            book.position = position;
            assert_eq!((book.line_clearance() * 1_000.).ceil(), 996.);
        }
    }

    #[test]
    fn running_head_omission_respects_words_and_graphemes() {
        assert_eq!(abbreviate("ADA, EVE, AND LEE", 0.75), "ADA, EVE...");
        assert_eq!(abbreviate("A\u{301}BCD1234567", 0.4), "...");
        assert_eq!(abbreviate("長い題名の一部", 0.45), "長い...");
    }

    #[test]
    fn an_exact_measure_must_agree_with_the_stock_and_margins() {
        let mut book = Book::symmetric(Settings {
            width: 595.276,
            height: 841.89,
            margin_x: 87.638,
            margin_y: 101.445,
            size: 10.,
            leading: 17.,
            ..Settings::default()
        });
        let frame = TextFrame {
            width: 420,
            height: 639,
            ascent: 880,
            trim_open: true,
        };
        book.frame = Some(frame);
        book.validate().unwrap();
        assert_eq!((book.width(), book.height()), (420., 639.));
        for invalid in [
            TextFrame {
                width: 421,
                ..frame
            },
            TextFrame {
                height: 640,
                ..frame
            },
            TextFrame {
                ascent: 1001,
                ..frame
            },
        ] {
            book.frame = Some(invalid);
            assert!(matches!(book.validate(), Err(Error::Geometry)));
        }
    }

    #[test]
    fn display_overhang_uses_the_smaller_margin_on_both_faces() {
        use super::super::japanese::{display_margin, display_shift, table_margin};
        let mut book = Book::symmetric(Settings {
            width: 612.,
            margin_x: 72.,
            size: 11.,
            ..Settings::default()
        });
        book.outside = 32.;
        assert_eq!(display_margin(&book), 0.);
        assert_eq!(display_shift(&book), 0.);
        book.style = PageStyle::AmsArticle;
        for first in [1, 2] {
            book.first = first;
            assert_eq!(display_margin(&book), 21.);
            assert_eq!(display_shift(&book), 11.);
            assert_eq!(table_margin(&book), 21.);
        }
        let mut policy = BreakPolicy::TEX;
        policy.line_settings.overfull = Overfull::Tex;
        book.breaks = Some(policy);
        for first in [1, 2] {
            book.first = first;
            assert_eq!(display_margin(&book), 32.);
            assert_eq!(display_shift(&book), 0.);
            assert_eq!(table_margin(&book), 21.);
        }
        policy.line_settings.display_breaks = Some(BreakAlgorithm::Yumark);
        book.breaks = Some(policy);
        assert_eq!(display_margin(&book), 0.);
        assert_eq!(display_shift(&book), 0.);
        policy.line_settings.overfull = Overfull::Auto;
        policy.lines = BreakAlgorithm::Yumark;
        policy.line_settings.display_breaks = Some(BreakAlgorithm::Tex);
        book.breaks = Some(policy);
        assert_eq!(display_margin(&book), 21.);
        book.settings.margin_x = 15.;
        for first in [1, 2] {
            book.first = first;
            assert_eq!(display_margin(&book), 4.);
            assert_eq!(display_shift(&book), 4.);
        }
        book.settings.margin_x = 8.;
        assert_eq!(display_margin(&book), 0.);
        assert_eq!(display_shift(&book), 0.);
        policy.line_settings.overfull = Overfull::Tex;
        book.breaks = Some(policy);
        assert_eq!(display_margin(&book), 8.);
        assert_eq!(table_margin(&book), 0.);
        book.settings.margin_x = 72.;
        policy.line_settings.overfull = Overfull::Auto;
        book.breaks = Some(policy);
        book.columns = Some(Columns {
            start: 0,
            gutter: 12.,
            before: 0,
        });
        assert_eq!(display_margin(&book), 0.);
        assert_eq!(display_shift(&book), 0.);
    }

    #[test]
    fn page_numbers_determine_both_binding_and_folio_alignment() {
        let mut book = Book::symmetric(Settings::default());
        book.first = 2;
        book.outside = 32.;
        assert_eq!((book.left(0), book.left(1)), (32., 48.));
        for (pos, even, odd) in [
            (Folio::Left, 0., 0.),
            (Folio::Right, 1., 1.),
            (Folio::Center, 0.5, 0.5),
            (Folio::Outside, 0., 1.),
            (Folio::Inside, 1., 0.),
        ] {
            book.position = pos;
            assert_eq!(book.folio(0), Some(("2".into(), even)));
            assert_eq!(book.folio(1), Some(("3".into(), odd)));
        }
        book.verso = Head::Chapter;
        book.hide_first_head = true;
        assert!(matches!(book.head(0), Head::Off));
        assert!(book.folio(0).is_some());
        book.hide_first_head = false;
        book.hide_first_folio = true;
        assert!(matches!(book.head(0), Head::Chapter));
        assert_eq!(book.folio(0), None);
        assert_eq!(book.folio(1), Some(("3".into(), 0.)));
    }

    #[test]
    fn the_running_pair_stays_in_one_chapter_and_the_last_pair_carries() {
        let marks = [
            Heading::Chapter("A".into()),
            Heading::Section("one".into()),
            Heading::Section("two".into()),
            Heading::Chapter("B".into()),
            Heading::Section("three".into()),
        ];
        let mut state = Titles::default();
        let shown = state.advance(marks.iter());
        assert_eq!(shown.pick(&Head::Chapter), Some("A"));
        assert_eq!(shown.pick(&Head::Section), Some("one"));
        let next = state.advance(std::iter::empty());
        assert_eq!(next.pick(&Head::Chapter), Some("B"));
        assert_eq!(next.pick(&Head::Section), Some("three"));
        let reset = state.advance(marks[..1].iter());
        assert_eq!(reset.pick(&Head::Section), None);
    }
}
