//! Horizontal jsclasses composition. The scene carries dimensions in PDF
//! points and names only on structural spans. Typesetting, preview, anchors,
//! and the PDF all use the same editable text runs and line boxes.
use super::{Alignment, Content, Error, NonZeroU32, Paragraph, Row, Run, book::Book};
use std::collections::BTreeMap;
mod columns;
pub(super) mod decoration;
mod floats;
mod folios;
pub(super) use folios::roman;
pub(super) mod formula_index;
pub(super) use folios::Folios;
pub(super) mod graph;
pub(super) mod guide;
mod headings;
pub(super) mod horizontal;
mod items;
mod listing;
mod marks;
pub(super) mod parallel;
pub(super) mod ptex;
mod settings;
pub(super) mod table;
mod vertical;
pub use settings::PageStyle;

/// Only an explicit overfull="tex" lets single displays use the last
/// em. Tables retain the usual inset. Both faces of the sheet must fit.
pub(super) fn display_margin(book: &Book) -> f32 {
    outer_margin(
        book,
        book.policy().line_settings.overfull == super::book::Overfull::Tex,
    )
}

// The display-break policy is independent of inline math. On a facing
// spread the same paragraph must have a full em to spare on either page.
pub(super) fn inline_margin(book: &Book) -> Option<f32> {
    let js = book.composition.as_ref()?;
    if book.policy().line_settings.overfull != super::book::Overfull::Auto
        || book.columns.is_some()
        || js.columns
        || js.custom
        || js.xe != 0
    {
        return None;
    }
    let (_, right, em) = page_insets(book, js.em);
    Some((right - em).max(0.))
}

pub(super) fn table_margin(book: &Book) -> f32 {
    table::margin(
        book.policy().line_settings.overfull,
        outer_margin(book, false),
    )
}

/// At most one em of movement, only in automatic mode. Even when the
/// two faces have different origins the same row must fit either face.
pub(super) fn display_shift(book: &Book) -> f32 {
    if book.policy().line_settings.overfull != super::book::Overfull::Auto {
        return 0.;
    }
    let Some((left, right, em)) = paper_margins(book) else {
        return 0.;
    };
    if right < em {
        0.
    } else {
        (left - em).max(0.).min(em)
    }
}

fn outer_margin(book: &Book, to_edge: bool) -> f32 {
    let Some((_, right, em)) = paper_margins(book) else {
        return 0.;
    };
    let inset = if to_edge { 0. } else { em };
    (right - inset).max(0.)
}

fn paper_margins(book: &Book) -> Option<(f32, f32, f32)> {
    use super::book::BreakAlgorithm;
    if book.columns.is_some() {
        return None;
    }
    let policy = book.policy();
    let choice = policy.line_settings.display_breaks;
    let em = match &book.composition {
        Some(js) => {
            if js.columns
                || (js.custom || js.xe > 0 && js.article_font.is_none()) && choice.is_none()
                || choice == Some(BreakAlgorithm::Yumark)
            {
                return None;
            }
            js.em
        }
        None if choice.unwrap_or(policy.lines) == BreakAlgorithm::Tex => book.settings.size,
        None => return None,
    };
    Some(page_insets(book, em))
}

fn page_insets(book: &Book, em: f32) -> (f32, f32, f32) {
    let a = book.left(0);
    let b = book.left(1);
    (
        a.min(b),
        book.settings.width - a.max(b) - book.width() as f32,
        em,
    )
}

// Vector diagrams and tables have their own geometry. A manuscript can
// use either without selecting Japanese fonts, line breaks or folios.
pub(super) struct PanelMetrics {
    width: f32,
    table_margin: f32,
    tex_point: f32,
    height: f32,
    leading: f32,
    em: f32,
    columns: bool,
    gutter: f32,
}

impl PanelMetrics {
    pub(super) fn for_book(book: &Book, paragraphs: &[Paragraph]) -> Option<Self> {
        let table_margin = table_margin(book);
        if let Some(js) = &book.composition {
            return Some(Self {
                width: js.width,
                table_margin,
                tex_point: js.tex_point(),
                height: js.height,
                leading: js.leading,
                em: js.em,
                columns: js.columns,
                gutter: js.gutter,
            });
        }
        paragraphs
            .iter()
            .any(|p| p.composition.cell.is_some() || p.composition.label.is_some())
            .then(|| Self {
                width: book.width() as f32,
                table_margin,
                tex_point: PT,
                height: book.height() as f32,
                leading: book.settings.leading,
                em: book.settings.size,
                columns: book.columns.is_some(),
                gutter: book.columns.map_or(0., |c| c.gutter),
            })
    }
}

// The document writer reads the same bounded numeric format as the PDF
// compositor. No input field is interpreted as a TeX command.
pub mod imported {
    pub use super::formula_index::Columns as FormulaIndex;
    pub use super::graph::{Node, Path, Pen, Position, Tip, diagram, diagram_at_magnification};
    pub use super::headings::{HeadingStyle, heading_style};
    pub use super::items::{ListLength, ListSpec, Sequence};
    pub use super::listing::Margins as ListingMargins;
    pub use super::parallel::PaneSpec;
    pub use super::table::{
        CellLayout, Col, Rule, Spec, ams_dimensions as ams_table_dimensions, table,
    };

    /// Fractions of the line for the page and symbol columns, then
    /// the terminal locator in em. All three are in thousandths.
    pub fn index_columns(text: &str) -> Result<[u16; 3], &'static str> {
        let mut fields = text.split_ascii_whitespace();
        let mut next = |limit| {
            fields
                .next()
                .and_then(|s| s.parse::<u16>().ok())
                .filter(|&v| v <= limit)
                .ok_or("invalid index column")
        };
        let tabs = [next(300)?, next(900)?, next(12000)?];
        if tabs[0] + tabs[1] >= 950 || fields.next().is_some() {
            return Err("invalid index layout");
        }
        Ok(tabs)
    }

    pub fn line_request(value: &str) -> Result<(&str, u16), &'static str> {
        let (mode, count) = value.split_once(' ').ok_or("missing line count")?;
        if !matches!(mode, "auto" | "exact" | "fill") {
            return Err("invalid line reservation");
        }
        let count = count
            .parse::<u16>()
            .ok()
            .filter(|n| (1..=1024).contains(n))
            .ok_or("invalid line count")?;
        Ok((mode, count))
    }

    // Standard classes' size10, size11 and size12 file tables. These
    // sizes change discretely, independently of the document's em.
    pub fn article_design(design: u8, n: u32) -> Option<f32> {
        let triple = match n {
            6 => [5., 6., 6.],
            7 => [7., 8., 8.],
            8 => [8., 9., 10.],
            9 => [9., 10., 10.95],
            10 => [10., 10.95, 12.],
            12 => [12., 12., 14.4],
            14 => [14.4, 14.4, 17.28],
            17 => [17.28, 17.28, 20.74],
            20 => [20.74, 20.74, 24.88],
            22 => [24.88; 3],
            _ => return None,
        };
        let i = usize::from(design.checked_sub(10)?);
        Some(*triple.get(i)? * super::PT)
    }
    /// Baselines from article.cls size10, size11 and size12, including
    /// the document's line spread. Class sizes change in discrete steps.
    pub fn article_pitch(design: u8, size: u8, leading: f32) -> Option<f32> {
        let i = usize::from(design.checked_sub(10)?);
        let normal = [12., 13.6, 14.5];
        let triple = match size {
            6 => [6., 7., 7.],
            7 => [8., 9.5, 9.5],
            8 => [9.5, 11., 12.],
            9 => [11., 12., 13.6],
            10 => normal,
            12 => [14., 14., 18.],
            14 => [18., 18., 22.],
            17 => [22., 22., 25.],
            20 => [25., 25., 30.],
            22 => [30.; 3],
            _ => return None,
        };
        Some(leading * (triple.get(i)? / normal[i]))
    }

    /// Article font size and baseline distance in PDF points.
    pub fn dimensions(size: u8, em: f32, leading: f32) -> (f32, f32) {
        let (factor, pitch) = super::relative_size(size);
        (factor * em, pitch * leading / 16.)
    }
}

#[derive(Clone, Copy, Default, PartialEq, Debug)]
enum Role {
    #[default]
    Body,
    Entry,
    Cell,
    Node,
    Index,
    Claim,
    Statement,
    Caption,
    PlainCaption,
    ArticleCaption,
    LongCaption,
    Center,
    Quote,
    Unit,
    Headline,
    Rule,
    Sub,
    Picture,
    Box,
    Display,
    Title,
    Subtitle,
    Author,
    Date,
    Abstract,
    SummaryTitle,
    Summary,
    SummaryColumn,
    Part,
    Chapter,
    Section,
    Subsection,
    SmallSection,
}

#[derive(Clone, Copy, PartialEq)]
enum Matter {
    Front,
    Main,
    Back,
}

// jsclasses measures the inset and number box independently, in zw.
// Resolve both after the class and its magnification are known.
#[derive(Clone, Copy, PartialEq)]
struct ContentsLine {
    inset: f32,
    width: f32,
    primary: bool,
    part: bool,
    chapter: bool,
}

impl ContentsLine {
    fn read(spec: &str) -> Result<Self, &'static str> {
        let (inset, width, primary) = match spec {
            // Standard article.cls uses em and a bold Roman top level.
            // jsclasses measures the title stops in Japanese full widths.
            "plain part" | "article part" | "book part" => (0., 4., true),
            "plain 1" => (0., 1.5, true),
            "plain 2" => (1.5, 2.3, false),
            "plain 3" => (3.8, 3.2, false),
            "article 1" => (0., 4., true),
            "article 2" => (1., 3., false),
            "article 3" => (2., 4., false),
            "book chapter" => (0., 4.683, true),
            "book 1" => (1., 3.683, false),
            "book 2" => (4.683, 3.5, false),
            "book 3" => (8.183, 4.5, false),
            _ => return Err("invalid contents line"),
        };
        Ok(Self {
            inset,
            width,
            primary,
            part: spec.ends_with(" part"),
            chapter: spec == "book chapter",
        })
    }
}

/// Extra space between entries, evaluated at the bibliography's own
/// baseline skip. Keep the unit intact for a subsequent LaTeX export.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum BibliographyGap {
    Points(f32),
    Lines(f32),
}

impl BibliographyGap {
    pub fn parse(text: &str) -> Result<Self, &'static str> {
        let lines = text.strip_suffix("lines");
        let n = lines
            .unwrap_or(text)
            .parse::<f32>()
            .ok()
            .filter(|v| (-72.0..=72.).contains(v))
            .ok_or("invalid bibliography item spacing")?;
        Ok(if lines.is_some() {
            Self::Lines(n)
        } else {
            Self::Points(n)
        })
    }

    fn resolve(self, pitch: u64, point: f32) -> f32 {
        match self {
            Self::Points(n) => n * point,
            Self::Lines(n) => n * (pitch as f32 / 1000.),
        }
    }
}

#[derive(Clone, Copy, PartialEq)]
enum TheoremGap {
    MilliEm(u16),
    HalfTopSep,
}

#[derive(Clone, Default, PartialEq)]
pub struct BlockStyle {
    contents: Option<ContentsLine>,
    // Alignment and whether this paragraph continues the same trivlist.
    flush: Option<(Alignment, bool)>,
    labelled_statement: bool,
    role: Role,
    lines: Vec<(usize, usize, marks::Line)>,
    pane: Option<parallel::Pane>,
    pairs: Vec<(parallel::Pair, usize)>,
    cell: Option<table::Cell>,
    label: Option<graph::Label>,
    item: Option<items::Item>,
    pub(super) inline_label_end: usize,
    // End of the right-aligned optional item label, and labelsep in
    // physical points. Unlike a deferred heading it keeps list spacing.
    pub(super) item_label: Option<(usize, f32)>,
    // A label wider than the margin protrudes on the left. Keep this
    // signed adjustment out of the nonnegative public glue format.
    pub(super) label_overhang: Option<(usize, f64)>,
    italic_label: bool,
    sequence: Option<items::Member>,
    list_group: bool,
    after_statement: bool,
    theorem_before: Option<TheoremGap>,
    theorem_after: Option<TheoremGap>,
    proof: Option<u32>,
    qed: Option<u16>,
    qed_row: bool,
    after_proof: Option<u32>,
    pub(super) enabled: bool,
    pub(super) ink_metrics: bool,
    pub(super) italic: Option<usize>,
    pub(super) mono: Option<super::Typewriter>,
    pub(super) italic_ends: Vec<usize>,
    pub(super) xe: bool,
    lua: bool,
    js_text: bool,
    js_colorbox_em: Option<f32>,
    ptex_article: bool,
    emergency_stretch: f32,
    pub(super) local_emergency_em: Option<f32>,
    // LuaTeX-ja's JFM allows the space after 。 to contract. Its
    // kanjiskip still uses the class size after an inline font change.
    lua_skip: Option<f32>,
    pub(super) tag: Option<(usize, f32, [u8; 3])>,
    pub(super) tag_script: Option<super::label::Script>,
    pub(super) tag_zw: f32,
    measure_tag: bool,
    pub(super) single_tag_skip: Option<f32>,
    pub(super) align_tag_skip: Option<f32>,
    front: Option<(u8, u8)>,
    // Grouped names use the article design size, or zero for the
    // class whose tabular and author font scale together.
    author_columns: Option<u8>,
    pub(super) float_start: bool,
    pub(super) float_end: bool,
    pub(super) float_top: Option<TopPlacement>,
    pub(super) float_here: bool,
    centered: bool,
    tied: bool,
    // First paragraph of the outermost samepage group. Adjacent
    // groups must still admit a break at their shared boundary.
    same_page: Option<usize>,
    body_change: Option<(u8, u32)>,
    end_size: Option<u8>,
    parskip: f32,
    class_parskip: bool,
    size: u8,
    tabs: Option<[u16; 3]>,
    entry: Option<formula_index::Part>,
    label_width: Option<f32>,
    number: String,
    mark: Option<String>,
    titles: Option<Box<decoration::Titles>>,
    matter: Option<Matter>,
    new_page: bool,
    clear_page: bool,
    runin: bool,
    runin_end: usize,
    noindent: bool,
    new_par: bool,
    quote_next: bool,
    article_quote: Option<items::Quote>,
    pub(super) ams_first: bool,
    mathpar: bool,
    ams_branches: bool,
    pub(super) ams_row: bool,
    // Some(true) starts a listing, Some(false) continues one.
    listing_line: Option<bool>,
    listing_title: Option<bool>,
    listing_margins: listing::Margins,
    pub(super) number_gap: Option<f32>,
    pub(super) tiny_roman: Option<usize>,
    starred: bool,
    short_rule: bool,
    bare_rule: bool,
    first_unit: bool,
    pub(super) need_lines: u16,
    // Body size when the space request was made. Zero inherits the
    // current size before any subsequent font changes on this block.
    need_size: u8,
    // The request includes skips already issued, not those below it.
    need_gap: i32,
    heading_style: Option<headings::HeadingStyle>,
    // Byte offset of the separator following a description label, and
    // the class's minimum space before its definition.
    term_end: Option<(usize, f32)>,
    exact_lines: bool,
    gap: i32,
    skip_flex: u32,
    // Vertical material already contributed before \newpage or \clearpage.
    before_break: Option<(u32, u32)>,
    cover: bool,
    cover_center: bool,
    fill_before: bool,
    bottom_gap: u64,
    page_style: Option<LocalStyle>,
    pub(super) side: Option<f32>,
    pub(super) left_only: bool,
    pub(super) hanging: bool,
    bib_sep: Option<BibliographyGap>,
    // Sample inside the brackets and the number of digits in an
    // automatic label. Zero digits denotes a left-aligned option.
    bib_label: Option<(Box<str>, u8)>,
    pub(super) quad: f32,
    pub(super) indent: Option<f32>,
}

#[derive(Clone, Copy, PartialEq)]
enum LocalStyle {
    Plain,
    Empty,
    Fancy,
}

#[derive(Clone, Copy, PartialEq)]
pub(super) struct InlineSpace {
    pub(super) byte: usize,
    pub(super) gap: super::MathBreak,
    pub(super) joined: bool,
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub(super) struct MathAdvance {
    pub(super) units: f32,
    carry: bool,
}

impl Paragraph {
    /// Only the outer edges of a flush environment contribute list glue.
    pub(super) fn flush_boundary(&self, previous: &Self) -> bool {
        match self.composition.flush {
            Some((_, next)) => !next,
            None => previous.composition.flush.is_some(),
        }
    }

    pub(super) fn article_heading(&self) -> bool {
        self.composition.enabled
            && self.block.align == Alignment::Justify
            && matches!(
                self.composition.role,
                Role::Section | Role::Subsection | Role::SmallSection
            )
    }

    pub(super) fn heading_label_end(&self) -> Option<usize> {
        let label = &self.composition.number;
        if label.is_empty() || !self.article_heading() {
            return None;
        }
        self.text.strip_prefix(label.as_str())?.strip_prefix('　')?;
        Some(label.len() + '　'.len_utf8())
    }

    /// List markers and the \@hangfrom box in article.cls are already
    /// packed when microtype adjusts the rest of the line. Neither their
    /// outer margins nor their character widths participate in that pass.
    pub(super) fn in_fixed_label(&self, byte: usize) -> bool {
        self.composition
            .item_label
            .is_some_and(|(end, _)| byte < end)
            || self.heading_label_end().is_some_and(|end| byte < end)
            || byte < self.article_label_end
    }

    /// Select horizontal math that can use the pTeX advances for drawing.
    /// Wrapped, tagged and inset displays have separate alignment rules.
    pub fn ptex_math(&self) -> bool {
        self.composition.ptex_article
            && !self.lmodern
            && self.composition.full_display()
            && (!self.display_math
                || self.block.align == Alignment::Center
                    && self.runs.len() == 1
                    && self.end_label.is_none()
                    && self.multline.is_empty()
                    && self.side_inset == 0
                    && self.composition.side.unwrap_or(0.) == 0.
                    && !self.composition.ams_row
                    && !self.composition.ams_first)
    }

    /// Recover sub-unit advances for TeX paragraph breaks and drawing.
    pub fn measure_inline_math(
        &mut self,
        style: &PageStyle,
        mut width: impl FnMut(super::Object, usize) -> Option<f32>,
    ) {
        self.measure_sized_math(style, |obj, design, _| width(obj, design))
    }

    /// The actual size in TeX points is needed to scale TFM fix_words.
    pub fn measure_sized_math(
        &mut self,
        style: &PageStyle,
        mut width: impl FnMut(super::Object, usize, f32) -> Option<f32>,
    ) {
        self.measure_dvi_math(style, |obj, design, size| {
            width(obj, design, size).map(|w| (w, false))
        })
    }

    /// The second result records a one-scaled-point carry from rounding
    /// a single glyph's advance in the DVI driver.
    pub fn measure_dvi_math(
        &mut self,
        style: &PageStyle,
        mut width: impl FnMut(super::Object, usize, f32) -> Option<(f32, bool)>,
    ) {
        if self.slide.is_some()
            || (style.xe != 0 && !style.ptex_article)
            || style.modern
            || style.lua
        {
            return;
        }
        if self.display_math && self.equation.is_none() && !self.ptex_math() {
            return;
        }
        let advances = self.inline_advances.get_or_insert_with(Default::default);
        let table_scale = self.composition.cell.map_or(1., table::Cell::scale);
        for run in &self.runs {
            let Content::Object(obj) = run.content else {
                continue;
            };
            // jsclasses has already applied magnification and any table
            // scaling to the run. Recover the unscaled optical design.
            let size = run.size.unwrap_or(style.em) / table_scale;
            let pt = if style.fixed_design {
                10. * size / style.em
            } else {
                size / PT
            };
            let design = [5.5, 6.5, 7.5, 8.5, 9.5, 11.5].partition_point(|&limit| pt >= limit);
            if let Some((w, carry)) = width(obj, design, pt)
                && w.is_finite()
                && w >= 0.
            {
                advances.insert(obj.id, MathAdvance { units: w, carry });
            }
        }
    }

    /// Use the same Roman script in an equation tag and in references
    /// in prose, even when fallback split the digits from the base.
    pub fn article_tag_script(&mut self, base: f32, face: usize, size: f32) {
        self.composition.tag_script = Some(super::label::Script { base, face, size });
    }

    /// Set the side and the optional Roman text face for an article tag.
    /// Math uses its own font regardless of this choice.
    pub fn article_tag(&mut self, left: bool, roman: Option<(usize, f32)>) {
        self.left_label = left;
        if let Some((face, size)) = roman {
            self.composition.tag = Some((face, size, [0; 3]));
            self.composition.tag_zw = 1.;
        }
    }

    /// Inline pieces use the same drawing leaves as the original formula.
    /// Keep the normal box when the engine does not supply a complete split.
    pub fn breakable_inline(
        &mut self,
        whole: super::Object,
        first: super::Object,
        rest: Vec<(super::MathBreak, super::Object)>,
        size: Option<f32>,
    ) {
        self.spaced_inline(whole, first, rest, size, &[]);
    }

    /// Like breakable_inline, with elastic but unbreakable boundaries.
    /// Each sorted index in joined refers to the gap before rest[index].
    pub fn spaced_inline(
        &mut self,
        whole: super::Object,
        first: super::Object,
        rest: Vec<(super::MathBreak, super::Object)>,
        size: Option<f32>,
        joined: &[usize],
    ) {
        let total = rest.iter().try_fold(first.width, |w, (cut, obj)| {
            w.checked_add(cut.space())?.checked_add(obj.width)
        });
        if total != Some(whole.width)
            || first.width == 0
            || rest.iter().any(|(_, obj)| obj.width == 0)
        {
            self.styled_inline_math(whole, size);
            return;
        }
        let mut previous = first;
        for (index, (gap, part)) in rest.into_iter().enumerate() {
            self.styled_object(previous, size);
            self.inline_cuts.push(InlineSpace {
                byte: self.text.len(),
                gap,
                joined: joined.binary_search(&index).is_ok(),
            });
            previous = part;
        }
        self.styled_inline_math(previous, size);
    }
}

impl BlockStyle {
    // \colorbox uses \fboxsep = 3\jsc@mpt in jsclasses, and 3pt in
    // article. It is independent of the local font or heading size.
    pub(super) fn colorbox_em(&self) -> f32 {
        self.js_colorbox_em.unwrap_or(10. * PT)
    }

    fn same_page_as(&self, next: &Self) -> bool {
        self.same_page.is_some() && self.same_page == next.same_page
    }

    pub(super) fn large_section(&self) -> bool {
        self.role == Role::Section
    }

    pub(super) fn plain_caption(&self) -> bool {
        matches!(self.role, Role::PlainCaption | Role::ArticleCaption)
    }

    pub(super) fn dotted(&self) -> bool {
        self.contents.is_some_and(|line| !line.primary)
    }

    pub(super) fn starts_page(&self) -> bool {
        self.new_page
    }
    pub(super) fn local_first_pitch(&self) -> bool {
        self.hanging || self.article_quote.is_some()
    }
    pub(super) fn hide_furniture(&self) -> bool {
        self.page_style == Some(LocalStyle::Empty)
    }
    pub(super) fn plain_skip(&self, usual: u64) -> u64 {
        if self.enabled {
            usual
        } else {
            usual.saturating_add_signed(i64::from(self.gap))
        }
    }
    pub(super) fn separator(&self, start: usize) -> bool {
        !self.number.is_empty() && self.number.len() == start
    }
    pub(super) fn paragraph_column(&self) -> bool {
        self.cell.and_then(table::Cell::width).is_some()
    }
    pub(super) fn natural_column(&self) -> bool {
        self.cell.is_some_and(table::Cell::natural)
    }
    pub(super) fn column_width(&self) -> Option<f32> {
        self.cell
            .and_then(table::Cell::width)
            .or_else(|| self.label.as_ref().and_then(|n| n.wrap))
            .or(self.label_width)
            .or_else(|| self.pane_width())
    }
    pub(super) fn full_display(&self) -> bool {
        self.cell.is_none() && self.label.is_none() && self.column_width().is_none()
    }
    pub(super) fn list_display(&self) -> bool {
        self.enabled && !self.xe && self.sequence.is_some() && self.left_only && !self.hanging
    }
    pub(super) fn pane_width(&self) -> Option<f32> {
        self.pane.map(|p| p.width)
    }
    pub(super) fn local_width(&mut self, width: f32) {
        self.pane = Some(parallel::Pane { x: 0., width });
    }
    pub(super) fn pane_left(&self) -> f32 {
        self.pane.map_or(0., |p| p.x)
    }
    pub(super) fn name(&self) -> String {
        format!("{:?}", self.role)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum TopPlacement {
    Preferred,
    IfNeeded,
}

enum ParagraphGroup {
    SamePage,
    Emergency(f32),
    Float {
        centered: bool,
        here: bool,
        top: Option<TopPlacement>,
        outer: Option<(u8, u32)>,
    },
}

#[derive(Default)]
pub struct Layout {
    style: Option<PageStyle>,
    table: Option<table::Builder>,
    graph: Option<graph::Builder>,
    cover_start: Option<(usize, bool)>,
    pairs: Vec<parallel::Pair>,
    groups: Vec<(usize, ParagraphGroup)>,
    body_style: Option<(u8, u32)>,
    sequences: Vec<(usize, items::Sequence)>,
    article_indent: Option<u32>,
    blocks: BTreeMap<usize, BlockStyle>,
    open_lines: Vec<(usize, usize, marks::Line)>,
}

impl Layout {
    pub fn link_ink(&self) -> Option<[u8; 3]> {
        self.style.as_ref().map(|s| s.link)
    }
    /// Inline references can inherit their surrounding colour when the
    /// class has no explicit link palette. Black is a valid override.
    pub fn explicit_link_ink(&self) -> Option<[u8; 3]> {
        self.style
            .as_ref()
            .filter(|s| s.explicit_link)
            .map(|s| s.link)
    }
    pub fn sans_label(&self) -> bool {
        self.style.as_ref().is_some_and(|s| s.sans_label)
    }
    pub fn active(&self) -> bool {
        self.style.is_some()
    }
    /// Both jsclasses and article.cls use a separate sequence of symbols
    /// for \maketitle outside a dedicated title page.
    pub fn title_note(
        &self,
        index: usize,
        number: usize,
        owner: &mut Paragraph,
        note: &mut Paragraph,
        destination: usize,
    ) -> bool {
        if !self
            .style
            .as_ref()
            .is_some_and(|s| !s.cover && (s.xe == 0 || s.article_font.is_some()))
        {
            return false;
        }
        let title = match self.blocks.get(&index).map(|b| b.role) {
            Some(Role::Title | Role::Subtitle) => true,
            Some(Role::Author | Role::Date) => false,
            _ => return false,
        };
        let Some(&mark) = ["∗", "†", "‡", "§", "¶", "‖", "∗∗", "††", "‡‡"].get(number)
        else {
            return false;
        };
        self.footnotes()
            .thanks(owner, note, mark, title, destination);
        true
    }
    pub fn footnotes(&self) -> super::footnotes::Style {
        use super::footnotes::Style;
        match self.style.as_ref() {
            Some(js) if js.xe == 0 => Style::japanese(js.em, js.zw, js.columns),
            Some(js) => Style::standard(js.xe),
            None => Style::standard(10),
        }
    }
    /// The first item of a theorem or proof has the same editable label as
    /// its siblings. Right-align it after the title in the line box.
    pub fn heading_item(&mut self, index: usize, p: &mut Paragraph) -> Result<(), &'static str> {
        let js = self.style.as_ref().ok_or("heading item without a class")?;
        let (start, group) = self
            .sequences
            .last()
            .filter(|(i, _)| *i == index)
            .ok_or("heading must start a list")?;
        let label = p.item.take().ok_or("missing list marker")?;
        let left = match group.margin {
            Some(items::ListLength::Em(n)) => n,
            Some(items::ListLength::Pt(n)) => n * PT / js.em,
            None if js.xe > 0 => 2.5,
            None => 3. * js.zw / js.em,
        };
        let sep = if js.xe > 0 { 0.5 } else { 0.5 * js.zw / js.em };
        p.text_box(&format!("em {} right", (left - sep).max(0.)), None)?;
        let block = self.blocks.entry(*start).or_default();
        p.styled_text(&label.text, if block.italic_label { 2 } else { 0 }, None);
        p.text_box("end", None)?;
        block.inline_label_end = p.byte_len();
        Ok(())
    }
    /// amsthm places the deferred heading and the first label in one
    /// box. Resolve the label width with the other margins of this list.
    pub fn article_heading_item(
        &mut self,
        index: usize,
        p: &mut Paragraph,
        write: impl FnOnce(&mut Paragraph, &str, bool),
    ) -> Result<(), &'static str> {
        if !self
            .sequences
            .last()
            .is_some_and(|(start, _)| *start == index)
            || p.article_skip != super::ArticleSkip::Theorem
        {
            return Err("AMS heading must start a list");
        }
        let label = p.item.take().ok_or("missing list marker")?;
        p.text_box("bp 0 right", None)?;
        let block = self.blocks.entry(index).or_default();
        write(p, &label.text, block.italic_label);
        p.text_box("end", None)?;
        block.inline_label_end = p.byte_len();
        Ok(())
    }
    pub fn record_tabular(
        &mut self,
        index: usize,
        book: &Book,
        spec: &str,
    ) -> Result<(), &'static str> {
        let width = book.columns.filter(|c| index >= c.start).map_or_else(
            || book.width(),
            |c| (book.width() - f64::from(c.gutter)) / 2.,
        );
        self.record(index, &format!("table measured {width} {PT} {spec}"))
    }

    pub fn runin_title(&mut self, index: usize, end: usize) {
        if self.active() {
            self.blocks.entry(index).or_default().runin_end = end;
        }
    }

    pub fn proof_label(&mut self, index: usize, p: &Paragraph) {
        // amsthm packs the proof name and its punctuation as an item
        // label. A leading list finishes its own box later.
        if self.active() && p.item.is_none() {
            self.blocks.entry(index).or_default().inline_label_end = p.byte_len();
        }
    }

    pub fn item_label(
        &mut self,
        index: usize,
        p: &mut Paragraph,
        start: bool,
    ) -> Result<(), &'static str> {
        if !p.item.as_ref().is_some_and(|mark| mark.text.is_empty()) {
            return Err("explicit label requires an unmarked item");
        }
        let b = self.blocks.entry(index).or_default();
        if start {
            if b.item_label.is_some() {
                return Err("duplicate item label");
            }
            p.text_box("bp 0 right", None)?;
            b.item_label = Some((0, 0.));
        } else {
            if b.item_label != Some((0, 0.)) {
                return Err("unmatched item label end");
            }
            p.text_box("end", None)?;
            let sep = self.style.as_ref().map_or(5. * PT, |js| {
                if js.xe == 0 { js.zw * 0.5 } else { js.em * 0.5 }
            });
            b.item_label = Some((p.byte_len(), sep));
            b.hanging = true;
        }
        Ok(())
    }

    pub fn description_term(&mut self, index: usize, end: usize) {
        if let Some(js) = &self.style {
            let b = self.blocks.entry(index).or_default();
            b.hanging = true;
            b.term_end = Some((end, if js.xe == 0 { js.zw } else { js.em * 0.5 }));
        }
    }
    pub fn record(&mut self, index: usize, data: &str) -> Result<(), &'static str> {
        if let Some(s) = data.strip_prefix("js-v1 ") {
            if index != 0 || self.active() {
                return Err("expected one layout at the start of the document");
            }
            self.style = Some(PageStyle::read(s)?);
            return Ok(());
        }
        let (name, text) = data.split_once(' ').unwrap_or((data, ""));
        // A plain article shares these controls, without activating the
        // Japanese line breaker, font substitutions or page dimensions.
        if !self.active()
            && !matches!(
                name,
                "gap"
                    | "smallskip"
                    | "medskip"
                    | "bigskip"
                    | "need-lines"
                    | "thispage"
                    | "next"
                    | "clear"
                    | "center"
                    | "flushright"
                    | "flushleft"
                    | "noindent"
                    | "quote"
                    | "quotation"
                    | "sequence"
                    | "ams-indent"
                    | "ams-first"
                    | "group"
                    | "endgroup"
                    | "qed-line"
                    | "graph"
                    | "node"
                    | "endgraph"
                    | "table"
                    | "column-style"
                    | "row"
                    | "cell"
                    | "endtable"
            )
        {
            return Ok(());
        }
        let index = if !self.active() && name == "thispage" {
            index.saturating_sub(1)
        } else {
            index
        };
        match name {
            "page-titles" | "odd-title" => {
                let (even, odd) = if name == "page-titles" {
                    let (even, odd) = text.split_once('\t').ok_or("expected two running titles")?;
                    (Some(settings::decode(even)?), settings::decode(odd)?)
                } else {
                    (None, settings::decode(text)?)
                };
                // A mark immediately after a heading travels with that
                // heading, including a break before the next paragraph.
                let at = index
                    .checked_sub(1)
                    .filter(|prev| {
                        self.blocks.get(prev).is_some_and(|b| {
                            matches!(
                                b.role,
                                Role::Chapter
                                    | Role::Section
                                    | Role::Subsection
                                    | Role::SmallSection
                            )
                        })
                    })
                    .unwrap_or(index);
                let titles = self
                    .blocks
                    .entry(at)
                    .or_default()
                    .titles
                    .get_or_insert_with(Default::default);
                if even.is_some() {
                    titles.even = even;
                }
                titles.odd = odd;
                return Ok(());
            }
            "begin-cover" => {
                if self.cover_start.is_some() || !matches!(text, "left" | "center") {
                    return Err("invalid title page");
                }
                self.cover_start = Some((index, text == "center"));
                let first = self.blocks.entry(index).or_default();
                first.clear_page = true;
                first.new_page = true;
                first.page_style = Some(LocalStyle::Empty);
                return Ok(());
            }
            "end-cover" => {
                let (start, center) = self.cover_start.take().ok_or("unmatched title page")?;
                if start < index {
                    let gap = self
                        .blocks
                        .get_mut(&index)
                        .map_or(0, |b| std::mem::take(&mut b.gap));
                    self.blocks.entry(index - 1).or_default().bottom_gap = gap.max(0) as u64;
                    let after = self.blocks.entry(index).or_default();
                    after.clear_page = true;
                    after.new_page = true;
                    // titlepage resets the printed counter on single-sided
                    // sheets. Keep physical PDF destinations untouched.
                    if self.style.as_ref().is_some_and(|s| !s.twoside) {
                        after.matter = Some(Matter::Main);
                    }
                    for k in start..index {
                        let b = self.blocks.entry(k).or_default();
                        b.cover = true;
                        if center && b.role == Role::Body {
                            b.noindent = true;
                            b.cover_center = true;
                        }
                    }
                }
                return Ok(());
            }
            "vfill" => {
                self.blocks.entry(index).or_default().fill_before = true;
                return Ok(());
            }
            "end-size" => {
                if let Some(prev) = index.checked_sub(1) {
                    let size = text
                        .parse()
                        .ok()
                        .filter(|&n| (5..=40).contains(&n))
                        .ok_or("invalid restored font size")?;
                    self.blocks.entry(prev).or_default().end_size = Some(size);
                }
                return Ok(());
            }
            "qed-line" => {
                let prev = index
                    .checked_sub(1)
                    .ok_or("proof mark needs a preceding paragraph")?;
                self.blocks.entry(prev).or_default().qed = Some(marks::weight(text)?);
                return Ok(());
            }
            "pair" | "pane" => {
                if self.pairs.len() >= 16 {
                    return Err("too many nested minipages");
                }
                let js = self.style.as_ref().ok_or("missing layout")?;
                let width = if js.columns {
                    (js.width - js.gutter) / 2.
                } else {
                    js.width
                };
                let parent = self
                    .pairs
                    .last()
                    .map_or(parallel::Pane { x: 0., width }, parallel::Pair::current);
                let spec = parallel::PaneSpec::read(text, name == "pane")?;
                let mut pair = parallel::Pair::read(index, spec, parent)?;
                if let Some((size, _)) = self.blocks.get(&index).and_then(|b| b.body_change) {
                    pair.outer_size = size;
                }
                self.pairs.push(pair);
                return Ok(());
            }
            "other" => {
                return self
                    .pairs
                    .last_mut()
                    .ok_or("not inside a pair")?
                    .other(index);
            }
            "endpair" | "endpane" => {
                return self.pairs.pop().ok_or("endpair without pair")?.close(
                    index,
                    name == "endpane",
                    &mut self.blocks,
                );
            }
            "ams-indent" => {
                self.article_indent = Some(
                    text.parse::<u32>()
                        .ok()
                        .filter(|&n| n <= 120)
                        .ok_or("invalid article indent")?,
                );
                return Ok(());
            }
            "sequence" => {
                if text == "end" {
                    let (start, group) = self.sequences.pop().ok_or("end outside list")?;
                    let mut outer = 0.;
                    let mut outer_bp = 0.;
                    let mut outer_default = 0;
                    for (_, g) in &self.sequences {
                        match g.margin {
                            Some(items::ListLength::Em(n)) => outer += n,
                            Some(items::ListLength::Pt(n)) => outer_bp += n * PT,
                            None => outer_default += 1,
                        }
                    }
                    let italic = self.blocks.get(&start).is_some_and(|b| b.italic_label);
                    // An explicit first item label can share the proof
                    // heading without using an automatic inline label.
                    let headed = self
                        .blocks
                        .get(&start)
                        .is_some_and(|b| b.inline_label_end > 0 || b.proof.is_some());
                    for i in start..index {
                        let b = self.blocks.entry(i).or_default();
                        // Inner lists close first and own their own markers.
                        if b.sequence.is_none() {
                            b.italic_label = italic;
                        }
                        let depth = self.sequences.len() as u8;
                        let seq = b.sequence.get_or_insert(items::Member {
                            group,
                            outer,
                            outer_bp,
                            outer_default,
                            depth,
                            closing: None,
                            first: i == start,
                            last: i + 1 == index,
                            headed,
                        });
                        // A nested list can end on the same paragraph as
                        // its parent. Both own a closing topsep.
                        if i + 1 == index {
                            seq.closing = Some(depth);
                        }
                    }
                } else {
                    if self.sequences.len() >= 32 {
                        return Err("list nesting too deep");
                    }
                    let (group, italic) = items::Sequence::in_body(text)?;
                    self.blocks.entry(index).or_default().italic_label = italic;
                    self.sequences.push((index, group));
                }
                return Ok(());
            }
            "group" => {
                let (text, here, top) = match text.split_once(' ') {
                    Some(("here", rest)) => (rest, true, None),
                    Some(("top", rest)) => (rest, false, Some(TopPlacement::Preferred)),
                    Some(("auto", rest)) => (rest, false, Some(TopPlacement::IfNeeded)),
                    _ => (text, false, None),
                };
                if self.groups.len() >= 48 {
                    return Err("invalid paragraph group");
                }
                let group = match text {
                    "same" if !here && top.is_none() => ParagraphGroup::SamePage,
                    _ if !here && top.is_none() && text.starts_with("emergency ") => {
                        let em = text["emergency ".len()..]
                            .parse::<f32>()
                            .ok()
                            .filter(|v| (0.0..=14400.0).contains(v))
                            .ok_or("invalid emergency stretch")?;
                        ParagraphGroup::Emergency(em)
                    }
                    "centered" | "float" => ParagraphGroup::Float {
                        centered: text == "centered",
                        here,
                        top,
                        outer: self.body_style,
                    },
                    _ => return Err("invalid paragraph group"),
                };
                self.groups.push((index, group));
                return Ok(());
            }
            "endgroup" => {
                let (first, group) = self.groups.pop().ok_or("endgroup without group")?;
                // A size or parskip declaration in a figure or table
                // ends with that environment. Remember the values at
                // entry, even if a declaration precedes the group at
                // the same paragraph index.
                if let ParagraphGroup::Float { outer, .. } = group
                    && outer != self.body_style
                {
                    self.body_style = outer;
                    self.blocks.entry(index).or_default().body_change =
                        Some(outer.unwrap_or((10, 0)));
                }
                for i in first..index {
                    let b = self.blocks.entry(i).or_default();
                    if let ParagraphGroup::Float {
                        centered,
                        here,
                        top,
                        ..
                    } = group
                    {
                        b.float_start |= i == first;
                        b.float_end |= i + 1 == index;
                        if i == first && top.is_some() {
                            b.float_top = top;
                        }
                        b.float_here |= here;
                        b.centered |= centered;
                        b.tied |= i > first;
                    } else if let ParagraphGroup::Emergency(em) = group {
                        // Inner groups close first. A local zero also
                        // overrides a nonzero document setting.
                        b.local_emergency_em.get_or_insert(em);
                    } else {
                        b.same_page = Some(first);
                    }
                }
                return Ok(());
            }
            "graph" => {
                self.graph = Some(graph::Builder::read(index, text)?);
                return Ok(());
            }
            "node" => {
                if let Some(g) = self.graph.as_mut() {
                    g.node(index, text)?;
                }
                return Ok(());
            }
            "endgraph" => {
                if let Some(g) = self.graph.take() {
                    g.finish(index, &mut self.blocks);
                }
                return Ok(());
            }
            "table" => {
                let class_pt = self
                    .style
                    .as_ref()
                    // Custom heading macros do not reset jsclasses'
                    // \jsc@mpt for tabcolsep or arrayrulewidth.
                    .filter(|s| s.xe == 0 && !s.english)
                    .map(|s| s.em / 10.);
                self.table = Some(table::Builder::read(index, text, class_pt)?);
                return Ok(());
            }
            "column-style" => {
                return self
                    .table
                    .as_mut()
                    .ok_or("column style requires a table")?
                    .column_style(text);
            }
            "row" => {
                if let Some(t) = self.table.as_mut() {
                    t.row(index, text)?;
                }
                return Ok(());
            }
            "cell" => {
                if let Some(t) = self.table.as_mut() {
                    t.cell(index, text)?;
                }
                return Ok(());
            }
            "endtable" => {
                if let Some(t) = self.table.take() {
                    t.finish(index, &mut self.blocks);
                }
                return Ok(());
            }
            _ => {}
        }
        let b = self.blocks.entry(index).or_default();
        if matches!(
            name,
            "title" | "subtitle" | "author" | "affiliation" | "date"
        ) && !text.is_empty()
        {
            let mut fields = text.split_ascii_whitespace();
            let mut n = || {
                fields
                    .next()
                    .and_then(|s| s.parse::<u8>().ok())
                    .filter(|v| (5..=48).contains(v))
                    .ok_or("invalid front size")
            };
            b.front = Some((n()?, n()?));
            match fields.next() {
                Some("and") if name == "author" => {
                    b.author_columns = Some(
                        self.style
                            .as_ref()
                            .filter(|s| s.article_font.is_some())
                            .map_or(0, |s| s.xe),
                    );
                }
                Some(_) => return Err("invalid title style"),
                None => {}
            }
        }
        b.starred = name.ends_with("-star");
        b.role = match name.trim_end_matches("-star") {
            "ams-first" => {
                b.ams_first = true;
                b.ams_branches = text == "branches";
                b.mathpar = text == "mathpar";
                return Ok(());
            }
            "ams-row" => {
                b.ams_row = true;
                return Ok(());
            }
            "listing-title" => {
                b.listing_title = Some(text == "small");
                Role::Center
            }
            "listing-line" => {
                b.listing_line = Some(text.split_ascii_whitespace().next() == Some("first"));
                b.listing_margins = listing::Margins::read(text);
                return Ok(());
            }
            "runin" => {
                b.runin = true;
                b.noindent = true;
                return Ok(());
            }
            "frontmatter" | "mainmatter" | "backmatter" => {
                b.matter = Some(match name {
                    "frontmatter" => Matter::Front,
                    "mainmatter" => Matter::Main,
                    _ => Matter::Back,
                });
                b.clear_page = true;
                b.new_page = true;
                return Ok(());
            }
            "new-par" => {
                b.new_par = true;
                return Ok(());
            }
            "noindent" => {
                b.noindent = true;
                return Ok(());
            }
            "clear" | "next" => {
                if !b.new_page && b.gap > 0 {
                    b.before_break = Some((b.gap as u32, b.skip_flex.min(b.gap as u32)));
                }
                b.clear_page |= name == "clear";
                b.new_page = true;
                return Ok(());
            }
            "local-heading" => {
                let (_, _, style) = headings::heading_style(text)?;
                if style.keep > b.need_lines {
                    b.need_lines = style.keep;
                    b.need_size = b.body_change.map_or(0, |(size, _)| size);
                    b.need_gap = b.gap;
                }
                b.heading_style = Some(style);
                return Ok(());
            }
            "need-lines" => {
                let (mode, count) = imported::line_request(text)?;
                b.exact_lines |= mode != "auto";
                if count > b.need_lines {
                    b.need_lines = count;
                    b.need_size = b.body_change.map_or(0, |(size, _)| size);
                    b.need_gap = b.gap;
                }
                return Ok(());
            }
            "smallskip" | "medskip" | "bigskip" => {
                // LaTeX's named skips are 3, 6 and 12 TeX points, each
                // with plus and minus one third of its natural size.
                let big = self.style.as_ref().map_or(12. * PT, |s| s.table_skip);
                let size = match name {
                    "smallskip" => big * 0.25,
                    "medskip" => big * 0.5,
                    _ => big,
                };
                b.gap = (b.gap + (size * 1000.).round() as i32).min(288_000);
                b.skip_flex = (b.skip_flex + (size * 1000. / 3.).round() as u32).min(96_000);
                return Ok(());
            }
            "gap" => {
                let n = text
                    .parse::<i32>()
                    .ok()
                    .filter(|n| (-72_000..=288_000).contains(n))
                    .ok_or("invalid space")?;
                b.gap = (b.gap + n).clamp(-72_000, 288_000);
                return Ok(());
            }
            "thispage" => {
                b.page_style = Some(match text {
                    "plain" => LocalStyle::Plain,
                    "empty" => LocalStyle::Empty,
                    "fancy" => LocalStyle::Fancy,
                    _ => return Err("invalid page style"),
                });
                return Ok(());
            }
            "body" => {
                let (size, gap) = text.split_once(' ').ok_or("invalid body style")?;
                let size = size
                    .parse::<u8>()
                    .ok()
                    .filter(|n| (5..=48).contains(n))
                    .ok_or("invalid body size")?;
                let gap = gap
                    .parse::<u32>()
                    .ok()
                    .filter(|&n| n <= 144001)
                    .ok_or("invalid paragraph spacing")?;
                b.body_change = Some((size, gap));
                self.body_style = b.body_change;
                return Ok(());
            }
            "formula-entry" | "entry-math" | "entry-locator" => {
                use formula_index::{Columns, Part};
                b.entry = Some(match name {
                    "formula-entry" => Part::Name(Columns::read(text)?),
                    "entry-math" => Part::Math,
                    _ => Part::Locator,
                });
                Role::Index
            }
            "index" => {
                b.tabs = Some(imported::index_columns(text)?);
                Role::Index
            }
            "claim" => Role::Claim,
            "proof" | "after-proof" => {
                let skip = text
                    .parse::<u32>()
                    .ok()
                    .filter(|&v| v <= 64000)
                    .ok_or("invalid proof spacing")?;
                if name == "proof" {
                    b.proof = Some(skip);
                } else {
                    b.after_proof = Some(skip);
                }
                return Ok(());
            }
            "qed-row" => {
                b.qed_row = true;
                return Ok(());
            }
            "theorem-before" | "theorem-after" => {
                let gap = if text == "remark" {
                    TheoremGap::HalfTopSep
                } else {
                    TheoremGap::MilliEm(
                        text.parse::<u16>()
                            .ok()
                            .filter(|&n| n <= 12000)
                            .ok_or("invalid theorem spacing")?,
                    )
                };
                if name == "theorem-before" {
                    b.theorem_before = Some(gap);
                } else {
                    b.after_statement = true;
                    b.theorem_after = Some(gap);
                }
                return Ok(());
            }
            "after-statement" => {
                b.after_statement = true;
                return Ok(());
            }
            "list-group" => {
                b.list_group = true;
                return Ok(());
            }
            "bib-entry" | "bib-label" => {
                self.style.as_ref().ok_or("bibliography without a class")?;
                // Automatically generated lists specify the sample by
                // digit count. A manual list sends its literal text.
                let (args, sample) = if name == "bib-label" {
                    let (args, sample) = text
                        .split_once('\t')
                        .filter(|(_, s)| !s.is_empty())
                        .ok_or("invalid bibliography sample")?;
                    (args, Some(sample))
                } else {
                    (text, None)
                };
                let mut fields = args.split_ascii_whitespace();
                let mut digits = |min| {
                    fields
                        .next()
                        .and_then(|s| s.parse::<u8>().ok())
                        .filter(|v| (min..=8).contains(v))
                        .ok_or("invalid bibliography number width")
                };
                let (sample, label) = match sample {
                    Some(s) => (Box::from(s), digits(0)?),
                    None => ("0".repeat(digits(1)? as usize).into_boxed_str(), digits(1)?),
                };
                if let Some(n) = fields.next() {
                    b.bib_sep = Some(BibliographyGap::parse(n)?);
                    if fields.next().is_some() {
                        return Err("invalid bibliography item spacing");
                    }
                }
                b.bib_label = Some((sample, label));
                b.left_only = true;
                b.hanging = true;
                Role::Body
            }
            "list-next" => {
                b.item = Some(items::Item::read(b.list_group, text)?);
                Role::Entry
            }
            "toc" => {
                b.contents = Some(ContentsLine::read(text)?);
                Role::Body
            }
            "statement" | "statement-labelled" => {
                b.labelled_statement = name == "statement-labelled";
                Role::Statement
            }
            "caption" => Role::Caption,
            "plain-caption" => Role::PlainCaption,
            "article-caption" => Role::ArticleCaption,
            "long-caption" => Role::LongCaption,
            "center" => Role::Center,
            "flushleft" | "flushright" if matches!(text, "" | "next") => {
                let side = if name == "flushright" {
                    Alignment::Right
                } else {
                    Alignment::Left
                };
                b.flush = Some((side, text == "next"));
                b.noindent = true;
                Role::Body
            }
            "quote" | "quotation" => {
                if self.style.is_none() && text.contains(' ') {
                    b.article_quote = Some(items::Quote::read(name, text)?);
                } else {
                    b.quote_next = text == "next";
                    if name == "quotation" {
                        b.indent = self.style.as_ref().map(|js| js.indent);
                    }
                }
                Role::Quote
            }
            "unit-first" => {
                b.first_unit = true;
                b.short_rule = true;
                Role::Unit
            }
            "unit" | "unit-short" => {
                b.short_rule = name == "unit-short";
                if !text.is_empty() {
                    b.mark = Some(settings::decode(text)?);
                }
                Role::Unit
            }
            "headline" => Role::Headline,
            "sub" => Role::Sub,
            "hrule" => {
                b.bare_rule = true;
                Role::Rule
            }
            "rule" => Role::Rule,
            "box" => Role::Box,
            "title" => Role::Title,
            "subtitle" => Role::Subtitle,
            "author" => Role::Author,
            "affiliation" | "date" => Role::Date,
            "keywords" | "abstract" => Role::Abstract,
            "summary-title" => Role::SummaryTitle,
            "summary" => Role::Summary,
            "summary-column" => Role::SummaryColumn,
            "chapter" => Role::Chapter,
            "part" => Role::Part,
            "section" => Role::Section,
            "subsection" => Role::Subsection,
            "subsubsection" => Role::SmallSection,
            _ => return Err("unknown Japanese block type"),
        };
        Ok(())
    }
    // Only synthetic heading numbers are moved. The author-supplied
    // title is still the text at the heading's source site.
    pub fn heading<'a>(&mut self, index: usize, text: &'a str) -> &'a str {
        if let Some(b) = self.blocks.get_mut(&index)
            && !b.starred
            && let Some((number, title)) = text.split_once('　')
            && number.len() <= 32
            && number
                .strip_prefix("付録")
                .unwrap_or(number)
                .bytes()
                .all(|c| c.is_ascii_digit() || c.is_ascii_uppercase() || c == b'.')
        {
            b.number = number.into();
            if matches!(b.role, Role::Chapter | Role::Part) {
                return title;
            }
        }
        text
    }
    pub fn contents_number(&mut self, index: usize, text: &mut String) {
        if let Some(b) = self.blocks.get_mut(&index)
            && b.contents.is_some()
            && b.number.is_empty()
            && let Some((number, _)) = text.split_once('　')
            && !number.is_empty()
            && number.len() <= 32
        {
            b.number = match (&self.style, b.contents) {
                (Some(style), Some(line)) if line.part => style.part_title(number),
                (Some(style), Some(line)) if line.chapter && !style.english => {
                    style.chapter_title(number)
                }
                _ => number.into(),
            };
            if number != b.number {
                text.replace_range(..number.len(), &b.number);
            }
        }
    }
    pub fn picture(&mut self, index: usize) {
        if self.active() {
            let b = self.blocks.entry(index).or_default();
            if b.role == Role::Body {
                b.role = Role::Picture;
            }
        }
    }
    /// Available rectangle before the paper style is installed on the book.
    pub fn picture_area(&self) -> Option<(f32, f32)> {
        let js = self.style.as_ref()?;
        let width = if js.columns {
            (js.width - js.gutter) / 2.
        } else {
            js.width
        };
        Some((
            self.pairs.last().map_or(width, |p| p.current().width),
            js.height,
        ))
    }
    pub fn apply(
        mut self,
        book: Option<&mut Book>,
        paragraphs: &mut [Paragraph],
        roman: bool,
        fonts: super::SlideFonts,
        lookup: impl Fn(&str) -> Option<usize>,
    ) -> Result<(), String> {
        let Some(mut js) = self.style.take() else {
            if !self.groups.is_empty() {
                return Err("unclosed paragraph group".into());
            }
            let mut lists = book
                .as_deref()
                .filter(|b| b.style == super::book::PageStyle::AmsArticle)
                .map(|b| items::article(b, roman, fonts, self.article_indent.unwrap_or(12)));
            if lists.is_some() && !self.sequences.is_empty() {
                return Err("unclosed article list".into());
            }
            for (at, mut style) in self.blocks {
                if let Some(p) = paragraphs.get_mut(at) {
                    // Slide shaping already selected a local em, font
                    // metrics and list inset. A later inline decoration
                    // must not reset them to the article defaults.
                    if p.slide_format.is_some() {
                        style.enabled = p.composition.enabled;
                        style.ink_metrics = p.composition.ink_metrics;
                        style.xe = p.composition.xe;
                        style.quad = p.composition.quad;
                    }
                    if p.article_ink {
                        style.italic = p.composition.italic;
                        if style.centered && !p.article_skip.caption() && style.cell.is_none() {
                            p.block.align = Alignment::Center;
                            p.block.indent = 0;
                        }
                    }
                    if p.slide_format.is_some() || p.article_ink {
                        // Layout controls add paragraph metadata after
                        // the article has already selected its tag font.
                        // A split uses normal skips but keeps the outer
                        // equation's label, script size and colour.
                        if style.tag.is_none() {
                            style.tag = p.composition.tag;
                            style.tag_script = p.composition.tag_script;
                            style.tag_zw = p.composition.tag_zw;
                        }
                        style.side = style.side.or(p.composition.side);
                        style.left_only |= p.composition.left_only;
                    }
                    if style.qed.is_some() && style.quad == 0. {
                        style.quad = book.as_ref().map_or(10., |b| b.settings.size);
                    }
                    if style.role == Role::Picture && style.noindent {
                        p.block.align = Alignment::Left;
                    }
                    if style.role == Role::Center {
                        p.block.align = Alignment::Center;
                        p.block.indent = 0;
                    }
                    if let Some((align, _)) = style.flush {
                        p.block.align = align;
                    }
                    if style.noindent {
                        p.block.indent = 0;
                    }
                    if style.label.is_some() {
                        p.block.indent = 0;
                        p.block.align = Alignment::Left;
                    }
                    if let Some(cell) = style.cell {
                        let normal = book.as_ref().map_or(10., |b| b.settings.size);
                        let ams = book
                            .as_ref()
                            .is_some_and(|b| b.style == super::book::PageStyle::AmsArticle);
                        let base = normal.round() as u8;
                        cell.apply(p, &mut style, |size| {
                            if ams {
                                table::ams_dimensions(base, size).1
                            } else {
                                (f32::from(size) + 2.) * PT
                            }
                        });
                        let (em, pitch) = if ams {
                            table::ams_dimensions(base, style.size)
                        } else {
                            (
                                f32::from(style.size) * PT,
                                (f32::from(style.size) + 2.) * PT,
                            )
                        };
                        let physical = table::ams_dimensions(base, 10).0;
                        for r in &mut p.runs {
                            let size = r.size.unwrap_or(normal);
                            let size = if (size - normal).abs() < 0.05
                                || ams && (size - physical).abs() < 0.05
                            {
                                if ams && roman && matches!(r.content, Content::Text) {
                                    let design = em / PT;
                                    if r.face == fonts.roman_face(normal) {
                                        r.face = fonts.roman_face(design);
                                    } else if r.face == fonts.bold_face(normal) {
                                        r.face = fonts.bold_face(design);
                                    } else if Some(r.face) == fonts.italic_face(normal) {
                                        r.face = fonts.italic_face(design).unwrap_or(r.face);
                                    }
                                }
                                em
                            } else {
                                size
                            };
                            r.size = Some(size * cell.scale());
                        }
                        let pitch = pitch * cell.scale();
                        p.line_pitch = NonZeroU32::new((pitch * 1000.).round() as u32);
                    }
                    p.composition = style;
                    if let Some(resolve) = &mut lists {
                        resolve(p);
                    }
                }
            }
            return Ok(());
        };
        if !self.open_lines.is_empty()
            || !self.pairs.is_empty()
            || !self.groups.is_empty()
            || self.cover_start.is_some()
            || !self.sequences.is_empty()
        {
            return Err("unclosed layout span".into());
        }
        js.roman = roman;
        let extra = fonts.extra;
        js.extra = extra;
        js.ipa &= fonts.ipa;
        js.links = js.names.iter().map(|name| lookup(name)).collect();
        let book = book.ok_or("missing paper settings")?;
        let shift_tags = match book.policy().line_settings.display_breaks {
            Some(super::book::BreakAlgorithm::Tex) => true,
            Some(super::book::BreakAlgorithm::Yumark) => false,
            // The article class still uses TeX's equation-number
            // placement under XeLaTeX. The resulting displacement also
            // decides whether \abovedisplayshortskip is appropriate.
            None => !js.custom,
        };
        js.validate(book)
            .map_err(|_| "invalid Japanese page dimensions")?;
        book.settings.margin_y = js.top;
        book.settings.margin_x = js.left;
        book.settings.size = js.zw;
        book.settings.leading = js.leading;
        if js.columns {
            book.columns = Some(super::book::Columns {
                start: 0,
                gutter: js.gutter,
                before: 0,
            });
        }
        folios::prepare(&self.blocks, paragraphs);
        let mut last = None;
        let mut caption_pane = None;
        let mut cover = false;
        let mut current_size = 10;
        let mut counter = 0;
        let mut parskip = js.parskip;
        let mut class_parskip = js.class_parskip;
        for (i, p) in paragraphs.iter_mut().enumerate() {
            let mut b = self.blocks.remove(&i).unwrap_or_default();
            // In a centered minipage a drawing and its caption form
            // one block. The local font remains active at each internal
            // paragraph break. The final line returns to the outer pitch.
            if b.label.is_some() {
                caption_pane = b.pane;
            } else if b.role != Role::Center || caption_pane != b.pane {
                caption_pane = None;
            } else if caption_pane.is_some()
                && b.end_size.is_none()
                && self
                    .blocks
                    .get(&(i + 1))
                    .is_some_and(|next| next.role == Role::Center && next.pane == caption_pane)
                && let Some(size) = p.runs.first().and_then(|r| r.size)
                && (5.0..=48.).contains(&size)
                && p.runs
                    .iter()
                    .all(|r| matches!(r.content, Content::Glue(_)) || r.size == Some(size))
            {
                b.end_size = Some(size as u8);
            }
            if b.need_lines != 0 && b.need_size == 0 {
                b.need_size = current_size;
            }
            // A declaration inside the box can change the first line
            // without changing the surrounding paragraph's baselineskip.
            for (pair, _) in &mut b.pairs {
                if pair.outer_size == 0 {
                    pair.outer_size = current_size;
                }
            }
            if let Some((size, gap)) = b.body_change {
                current_size = size;
                class_parskip = gap == 0 && js.class_parskip;
                parskip = if gap == 0 {
                    js.parskip
                } else {
                    (gap - 1) as f32 / 1000.
                };
            }
            if b.proof.is_some() && b.role == Role::Body {
                b.role = Role::Statement;
            }
            b.size = current_size;
            // A minipage resets its internal \parskip, but the line
            // containing the outer box still starts a normal paragraph.
            if let Some((pair, _)) = b.pairs.last_mut() {
                pair.outer_skip = parskip;
            }
            b.parskip = if b.pane.is_some() { 0. } else { parskip };
            b.class_parskip = b.pane.is_none() && class_parskip;
            if let Some((sample, digits)) = &b.bib_label {
                // \settowidth measures the sample in the current Roman
                // face. The label separator uses the document's normal
                // size: .5em in article.cls, .5zw in jsclasses.
                let ratio = relative_size(b.size).0;
                let em = js.latin_size(js.em * ratio);
                let design = if js.fixed_design {
                    10. * ratio
                } else {
                    em / PT
                };
                let face = fonts.roman_face(design.min(12.));
                let width = |s| super::latin::bibliography_width(face, s, p.lmodern, em, js.zw);
                let reserved = width(sample.as_ref());
                let unit = if js.xe > 0 { js.article_quad() } else { js.zw };
                b.side = Some(reserved + 0.5 * unit);
                b.indent = Some(if *digits > 0 {
                    (reserved - width(&"0".repeat(*digits as usize))).max(0.)
                } else {
                    0.
                });
                if let Some(gap) = p
                    .runs
                    .iter()
                    .find(|r| matches!(r.content, Content::Glue(_)))
                {
                    b.inline_label_end = gap.start + '\u{fffc}'.len_utf8();
                }
            }
            p.xurl = js.xurl;
            b.enabled = true;
            b.italic = fonts.italic;
            b.mono = fonts.mono;
            b.xe = js.xe > 0 && js.article_font.is_none();
            b.ink_metrics = js.bx_xe || b.xe;
            if let Some(lmodern) = js.article_font {
                p.lmodern = lmodern;
            }
            // jsclasses and BXjscls set \emergencystretch to 3zw.
            if !js.custom {
                let default = if js.xe > 0 { 0. } else { 3. * js.zw };
                b.emergency_stretch = js.emergency_stretch.map_or(default, |em| em * js.em);
            }
            if p.display_math && b.cell.is_none() {
                b.role = Role::Display;
                // Keep unnumbered rows on the same axis as their
                // numbered neighbours. Only outer align has fields.
                b.align_tag_skip = (shift_tags
                    && roman
                    && (b.ams_first || b.ams_row)
                    && b.qed.is_none()
                    && b.full_display())
                .then(|| js.line_skip());
                if p.end_label.is_some() && roman {
                    b.single_tag_skip = (shift_tags
                        && !b.ams_first
                        && !b.ams_row
                        && b.qed.is_none()
                        && !p.left_label
                        && (!js.columns || b.sequence.is_none())
                        && b.full_display())
                    .then(|| js.line_skip());
                    b.tag_zw = js.zw / js.em;
                    b.measure_tag = js.xe == 0 && !js.sans_label;
                    b.tag = Some(if js.sans_label {
                        (if extra { 9 } else { 2 }, js.em * 0.9, js.link)
                    } else if js.xe == 0 {
                        let ratio = relative_size(b.size).0;
                        let pt = js.em * ratio;
                        let design = if js.fixed_design { 10. * ratio } else { pt };
                        let face = if b.size < 8 {
                            6
                        } else if b.size == 8 {
                            4
                        } else if extra && b.size == 9 {
                            13
                        } else if extra && design >= 16. {
                            16
                        } else if extra && design >= 11.5 {
                            12
                        } else {
                            2
                        };
                        (face, pt, [0; 3])
                    } else {
                        (2, js.em, [0; 3])
                    });
                }
            }
            if p.block.before >= (book.settings.height.floor() as u32).min(800)
                || matches!(b.role, Role::Unit | Role::Chapter) && !b.first_unit
            {
                b.new_page = true;
            }
            if b.role == Role::Title {
                cover = js.cover;
                b.new_page = i > 0;
                b.clear_page = true;
            }
            if js.part_page && (b.role == Role::Part || last == Some(Role::Part)) {
                b.new_page = i > 0;
                b.clear_page = true;
            }
            if js.part_page && b.role == Role::Part {
                b.page_style = Some(LocalStyle::Empty);
                p.full_width = js.columns;
            }
            if js.columns
                && matches!(
                    b.role,
                    Role::Title
                        | Role::Subtitle
                        | Role::Author
                        | Role::Date
                        | Role::SummaryTitle
                        | Role::Summary
                        | Role::Chapter
                )
            {
                p.full_width = true;
            }
            if cover
                && !matches!(
                    b.role,
                    Role::Title | Role::Subtitle | Role::Author | Role::Date
                )
            {
                b.new_page = true;
                b.clear_page = true;
                cover = false;
            }
            if b.hanging {
                p.block.indent = 0;
            } else if matches!(b.role, Role::Body | Role::SummaryColumn) && p.block.indent > 0 {
                // An equation ending a theorem belongs to its trivlist.
                // The next body paragraph starts outside the theorem,
                // even when the source has no intervening blank line.
                // An explicit page break ends the paragraph containing
                // the display. A natural page break does not.
                let flush = !b.new_par
                    && !b.new_page
                    && !b.after_statement
                    && b.after_proof.is_none()
                    && (matches!(last, Some(Role::Display | Role::Entry))
                        || js.xe == 0 && last == Some(Role::Summary))
                    || (js.xe > 0 || js.english)
                        && matches!(
                            last,
                            Some(Role::Section | Role::Subsection | Role::SmallSection)
                        );
                // jsclasses resets parindent in its named size commands
                // (\@setfontsize). A direct \fontsize leaves it unchanged.
                let initial = p
                    .runs
                    .first()
                    .filter(|r| r.points.is_none())
                    .and_then(|r| r.size)
                    .filter(|&n| n != js.unit)
                    .map_or(b.size, |n| n as u8);
                b.indent = Some(if b.noindent || flush || b.pane.is_some() {
                    0.
                } else if js.xe == 0 && initial != 10 {
                    js.zw * relative_size(initial).0
                } else {
                    js.indent
                });
            }
            if b.role == Role::Summary && js.book && js.xe == 0 {
                // jsbook/ltjsbook use an ordinary list with a 5zw left
                // margin and a 1zw indent for each paragraph.
                b.side = Some((5. * js.zw).min(js.width * 0.8));
                b.left_only = true;
                b.indent = (!b.noindent).then_some(js.zw);
                p.block.indent = 0;
            } else if b.role == Role::Summary {
                b.size = 9;
                if js.xe > 0 {
                    // article.cls uses a \small quotation with \leftmargini
                    // on both sides and a 1.5em first-line indent.
                    b.side = Some((2.5 * js.article_quad()).min(js.width * 0.2));
                    let quad = if js.xe == 10 && js.article_font.is_some() {
                        1.027771
                    } else {
                        1.
                    };
                    b.indent = Some(1.5 * js.em * js.article_size(9) * quad);
                } else {
                    b.side = Some((if js.columns { 2. } else { 3. } * js.zw).min(js.width * 0.2));
                    b.indent = Some(0.9 * js.zw);
                }
            }
            if b.role == Role::SummaryTitle {
                b.size = 9;
                p.block.indent = 0;
                p.block.align = Alignment::Center;
                p.keep_next = true;
            }
            if let Some(n) = b.label.as_ref() {
                b.size = n.size;
                b.indent = None;
                p.block.indent = 0;
                p.block.align = Alignment::Left;
            }
            if let Some(c) = b.cell {
                c.apply(p, &mut b, |size| js.body_pitch(size));
            }
            if let Some(seq) = b.sequence {
                let em = js.em
                    * if js.xe > 0 {
                        js.article_size(current_size as u32)
                    } else {
                        f32::from(current_size) / 10.
                    };
                let default = if js.xe > 0 { 2.5 * em } else { 3. * js.zw };
                let left = seq.left(em, default).min(js.width * 0.5);
                // The heading and its marker already occupy the first
                // line. Continuation lines keep the item's left margin.
                b.side = Some(left);
                b.left_only = true;
                if b.inline_label_end > 0 {
                    b.hanging = true;
                    p.block.indent = 0;
                }
                if let Some(mark) = p.item.take() {
                    let sep = items::ArticleList::new(js.xe, b.size, seq.depth).item();
                    b.item = Some(seq.label(mark.text, left, em, sep));
                    // A custom \item[...] retains its marker here, while
                    // heading_item already took an automatic marker. Both
                    // share the theorem's opening line and its outer skip.
                    if b.role != Role::Statement {
                        b.role = Role::Entry;
                    }
                    p.block.indent = 0;
                    p.block.align = Alignment::Justify;
                }
            } else if let Some(item) = b.item.as_mut() {
                if item.left > js.width * 0.5 {
                    return Err("list margin outside page".into());
                }
                let em = js.em
                    * if js.xe > 0 {
                        js.article_size(current_size as u32)
                    } else {
                        f32::from(current_size) / 10.
                    };
                item.number(&mut counter, em);
                p.item = None;
                b.side = Some(item.left);
                b.left_only = true;
                p.block.indent = 0;
                p.block.align = Alignment::Justify;
            } else {
                counter = 0;
            }
            if b.role == Role::Quote {
                // jsclasses uses a list with zero right margin and parsep.
                let left = if js.columns { 2. } else { 3. };
                b.side = Some((left * js.zw).min(js.width * 0.2));
                b.left_only = true;
                if b.noindent {
                    b.indent = None;
                }
                p.block.indent = 0;
            }
            if b.role == Role::Picture && b.noindent {
                p.block.indent = 0;
                p.block.align = Alignment::Left;
            }
            if b.centered && b.role == Role::Body {
                p.block.indent = 0;
                b.indent = None;
                p.block.align = Alignment::Center;
            }
            if matches!(b.role, Role::Center | Role::Headline) {
                p.block.indent = 0;
                p.block.align = Alignment::Center;
            }
            if b.role == Role::LongCaption {
                // longtable.sty uses a centered 4in parbox at the current
                // size, not the smaller jsclasses float caption.
                p.block.indent = 0;
                p.block.align = Alignment::Center;
                b.side = Some((js.width - 288.).max(0.) / 2.);
            } else if b.plain_caption() {
                // article.cls and caption.sty use the full line width.
                // Only a caption that fits on a single line is centred.
                p.block.indent = 0;
                p.block.align = Alignment::Justify;
            } else if b.role == Role::Caption || b.listing_title == Some(true) {
                // Without caption.sty listings calls the class caption
                // macro, including the small font and its baseline skip.
                p.block.indent = 0;
                p.block.align = Alignment::Center;
                b.side = Some(js.width * 0.0628);
                b.size = 9;
            }
            if b.role == Role::Statement {
                p.block.indent = 0;
                b.indent = None;
            }
            if let Some(formula_index::Part::Name(columns)) = b.entry
                && columns.label > 0.
            {
                let full = b.pane_width().unwrap_or(if js.columns && !p.full_width {
                    (js.width - js.gutter) / 2.
                } else {
                    js.width
                });
                b.label_width = Some((columns.label * full).max(5.));
            }
            if b.role == Role::Index {
                p.block.indent = 0;
                b.indent = None;
                p.block.align = Alignment::Left;
            }
            if let Some(entry) = &mut b.contents {
                let unit = if js.xe > 0 {
                    js.em * js.article_size(u32::from(current_size))
                } else {
                    js.zw
                };
                b.indent = Some(entry.inset * unit);
                if entry.part && js.xe == 0 {
                    // \large ends before the paragraph break in \l@part.
                    b.size = 12;
                    b.end_size = Some(current_size);
                    entry.width = 1.2 * unit;
                } else {
                    entry.width *= unit;
                }
                if js.xe > 0 && entry.primary && !entry.part && !entry.chapter {
                    // article.cls \l@section cancels the number box's
                    // left skip on the first line only.
                    b.side = Some(entry.width);
                    b.left_only = true;
                    b.hanging = true;
                    p.block.align = Alignment::Justify;
                } else {
                    p.block.align = Alignment::Left;
                }
            }
            if b.role == Role::Box {
                b.side = Some(7. * 72. / 72.27);
                p.keep_whole = true;
            }
            if matches!(
                b.role,
                Role::Title
                    | Role::Subtitle
                    | Role::Author
                    | Role::Date
                    | Role::Part
                    | Role::Chapter
                    | Role::Section
                    | Role::Subsection
                    | Role::SmallSection
                    | Role::Sub
                    | Role::Claim
                    | Role::Unit
                    | Role::Headline
            ) {
                p.keep_whole = true;
                p.block.indent = 0;
                if b.role == Role::Part && js.part_page {
                    p.block.align = Alignment::Center;
                    p.english = None;
                } else if b.role == Role::Subtitle {
                    p.block.align = Alignment::Center;
                } else if js.xe > 0
                    && matches!(
                        b.role,
                        Role::Section | Role::Subsection | Role::SmallSection
                    )
                {
                    // article.cls retains the normal left and right skips.
                    // A heading that is just too wide can shrink its spaces.
                    p.block.align = Alignment::Justify;
                } else if !matches!(
                    b.role,
                    Role::Title | Role::Subtitle | Role::Author | Role::Date | Role::Headline
                ) {
                    p.block.align = Alignment::Left;
                }
            }
            if b.cover && b.role == Role::Body {
                if b.cover_center {
                    // A centred cover uses ragged edges. Avoid inserting
                    // discretionary hyphens to fill the entire measure.
                    p.english = None;
                    p.block.align = Alignment::Center;
                    b.indent = None;
                    p.block.indent = 0;
                }
                if let Some(size) = p
                    .runs
                    .first()
                    .and_then(|run| run.size)
                    .filter(|n| *n >= 5. && *n <= 48.)
                {
                    b.end_size = Some(size as u8);
                }
            }
            if let Some(first) = b.listing_line {
                // Listings are lines of one footnotesize paragraph. A
                // body \parskip between every pair of lines adds pages
                // to long programs. listings.sty uses \medskipamount
                // at block boundaries. Keep the surrounding body intact.
                b.size = 8;
                b.end_size = Some(8);
                b.parskip = if first { 6. * PT } else { 0. };
                let em = js.em * js.article_size(8);
                if let Some(length) = b.listing_margins.indent {
                    b.side = Some(b.side.unwrap_or_default() + length.points(em));
                    b.left_only = true;
                }
                if p.runs.iter().any(|r| matches!(r.content, Content::Glue(_))) {
                    b.number_gap = Some(b.listing_margins.sep.map_or(10. * PT, |v| v.points(em)));
                }
                b.indent = Some(0.);
                p.block.align = Alignment::Left;
            }
            if let Some((align, _)) = b.flush {
                p.block.align = align;
                p.block.indent = 0;
                b.indent = Some(0.);
            }
            b.tiny_roman = fonts.tiny_roman;
            p.composition = b;
            js.style(p, roman, fonts);
            last = Some(p.composition.role);
        }
        if roman && js.ptex_computer_modern() {
            js.roman_symbols = fonts.symbols;
        }
        book.composition = Some(js);
        Ok(())
    }
}

const PT: f32 = 72. / 72.27;

// The default OT1/cmr and OML/cmm shapes are available at fixed
// sizes. NFSS chooses the smaller size at an equal distance. Japanese
// text and OpenType Latin text still use the exact requested size.
fn computer_modern_size(pt: f32) -> f32 {
    const CM: [f32; 12] = [
        5., 6., 7., 8., 9., 10., 10.95, 12., 14.4, 17.28, 20.74, 24.88,
    ];
    let i = CM
        .windows(2)
        .take_while(|pair| 2. * pt > pair[0] + pair[1])
        .count();
    CM[i]
}

fn relative_size(n: u8) -> (f32, f32) {
    match n {
        6 => (0.5, 6.),
        7 => (0.7, 8.),
        8 => (0.8, 11.),
        9 => (0.9, 13.),
        10 => (1., 16.),
        12 => (1.2, 17.),
        14 => (1.44, 21.),
        17 => (1.728, 25.),
        20 => (2.074, 28.),
        22 => (2.488, 33.),
        30 => (3., 40.),
        _ => (f32::from(n) / 10., f32::from(n) * 1.45),
    }
}
impl PageStyle {
    /// Bottom paragraphs do not take part in the body's heading, list
    /// or minipage state. They still use the class's fonts and em.
    pub fn style_notes(&self, notes: &mut [Paragraph], fonts: super::SlideFonts) {
        for note in notes {
            if let Some(style) = note.marks.as_ref().and_then(|m| m.body) {
                note.composition.enabled = true;
                note.composition.size = 8;
                note.composition.italic = fonts.italic;
                note.composition.mono = fonts.mono;
                note.composition.xe = self.xe > 0 && self.article_font.is_none();
                note.composition.ink_metrics = self.bx_xe || note.composition.xe;
                if let Some(lmodern) = self.article_font {
                    note.lmodern = lmodern;
                }
                self.style(note, self.roman, fonts);
                // Keep the existing 7pt fallback for older font sets.
                if self.xe == 0
                    && let (Some(run), Some(face)) = (note.runs.first_mut(), fonts.footnote_roman)
                {
                    run.face = face;
                }
                style.pitch(note);
            }
        }
    }

    // With jsclasses' nomag, NFSS requests a scaled design size and
    // substitutes the nearest available Computer Modern size. Japanese
    // glyphs keep their own em. nomag* and magnification scale both faces.
    fn latin_size(&self, bp: f32) -> f32 {
        if self.fixed_design || self.modern || self.xe != 0 || self.bx_xe {
            bp
        } else {
            PT * computer_modern_size(bp / PT)
        }
    }

    fn body_pitch(&self, size: u8) -> f32 {
        if let Some(pitch) = imported::article_pitch(self.xe, size, self.leading) {
            pitch
        } else if size == 10 || self.columns && size == 12 {
            self.leading
        } else {
            self.leading * relative_size(size).1 / 16.
        }
    }

    fn article_size(&self, n: u32) -> f32 {
        imported::article_design(self.xe, n).map_or(n as f32 / self.unit, |size| size / self.em)
    }
    fn small_pitch(&self) -> f32 {
        self.body_pitch(9)
    }
    fn article_pitch(&self, role: Role) -> f32 {
        use Role::*;
        self.body_pitch(match role {
            Title | Subtitle => 17,
            Author | Date | Subsection => 12,
            Section => 14,
            _ => 10,
        })
    }
    fn style(&self, p: &mut Paragraph, roman: bool, fonts: super::SlideFonts) {
        use Role::*;
        p.composition.lua = self.lua;
        p.composition.js_text = self.xe == 0 && !self.bx_xe && self.article_font.is_none();
        p.composition.ptex_article = self.ptex_article;
        let role = p.composition.role;
        let body = matches!(
            role,
            Body | Entry
                | Cell
                | Node
                | Index
                | Claim
                | Statement
                | Caption
                | PlainCaption
                | ArticleCaption
                | LongCaption
                | Display
                | Center
                | Sub
                | Box
                | Abstract
                | SummaryTitle
                | Summary
                | SummaryColumn
        );
        let n = if body { p.composition.size } else { 10 };
        let (factor, _) = relative_size(n);
        let baseline_size = if role == Body || role == Center && p.composition.pane.is_some() {
            p.composition.end_size.unwrap_or(n)
        } else {
            n
        };
        let body_pitch = self.body_pitch(baseline_size);
        let first_size = p.runs.first().and_then(|r| r.size);
        let small_subtitle = role == Subtitle && first_size == Some(12.);
        let front = p.composition.front;
        if matches!(role, Title | Subtitle | Author | Date) {
            p.english = None;
        }
        let factor = if self.xe > 0 {
            self.article_size(match role {
                Title | Subtitle => front
                    .map_or(if small_subtitle { 12 } else { 17 }, |(size, _)| {
                        u32::from(size)
                    }),
                Author | Date | Subsection => 12,
                Section => front.map_or(14, |(size, _)| u32::from(size)),
                _ => n as u32,
            })
        } else if let Some((size, _)) = front {
            relative_size(size).0
        } else {
            match role {
                Section if self.columns => 1.2,
                Subsection if self.columns => 1.,
                Subtitle if small_subtitle => 1.2,
                Title | Subtitle => 1.728,
                Author | Date | Subsection => 1.2,
                Section => 1.44,
                Part if self.part_page => 2.488,
                Part => 2.074,
                Chapter => 2.488,
                Unit => self.title / self.zw,
                Headline => 1.728,
                _ => factor,
            }
        };
        let pitch = if self.xe > 0 && body {
            body_pitch
        } else if self.xe > 0
            && matches!(role, Title | Subtitle)
            && let Some((_, line)) = front
        {
            self.body_pitch(line)
        } else if self.xe > 0 {
            self.article_pitch(role)
        } else if let Some((_, line)) = front {
            self.cv
                * if self.columns && line == 12 {
                    1.
                } else {
                    relative_size(line).1 / 16.
                }
        } else {
            match role {
                // Only the three text sizes with distinct narrow
                // baselines change pitch in jsclasses' everydisplay.
                Display => match n {
                    8 => self.leading * 9.5 / 16.,
                    9 => self.leading * 11. / 16.,
                    10 => self.leading * 12. / 16.,
                    _ => body_pitch,
                },
                Center
                    if p.runs.first().is_some_and(|r| r.size == Some(12.))
                        && p.composition.gap > 0 =>
                {
                    self.leading * 17. / 16.
                }
                Quote => match p.runs.first().and_then(|r| r.size).unwrap_or(self.unit) as u32 {
                    9 => self.leading * 13. / 16.,
                    8 => self.leading * 11. / 16.,
                    _ => self.leading,
                },
                Title | Subtitle | Headline => self.cv * 25. / 16.,
                Unit if p.composition.first_unit => self.body_pitch(14),
                // jsclasses selects a sized baseline for the heading.
                // baselinestretch changes it, but the class's Cvs is fixed.
                Section | Subsection | SmallSection if self.columns => self.leading,
                Section => self.leading * 21. / 16.,
                Subsection => self.leading * 17. / 16.,
                Author | Date if self.columns => self.cv,
                Author | Date => self.cv * 17. / 16.,
                Part if self.part_page => self.cv * 33. / 16.,
                Part => self.cv * 28. / 16.,
                // Both chapter forms use \Huge (33pt) for the title.
                // Cvs stays fixed when baselinestretch changes.
                Chapter => 3.3 * self.em * (self.leading / self.cv),
                _ => body_pitch,
            }
        };
        let small = baseline_size == 9
            || role == Quote && p.runs.first().is_some_and(|r| r.size == Some(9.));
        p.composition.quad = if baseline_size == 8 && p.composition.js_text && !self.modern {
            // At \footnotesize the cmr8 quad is 8.50012pt. The
            // paragraph's own quad sets the Japanese/Latin gap.
            self.latin_size(self.em * 0.8) * 1.062515
        } else if small {
            self.latin_size(self.em * 0.9) * 1.027771
        } else if role == Headline {
            self.latin_size(self.em * 1.728) * 1.125
        } else if matches!(role, Section | Subsection) && factor > 1. {
            self.latin_size(self.em * factor) * 0.9791565
        } else if role == Title && factor == 1.728 && self.xe == 0 && !self.modern && !self.bx_xe {
            // jsclasses ends \LARGE inside the title paragraph. pTeX
            // uses one quarter of cmr17's quad at script boundaries.
            self.latin_size(self.em * factor) * 0.917237
        } else if role == Date && front.is_none() && self.xe == 0 && !self.modern && !self.bx_xe {
            // jsclasses ends the paragraph *after* the \large group.
            // pTeX therefore inserts normal xkanjiskip between digits
            // and kanji. The titlepage version ends it inside the group.
            if self.cover {
                self.latin_size(self.em * factor) * 0.9791565
            } else {
                self.latin_size(self.em)
            }
        } else if matches!(role, Title | Author | Date) {
            self.latin_size(self.em * factor)
        } else {
            self.latin_size(self.em)
        };
        if p.composition.author_columns.is_some() {
            p.composition.quad = self.em;
        }
        let table_scale = p.composition.cell.map_or(1., table::Cell::scale);
        p.composition.quad *= table_scale;
        p.composition.js_colorbox_em = (self.xe == 0).then_some(self.em * table_scale);
        if self.modern && self.xe == 0 && !self.bx_xe {
            p.composition.lua_skip = Some(self.zw * factor * table_scale);
        }
        let unit = if self.xe > 0 || self.modern {
            PT
        } else {
            self.em / 10.
        };
        let pitch = p.explicit_pitch().map_or(pitch, |v| v * unit);
        p.line_pitch = NonZeroU32::new((pitch * table_scale * 1000.).round() as u32);
        if matches!(role, Rule | Picture) {
            return;
        }
        let old = std::mem::take(&mut p.runs);
        let mut index = vec![];
        let mut label_space = p.composition.hanging;
        for (i, r) in old.iter().enumerate() {
            index.push(p.runs.len());
            let n = r.size.unwrap_or(self.unit);
            let title_mark = p
                .marks
                .as_ref()
                .is_some_and(|m| m.title_symbol(r.start).is_some());
            let ratio = if title_mark && self.xe > 0 {
                // article.cls selects the script design in absolute points.
                n * PT / self.em
            } else if title_mark {
                n / 10.
            } else if r.start == 0 && p.marks.as_ref().is_some_and(|m| m.body.is_some()) {
                if self.xe > 0 {
                    (if self.xe == 12 { 7. } else { 6. }) * PT / self.em
                } else {
                    n / 10.
                }
            } else if let Some(points) = r.points {
                points.size * unit / self.em
            } else if r.start < p.composition.runin_end && n == self.unit {
                // jsclasses reads a run-in heading in \normalsize. Its
                // trailing quad uses the first text's active body size.
                1.
            } else if role == Index || (role == Sub && p.composition.starred) {
                factor
            } else if matches!(
                role,
                Body | Entry
                    | Cell
                    | Node
                    | Center
                    | Quote
                    | Box
                    | Display
                    | Abstract
                    | SummaryColumn
                    | Summary
                    | Sub
                    | Claim
                    | Statement
                    | Caption
                    | PlainCaption
                    | ArticleCaption
                    | LongCaption
            ) && n != self.unit
            {
                if self.xe > 0 {
                    self.article_size(n as u32)
                } else {
                    relative_size(n as u8).0
                }
            } else {
                factor
            };
            // A resized tabular is a scaled TeX box. Select the same design
            // fonts it used before scaling the advances and rule positions.
            let design = if self.fixed_design {
                10. * ratio
            } else {
                self.em * ratio
            };
            let pt = self.latin_size(self.em * ratio) * table_scale;
            let ja = if self.ptex_article {
                ptex::font_size(self.em, self.zw, ratio) * table_scale
            } else {
                self.zw * ratio * table_scale
            };
            let (pt, design) = if let Some(explicit) = r.points
                && self.xe == 0
                && !self.bx_xe
                && (!self.modern || matches!(r.content, Content::Object(_)))
            {
                let size = computer_modern_size(explicit.size);
                (size * unit * table_scale, size)
            } else {
                (pt, design)
            };
            if !matches!(r.content, Content::Text) {
                // A TeX quad is the size-dependent Roman font's quad.
                let quad = if matches!(role, Sub | Claim) {
                    1.100006
                } else if ratio == 0.9 {
                    1.027771
                } else if ratio >= 1.2 {
                    0.9791565
                } else {
                    1.
                };
                let face = if roman && matches!(r.content, Content::Page(_)) {
                    if self.extra && p.composition.contents.is_some_and(|line| line.primary) {
                        if self.xe > 0 {
                            3
                        } else if p.composition.contents.is_some_and(|line| line.part) {
                            8
                        } else {
                            10
                        }
                    } else if self.extra && role == Index {
                        if ratio == 0.9 { 9 } else { 10 }
                    } else if self.extra && matches!(role, Claim | Sub) {
                        7
                    } else if ratio < 0.8 {
                        6
                    } else if ratio < 0.9 {
                        4
                    } else {
                        2
                    }
                } else {
                    r.face
                };
                p.runs.push(Run {
                    face,
                    size: Some(
                        if matches!(r.content, Content::Glue(_)) && std::mem::take(&mut label_space)
                        {
                            self.em
                        } else if matches!(r.content, Content::Glue(_))
                            && p.composition.frames().any(|f| {
                                f.bytes.start == r.start
                                    || f.bytes.end == r.start + '\u{fffc}'.len_utf8()
                            })
                        {
                            p.composition.quad
                        } else if matches!(r.content, Content::Glue(_)) {
                            pt * quad
                        } else {
                            pt
                        },
                    ),
                    ..*r
                });
                continue;
            }
            let next = old.get(i + 1);
            let end = next.map_or(p.text.len(), |next| next.start);
            // listings resets the typewriter family before printing its
            // line number. The following one-em glue marks its right edge.
            let line_number = p.composition.number_gap.is_some()
                && next.is_some_and(|n| matches!(n.content, Content::Glue(_)));
            let mono = p.composition.mono.and_then(|m| m.resize(r.face, design));
            // Both pLaTeX and LuaTeX-ja select gtfamily with em. The
            // Latin shape, its italic correction and xeCJK are independent.
            let gothic = r.face == 10
                || (r.form == super::runs::TextForm::Emphasis
                    && (self.xe == 0 || self.ptex_article)
                    && !self.bx_xe);
            if r.face == 2
                && next.is_none_or(|n| n.face != 2)
                && end + '\u{fffc}'.len_utf8() != p.composition.inline_label_end
            {
                // Japanese and Western letters may alternate within a single
                // emphasis. A change of script does not end the italic group.
                // A label set in a box ends without an italic correction.
                // When switching to an upright text command, LaTeX's
                // \sw@slant removes the last skip, applies \/ and puts
                // the skip back. The correction belongs to the letter.
                let boundary = if next.is_some_and(|n| n.content == Content::Text)
                    && p.text[r.start..end].ends_with(' ')
                {
                    end - 1
                } else {
                    end
                };
                p.composition.italic_ends.push(boundary);
            }
            let mut last = None;
            for (offset, c) in p.text[r.start..end].char_indices() {
                let byte = r.start + offset;
                if c == '　'
                    && !p.composition.number.is_empty()
                    && byte == p.composition.number.len()
                {
                    // The heading separator is a Latin quad. U+3000 has
                    // the same byte span, but its advance is one Japanese em.
                    let quad = match role {
                        Unit if p.composition.first_unit => 1.125,
                        Unit => 1.100006,
                        // article.cls inserts the number's \quad after
                        // selecting \bfseries. TFM bold quads are wider
                        // than one em. fontspec uses the OpenType em.
                        Section | Subsection | SmallSection if self.xe > 0 => {
                            if self.article_font.is_none() {
                                1.
                            } else if design >= 11.5 {
                                1.125
                            } else {
                                1.149994
                            }
                        }
                        Section | Subsection if !self.modern && factor > 1. => 0.9791565,
                        _ => 1.,
                    };
                    p.runs.push(Run {
                        start: byte,
                        face: 0,
                        size: Some(pt * quad),
                        points: r.points,
                        form: r.form,
                        content: Content::Text,
                    });
                    last = None;
                    continue;
                }
                let western = roman
                    && (title_mark
                        || c.is_ascii_graphic()
                        || matches!(c, ' ' | '\u{a0}')
                        || c == '§'
                            && (self.xe > 0
                                || p.composition.lua_skip.is_some()
                                || p.script_mark_at(byte))
                        || mono.is_none()
                            // The pTeX article writer uses Latin quote ligatures
                            // and text quote commands even around Japanese text.
                            && (self.ptex_article && matches!(c, '“' | '”' | '‘' | '’')
                                || super::latin::western_mark(&p.text, byte, c))
                            && !p.script_mark_at(byte)
                        || super::spacing::western(c) && !p.script_mark_at(byte))
                    && (c != '\\' || mono.is_some());
                let term = p.composition.term_end.is_some_and(|(end, _)| byte < end);
                let bold =
                    term || matches!(
                        role,
                        Section
                            | Subsection
                            | SmallSection
                            | SummaryTitle
                            | Part
                            | Chapter
                            | Sub
                            | Claim
                            | Unit
                            | Headline
                    ) || r.face == 1
                        || p.composition.contents.is_some_and(|line| line.primary);
                let id = if title_mark && western {
                    fonts.roman_face(n)
                } else if line_number && self.extra && western {
                    if design < 7.5 {
                        p.composition.tiny_roman.unwrap_or(6)
                    } else {
                        4
                    }
                } else if let Some(id) = mono.filter(|_| western) {
                    id
                } else if western {
                    if self.extra {
                        match role {
                            _ if term && self.xe == 0 => 10,
                            // The JS template records a sans heading face.
                            // Standard article.cls uses bold roman for
                            // the run-in title and normal text after it.
                            _ if self.xe > 0 && byte < p.composition.runin_end && r.face == 10 => 3,
                            _ if p.composition.contents.is_some_and(|line| line.primary) => {
                                if self.xe > 0 {
                                    3
                                } else if p.composition.contents.is_some_and(|line| line.part) {
                                    8
                                } else {
                                    10
                                }
                            }
                            Index if ratio == 0.9 => 9,
                            Index => 10,
                            SummaryTitle if self.xe == 10 => fonts.bold_face(9.),
                            SmallSection if self.xe > 0 => {
                                if self.xe == 12 {
                                    15
                                } else {
                                    3
                                }
                            }
                            Section | Subsection if self.xe > 0 => 15,
                            Headline => 15,
                            Unit if p.composition.first_unit => 15,
                            Unit | Sub | Claim => 7,
                            Subsection if self.columns => 10,
                            Chapter | Part if design >= 16. => 11,
                            Section | Subsection if !self.fixed_design && design >= 16. => 11,
                            Section | Subsection => 8,
                            SmallSection => 10,
                            _ if r.face == 2 && p.composition.italic.is_some() => {
                                // cmti7..12 use the optical size before magnification.
                                let offset =
                                    [7.5, 8.5, 9.5, 11.5].partition_point(|x| design >= *x);
                                p.composition.italic.unwrap() + offset
                            }
                            _ if r.face == 10 || r.face == 9 && self.sans_label => {
                                if pt < 9.5 {
                                    9
                                } else {
                                    10
                                }
                            }
                            _ if self.xe > 0 && !bold && (8.5..9.5).contains(&pt) => 13,
                            _ if self.xe > 0 && !bold && (7.5..8.5).contains(&pt) => 4,
                            // A 12pt article's 10pt footnotes use cmr10,
                            // even though their size ratio is below 0.9.
                            _ if self.article_font.is_some()
                                && self.xe == 12
                                && p.marks.as_ref().is_some_and(|m| m.body.is_some())
                                && !bold
                                && (9.5..11.5).contains(&pt) =>
                            {
                                2
                            }
                            _ if r.points.is_some() && !bold && r.face == 0 && design < 11.5 => {
                                if design < 7.5 {
                                    6
                                } else if design < 8.5 {
                                    4
                                } else if design < 9.5 {
                                    13
                                } else {
                                    2
                                }
                            }
                            // Select the design before jsclasses applies
                            // magnification, just as for cmti above. In
                            // particular a script can itself be bold.
                            _ if bold
                                && self.xe == 0
                                && !self.bx_xe
                                && (6.5..9.5).contains(&design) =>
                            {
                                fonts.bold_face(design)
                            }
                            _ if ratio < 0.8 => 6,
                            _ if bold
                                && design >= 11.5
                                && (p.composition.cover
                                    || matches!(role, Node | Title | Subtitle)) =>
                            {
                                15
                            }
                            _ if bold => 3,
                            _ if ratio < 0.9 => 4,
                            _ if self.xe > 0 && pt >= 9.5 && pt < 11.5 => 2,
                            _ if ratio < 1. => 13,
                            _ if design >= 16. => 16,
                            _ if design >= 11.5 => 12,
                            _ => 2,
                        }
                    } else if bold {
                        3
                    } else {
                        2
                    }
                } else if self.ipa {
                    if bold || gothic { 18 } else { 17 }
                } else if bold || gothic {
                    1
                } else {
                    0
                };
                if last != Some(id) {
                    p.runs.push(Run {
                        start: r.start + offset,
                        face: id,
                        size: Some(if western { pt } else { ja }),
                        ..*r
                    });
                    last = Some(id);
                }
            }
        }
        for slot in &mut p.slots {
            slot.run = index[slot.run];
        }
        // A text link followed by a page slot is a single destination.
        // Include its caption in the clickable range, stopping at the
        // previous link or the start of the last coloured run.
        let mut last = 0;
        for (range, _) in &mut p.references {
            if p.text[..range.start].ends_with("p.") && &p.text[range.clone()] == "\u{fffc}" {
                if let Some(&(start, color)) =
                    p.colors.iter().rev().find(|(i, _)| *i <= range.start - 2)
                    && color == self.link
                {
                    range.start = start.max(last);
                }
            }
            last = range.end;
        }
        if role == Claim {
            p.colors.clear();
            p.colors.push((0, self.link));
        }
        if p.composition.first_unit {
            p.colors.clear();
            p.colors.push((0, self.ink));
        }
        if matches!(
            role,
            Section | Subsection | SmallSection | Part | Chapter | Title | Subtitle | Author | Date
        ) {
            p.colors.clear();
        }
    }
}

#[test]
fn cleveref_ink_distinguishes_inheritance_from_explicit_black() {
    let page = concat!(
        "js-v1 class=article em=10 zw=9.25 cv=16 leading=16 indent=9.25 ",
        "left=50 even=50 top=60 width=400 height=630 top_skip=10 parskip=0 ",
        "title=16 rule_only=0 rule_before=0 rule_after=0 sub_before=0 sub_after=0 ",
        "above=11 below=9 above_short=0 below_short=9 headsep=0 footskip=20 ",
        "cover=false custom=false open=0"
    );
    for (setting, expected) in [
        ("", None),
        (" blueink=000000", Some([0; 3])),
        (" blueink=FF3300", Some([255, 51, 0])),
    ] {
        let mut layout = Layout::default();
        layout.record(0, &format!("{page}{setting}")).unwrap();
        assert_eq!(layout.explicit_link_ink(), expected);
        assert_eq!(layout.link_ink(), Some(expected.unwrap_or([0; 3])));
    }
}

#[test]
fn ptex_article_keeps_latin_quotes_around_japanese_emphasis() {
    let mut style = PageStyle::read(concat!(
        "class=article xe=11 article_font=cm article_japanese=ptex em=10.95 zw=10.54 ",
        "cv=13.6 leading=13.6 indent=17 left=50 even=50 top=60 width=400 height=630 ",
        "top_skip=10 title=16 rule_only=0 rule_before=0 rule_after=0 sub_before=0 sub_after=0 ",
        "above=11 below=9 above_short=0 below_short=9 headsep=0 footskip=20 ",
        "cover=false custom=false open=0"
    ))
    .unwrap();
    let faces = |style: &PageStyle| {
        let mut p = Paragraph::default();
        p.composition.size = 10;
        p.styled_text("“和”‘文’", 2, None);
        p.emphasis_from(0);
        style.style(&mut p, true, Default::default());
        p.runs.iter().map(|r| r.face).collect::<Vec<_>>()
    };
    // Only pTeX article emits Latin quotation marks here. Keep xeCJK
    // emphasis in Mincho, and jsclasses emphasis entirely in Gothic.
    assert_eq!(faces(&style), [2, 1, 2, 1, 2]);
    style.ptex_article = false;
    style.article_font = None;
    assert_eq!(faces(&style), [0]);
    style.xe = 0;
    assert_eq!(faces(&style), [1]);
}

#[test]
fn inline_colorbox_padding_follows_js_class_size_only() {
    let mut style = PageStyle::read(concat!(
        "class=article em=10.909 zw=10.1 cv=17 leading=17 indent=10 ",
        "left=50 even=50 top=60 width=400 height=630 top_skip=10 parskip=0 ",
        "title=16 rule_only=0 rule_before=0 rule_after=0 sub_before=0 sub_after=0 ",
        "above=11 below=9 above_short=0 below_short=9 headsep=0 footskip=20 ",
        "cover=false custom=false open=0"
    ))
    .unwrap();
    let padding = |style: &PageStyle, size| {
        let mut p = Paragraph::default();
        p.composition.size = size;
        p.styled_text("a", 2, None);
        style.style(&mut p, true, Default::default());
        (300. * p.composition.colorbox_em()).round() as u64
    };
    assert_eq!(padding(&style, 10), 3273);
    assert_eq!(padding(&style, 8), 3273);
    style.xe = 11;
    assert_eq!(padding(&style, 10), 2989);
}
