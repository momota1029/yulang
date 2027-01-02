//! Staged paragraph layout with indivisible, premeasured inline objects.
//! Heights are in thousandths of a point. Horizontal positions stay in
//! body-font units, just as in the fixed-leading renderer.
use super::{Error, Geometry, Glyphs, Settings, Shaper, draw, spacing};
use crate::{pagination, typeset};
use krilla::{
    Data,
    annotation::{Annotation, LinkAnnotation, Target},
    destination::{Destination, XyzDestination},
    geom::{Point, Rect},
    page::PageSettings,
    paint::Fill,
    surface::Surface,
    text::{Font, GlyphId, KrillaGlyph},
};
use std::{num::NonZeroU32, ops::Range};

/// An immutable object in thousandths of the surrounding em.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Object {
    pub id: usize,
    pub width: u32,
    pub up: u32,
    pub down: u32,
}

/// A linked part of a drawing. All coordinates are relative to its
/// baseline in thousandths of the surrounding em, with positive y down.
#[derive(Clone, Copy, Debug)]
pub struct ObjectLink {
    pub paragraph: usize,
    pub x: f32,
    pub y: f32,
    pub width: f32,
    pub height: f32,
    pub folio: Option<ObjectFolio>,
}

/// A page caption at the baseline of a part of an inline drawing.
/// The slot follows the drawing's scale, including a wrapped equation.
#[derive(Clone, Copy, Debug)]
pub struct ObjectFolio {
    pub face: usize,
    pub size: f32,
    pub gap: f32,
    pub width: f32,
    pub baseline: f32,
    pub ink: Option<[u8; 3]>,
}

mod ams_align;
pub mod book;
mod cache;
pub mod callout;
pub mod footnotes;
pub mod japanese;
pub mod measurement;
pub mod multicol;
pub use super::words::Hyphenation;
use book::{Book, Heading, Titles};
pub use cache::LineCache;
mod equations;
pub use equations::{MathBreak, MathFragment};
mod glue;
mod grid;
mod label;
mod list;
pub mod text_box;
pub use glue::Leader;
pub use glue::{Flex, Glue};
pub(super) mod output;
pub use output::{
    BookTarget, DiagramPath, Page, SlideBall, SlideCell, SlideLayer, SlideLine, SlideTable,
};
mod bookmarks;
mod deferred;
mod outline;
pub use deferred::{Deferred, Labels};
mod latin;
#[cfg(feature = "layout-trace")]
mod layout_trace;
mod reader;
mod runs;
mod slides;
mod spelling;
use runs::{Content, Run, prepare};
pub use slides::{Panel, Slide, SlideFonts, slide_pages};

/// First face of a complete Latin Modern Mono family. A class can adjust
/// the physical size after parsing the initial, nominal style.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Typewriter(pub usize);

impl Typewriter {
    pub fn at(self, design: f32) -> usize {
        self.0 + [8.5, 9.5, 11.5].partition_point(|size| design >= *size)
    }

    fn resize(self, face: usize, design: f32) -> Option<usize> {
        (self.0..self.0 + 4)
            .contains(&face)
            .then(|| self.at(design))
    }
}

#[test]
fn typewriter_size_changes_keep_the_family_optional_and_local() {
    let family = Typewriter(22);
    assert_eq!(family.at(8.), 22);
    assert_eq!(family.at(9.), 23);
    assert_eq!(family.at(10.95), 24);
    assert_eq!(family.resize(24, 12.), Some(25));
    assert_eq!(family.resize(22, 10.), Some(24));
    assert_eq!(family.resize(21, 9.), None);
    assert_eq!(family.resize(26, 9.), None);
}

/// Select the em for quarter spacing when the two sides have different sizes.
#[derive(Default, Clone, Copy, PartialEq)]
pub enum QuarterEm {
    #[default]
    Body,
    Math,
    Base,
}

/// Spacing policy for a single paragraph, supplied by the layout program.
#[derive(Default, Clone, Copy, PartialEq)]
pub struct Spacing {
    pub quarter: QuarterEm,
    pub separate_sizes: bool,
}

#[derive(Default, Clone, Copy, Debug, PartialEq)]
pub enum Alignment {
    #[default]
    Justify,
    Left,
    Center,
    Right,
}

/// Horizontal inset of the first line and extra vertical space before
/// the paragraph (both in points). No extra space crosses a page break.
#[derive(Default, Clone, Copy, PartialEq)]
pub struct Block {
    pub align: Alignment,
    pub indent: u32,
    pub before: u32,
}

/// A page slot gives a fixed or initial width. Both the sample and
/// the resolved numeral use the surrounding text face and size.
#[derive(Clone, PartialEq)]
pub struct PageSlot {
    pub target: usize,
    pub sample: String,
    /// Align a final slot with the right edge, as in a table of contents.
    pub trailing: bool,
    pub description: String,
}

#[derive(Clone, PartialEq)]
struct Reservation {
    sample: String,
    description: String,
    run: usize,
    kind: ReservationKind,
}

#[derive(Clone, Copy, PartialEq)]
enum ReservationKind {
    Page {
        target: usize,
        trailing: bool,
        automatic: bool,
    },
    Deferred(usize),
}

#[derive(Default, Clone, Copy, Debug, Eq, PartialEq, Hash)]
struct Extent {
    width: u64,
    up: u64,
    down: u64,
}

/// Paragraph-local English typesetting. Word spacing is independent
/// of the optional dictionary that supplies break opportunities.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct English {
    pub hyphenation: Option<Hyphenation>,
}

/// A link covers the styled text or inline math preceding the closing mark.
/// Only local document positions and printable HTTP(S) addresses are supported.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Hyperlink {
    Paragraph(usize),
    Web(std::sync::Arc<str>),
}

pub use crate::typeset::web_address;

/// The class skip before an AMS block. Explicit paragraph spacing, title
/// material and the interior of a multi-line formula remain fixed.
#[derive(Clone, Copy, Default, PartialEq, Eq)]
#[cfg_attr(feature = "layout-trace", derive(Debug))]
pub enum ArticleSkip {
    #[default]
    Fixed,
    Author,
    Abstract,
    Contents,
    TocEntry,
    BibliographyItem,
    Address,
    Email,
    Section,
    Minor,
    Theorem,
    Proof,
    FigureCaption(book::CaptionSettings),
    TableCaption(book::CaptionSettings),
    Alignment,
    AlignmentRow,
}

impl ArticleSkip {
    fn captions(self) -> Option<book::CaptionSettings> {
        match self {
            Self::FigureCaption(style) | Self::TableCaption(style) => Some(style),
            _ => None,
        }
    }

    fn caption(self) -> bool {
        self.captions().is_some()
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct SlideAlignment {
    first: bool,
    jot: u32,
}

#[derive(Clone, Copy, PartialEq)]
struct OutlineLinks {
    title: bool,
    page: bool,
    leaders: [u8; 3],
}

#[derive(Clone, Default, PartialEq)]
pub struct Paragraph {
    bookmarks: Vec<bookmarks::Bookmark>,
    outline_links: Option<OutlineLinks>,
    /// Destination of a generated contents row, independent of its ink.
    pub contents_target: Option<usize>,
    reader: Option<Box<reader::List>>,
    callouts: Vec<callout::Layer>,
    multicol: Option<multicol::Column>,
    pub english: Option<std::sync::Arc<English>>,
    /// Measure Latin lines by their glyphs, with the top skip supplied
    /// by the article at page breaks.
    pub article_ink: bool,
    article_japanese: Option<book::ArticleJapanese>,
    pub lmodern: bool,
    /// Extend the URL alphabet and add stretch in qualified names.
    pub xurl: bool,
    pub article_skip: ArticleSkip,
    /// Includes all paragraphs and displays of the boxed AMS abstract.
    article_summary: bool,
    /// Outgoing skip of a theorem or proof that may span several
    /// paragraphs. Its flexibility survives an equal incoming skip.
    pub article_after: ArticleSkip,
    /// A color boundary on the vertical list hides the previous skip
    /// from LaTeX's \addvspace at the next statement or section.
    pub article_separate_skips: bool,
    /// An explicit paragraph boundary before this block. A display
    /// then opens a paragraph with a zero-height first text line.
    pub article_paragraph_start: bool,
    article_head_space: Option<usize>,
    article_label_end: usize,
    article_control_space: Option<usize>,
    article_corrections: Vec<usize>,
    article_joins: Vec<Range<usize>>,
    // The optional families need not be installed in one fixed order.
    article_designs: [Option<usize>; 4],
    article_title: bool,
    // None for body and ordinary marked footnotes, true at the first credit.
    article_note: Option<bool>,
    marks: Option<Box<footnotes::Marks>>,
    text: String,
    item: Option<Box<list::Item>>,
    article_list: Option<Box<list::Article>>,
    article_fields: Option<Box<ams_align::Fields>>,
    runs: Vec<Run>,
    /// An explicit point size is independent of class-defined design steps.
    pub font_points: Option<FontPoints>,
    glues: Vec<Glue>,
    // Byte positions of discardable \newblock skips in manual bibliographies.
    bibliography_spaces: Vec<usize>,
    leaders: Vec<(usize, Leader)>,
    text_boxes: Vec<text_box::Bounds>,
    slots: Vec<Reservation>,
    // Rows share one line box. Vertical displacements are above its final baseline.
    multline: Vec<(Object, u32)>,
    equation: Option<Box<equations::Equation>>,
    cells: Vec<Vec<String>>,
    colors: Vec<(usize, [u8; 3])>,
    references: Vec<(Range<usize>, Hyperlink)>,
    /// A display formula, distinct from a drawing of the same dimensions.
    pub display_math: bool,
    // Unrounded edges of an intact TeX display in millionths of an em.
    // A broken display has its own envelope derived from its rows.
    display_bounds: Option<[u32; 2]>,
    pub composition: japanese::BlockStyle,
    inline_cuts: Vec<japanese::InlineSpace>,
    inline_advances: Option<std::collections::BTreeMap<usize, japanese::MathAdvance>>,
    inline_ink: equations::InlineInk,
    /// A display tag, right-aligned unless the class selects the left margin.
    pub end_label: Option<String>,
    tag_parentheses: bool,
    left_label: bool,
    pub heading: Option<Heading>,
    pub block: Block,
    /// Inset on each side, in PDF points. It also applies on continuation lines.
    pub side_inset: u32,
    /// Space retained above the first line even at a page start, in millipoints.
    pub top_space: u32,
    /// A minimum first-line ascent (millipoints), e.g. the class's title
    /// topskip. A taller formula still reserves its full natural height.
    pub first_ascent: u32,
    /// Baseline distance between lines of this paragraph, in millipoints.
    /// Ink clearance and taller inline objects may increase this distance.
    pub line_pitch: Option<NonZeroU32>,
    pub spacing: Spacing,
    /// Forbid page breaks inside this paragraph or immediately after it.
    pub keep_whole: bool,
    pub keep_next: bool,
    /// Use the whole text frame in a two-column body. Group consecutive
    /// paragraphs with keep_next when a caption belongs to the same panel.
    pub full_width: bool,
    /// A fixed presentation frame or an absolute rectangle on that frame.
    pub slide: Option<Box<Slide>>,
    slide_counter: Option<slides::Counter>,
    slide_breaks: Option<Box<slides::Breaks>>,
    // Additional space after the line containing each UTF-8 boundary.
    slide_skips: Vec<(usize, u32)>,
    line_gaps: Vec<(usize, i32)>,
    // Byte positions of explicitly Latin § and Japanese – ¼ ½ ¾. The same
    // paragraph may contain their unmarked counterparts.
    script_signs: Vec<usize>,
    slide_format: Option<slides::Format>,
    // Extra alignment spacing in thousandths of a TeX point.
    slide_alignment: Option<SlideAlignment>,
    slide_cell: Option<Box<slides::Cell>>,
    /// A full-bleed colour layer, including the fractional paper edges.
    pub slide_fill: Option<[u8; 3]>,
    slide_stripe: Option<Box<slides::Stripe>>,
    /// Place this paragraph below the body, on the page containing
    /// the indicated (body paragraph, byte). Supply attachments last.
    pub bottom_at: Option<(usize, usize)>,
}

/// Local size in points. A zero baseline keeps the paragraph's own
/// line spacing. Class-specific conversion to PDF units runs after input.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct FontPoints {
    pub size: f32,
    pub leading: f32,
}
impl FontPoints {
    pub fn parse(spec: &str) -> Result<Self, &'static str> {
        let Some((n, pitch)) = spec.split_once(' ') else {
            return Err("missing font size or leading");
        };
        let number = |s: &str| s.parse::<f32>().ok().filter(|v| v.is_finite());
        let size = number(n)
            .filter(|v| (1.0..=128.0).contains(v))
            .ok_or("invalid explicit font size")?;
        let leading = number(pitch)
            .filter(|v| *v == 0. || (1.0..=256.0).contains(v))
            .ok_or("invalid explicit leading")?;
        Ok(Self { size, leading })
    }
}

impl Paragraph {
    /// Supply the height and depth of a display in millionths of an em.
    /// Both must round to the dimensions of its single drawing object.
    pub fn set_display_bounds(&mut self, edges: [u32; 2]) -> Result<(), &'static str> {
        let [run] = self.runs.as_slice() else {
            return Err("expected a single display");
        };
        let Content::Object(obj) = run.content else {
            return Err("expected a display object");
        };
        if edges.map(|v| (u64::from(v) + 500) / 1000) != [u64::from(obj.up), u64::from(obj.down)] {
            return Err("inconsistent display bounds");
        }
        self.display_bounds = Some(edges);
        Ok(())
    }

    /// Keep the proportional text and formula designs of amsart.
    /// Only the Japanese runs use the class's full-width cell.
    pub fn article_japanese(&mut self, mode: book::ArticleJapanese, normal: f32) {
        if !self.article_ink {
            return;
        }
        self.article_japanese = Some(mode);
        for run in &mut self.runs {
            if run.face < 2
                && matches!(run.content, Content::Text)
                && japanese::horizontal::ideographic(&self.text[run.start..])
            {
                let size = run.size.unwrap_or(normal * 72. / 72.27);
                run.size = Some(size * 0.96222);
            }
        }
    }

    /// Signed PDF millipoints following a hard break. Unlike a new
    /// paragraph this leaves the role, indent and footnote anchor intact.
    pub fn space_after_break(&mut self, gap: i32) -> Result<(), &'static str> {
        if !self.text.ends_with('\n') {
            return Err("line gap without a break");
        }
        self.line_gaps.push((self.byte_len(), gap));
        Ok(())
    }

    /// Use the article's Latin font metrics, including the optional
    /// italic family. AMS titles set wider interword glue in capitals.
    pub fn article_metrics(&mut self, italic: Option<usize>, title: bool) {
        self.article_ink = true;
        self.article_title = title;
        self.composition.italic = italic;
    }

    /// Select the metric tables only for the optional faces actually loaded.
    pub fn article_fonts(&mut self, fonts: SlideFonts, title: bool) {
        self.article_metrics(fonts.italic, title);
        self.composition.mono = fonts.mono;
        self.article_designs = [
            fonts.tiny_roman,
            fonts.footnote_roman,
            fonts.small_bold,
            fonts.script_bold,
        ];
    }

    /// amsart prints \textit{Date}: followed by a control space.
    /// The colon is upright and the space ignores its sentence factor.
    pub fn article_date_label(&mut self, italic: usize, upright: usize, size: Option<f32>) {
        self.article_credit_label("Date", italic, upright, size);
        // Unlike the email label's \space, this control space ignores
        // the extra width applied after a colon.
        self.article_control_space = Some(self.text.len() - 1);
    }

    pub fn article_credit_label(
        &mut self,
        name: &str,
        italic: usize,
        upright: usize,
        size: Option<f32>,
    ) {
        self.styled_text(name, italic, size);
        self.italic_correction();
        self.styled_text(": ", upright, size);
    }

    /// An explicit \/ is retained even immediately before punctuation.
    pub fn italic_correction(&mut self) {
        self.article_corrections.push(self.text.len());
    }

    /// LaTeX's \sw@slant removes the preceding skip before inserting
    /// the correction, then puts the skip back.
    pub fn article_initial_correction(&mut self) {
        let end = self.text.strip_suffix(' ').unwrap_or(&self.text).len();
        if end > 0 && self.article_corrections.last().is_none_or(|&n| n < end) {
            self.article_corrections.push(end);
        }
    }

    /// amsthm wraps the counter in \textup. Its initial correction
    /// reaches back across the preceding space, even in upright bold.
    pub fn article_theorem_number(&mut self, number: &str) -> Result<(), &'static str> {
        let name = self
            .text
            .strip_suffix(number)
            .and_then(|s| s.strip_suffix(' '))
            .ok_or("missing theorem number")?;
        if number.is_empty()
            || self
                .article_corrections
                .last()
                .is_some_and(|&n| n >= name.len())
        {
            return Err("invalid theorem number boundary");
        }
        self.article_corrections.push(name.len());
        Ok(())
    }

    /// The class supplies these separators. Keep them distinguishable from
    /// commas and conjunctions inside an author's own name.
    pub fn mark_author_separator(&mut self, start: usize) {
        if self.article_skip == ArticleSkip::Author
            && matches!(self.text.get(start..), Some(", " | " AND " | ", AND "))
        {
            self.article_joins.push(start..self.text.len());
        }
    }

    /// An optional upright note interrupts the theorem heading. Resume
    /// its initial font for punctuation, preserving plain-text offsets.
    pub fn article_head_punctuation(&mut self, stop: bool) {
        let (face, size) = self.runs.first().map_or((0, None), |r| (r.face, r.size));
        if stop {
            self.article_head_space = Some(self.text.len() + 1);
        } else if self.article_skip == ArticleSkip::Proof {
            self.article_head_space = Some(self.text.len());
        }
        self.styled_text(if stop { ". " } else { " " }, face, size);
        if self.article_skip == ArticleSkip::Proof {
            self.finish_article_label();
        }
    }

    /// The proof heading and bibliography marker are already packed
    /// when amsart adjusts or breaks the rest of the paragraph.
    pub fn finish_article_label(&mut self) {
        self.article_label_end = self.text.len();
    }

    /// The AMS abstract list has a 3pc margin on each side. Keep the
    /// fractional PDF measure when the compositor chooses line endings.
    pub fn article_abstract(&mut self) {
        self.article_skip = ArticleSkip::Abstract;
        self.continue_abstract();
    }

    pub fn continue_abstract(&mut self) {
        self.article_summary = true;
        self.composition.side = Some(36. * 72. / 72.27);
        self.keep_whole = true;
        self.keep_next = true;
    }

    /// Group first-page credit lines under the AMS footnote rule.
    pub fn article_note(&mut self, first: bool) {
        self.article_note = Some(first);
    }

    /// Set the left margin of continuation lines in PDF points. A marker
    /// on the first line stays in the text, retaining its link and offsets.
    pub fn hanging_indent(&mut self, points: f32) {
        self.block.indent = 0;
        self.composition.side = Some(points.max(0.));
        self.composition.left_only = true;
        self.composition.hanging = true;
    }

    /// Apply a declared size to the assembled display, including all
    /// pieces of a wrapped or multi-line formula.
    pub fn set_display_points(&mut self, points: FontPoints) {
        self.font_points = Some(points);
        for run in &mut self.runs {
            run.points = Some(points);
        }
    }

    // An explicit pitch affects the whole paragraph. Changing one word
    // must not accidentally change the baseline grid around it.
    fn explicit_pitch(&self) -> Option<f32> {
        let lead = self.runs.iter().find_map(|r| r.points)?.leading;
        (lead > 0.
            && self.runs.iter().all(|r| {
                matches!(r.content, Content::Glue(_)) || r.points.is_some_and(|p| p.leading == lead)
            }))
        .then_some(lead)
    }

    /// Set the initial color of an already-assembled display.
    pub fn set_initial_ink(&mut self, color: [u8; 3]) {
        if self.colors.first().is_some_and(|c| c.0 == 0) {
            self.colors.remove(0);
        }
        if color != [0; 3] {
            self.colors.insert(0, (0, color));
        }
    }

    /// Change paint without introducing a font boundary. Resolve byte
    /// offsets against the completed glyph clusters in prepare.
    pub fn set_ink(&mut self, color: [u8; 3]) {
        let at = self.text.len();
        if self.colors.last().is_some_and(|(byte, _)| *byte == at) {
            self.colors.pop();
        }
        if self.colors.last().map_or([0; 3], |&(_, c)| c) != color {
            self.colors.push((at, color));
        }
    }

    /// Plain text in layout order, counting each object as U+FFFC.
    pub fn plain_text(&self) -> &str {
        &self.text
    }

    /// Byte offset in the paragraph, counting each object as U+FFFC.
    pub fn byte_len(&self) -> usize {
        self.text.len()
    }

    pub fn text(&mut self, text: &str) {
        self.styled_text(text, 0, None);
    }

    pub fn mark_section_sign(&mut self) {
        self.mark_script_sign();
    }

    /// The next character is an explicit word space, Latin § or Japanese dash or fraction.
    pub fn mark_script_sign(&mut self) {
        self.script_signs.push(self.text.len());
    }

    fn script_mark_at(&self, byte: usize) -> bool {
        self.script_signs.binary_search(&byte).is_ok()
    }

    /// A zero-based body font and optional size in points. Coalesce adjacent
    /// identical styles so an embedding alone never prevents a ligature.
    pub fn styled_text(&mut self, text: &str, face: usize, size: Option<f32>) {
        self.append_text(text, face, size, runs::TextForm::Ordinary);
    }

    fn append_text(&mut self, text: &str, face: usize, size: Option<f32>, form: runs::TextForm) {
        if text.is_empty() {
            return;
        }
        // A proof label can end in the same face that starts the body.
        // The two still have independent expansion when painting the line.
        if self.article_label_end == self.text.len()
            || !self.runs.last().is_some_and(|r| {
                matches!(r.content, Content::Text)
                    && r.form == form
                    && r.face == face
                    && r.size == size
                    && r.points == self.font_points
            })
        {
            self.runs.push(Run {
                points: self.font_points,
                start: self.text.len(),
                face,
                size,
                form,
                content: Content::Text,
            });
        }
        self.text.push_str(text);
    }

    /// Attach a link without re-inserting the text or changing its style.
    /// Existing automatic references cannot be nested in another link.
    pub fn link_from(&mut self, start: usize, target: Hyperlink) -> bool {
        if !self.text.is_char_boundary(start)
            || self.references.last().is_some_and(|(r, _)| r.end > start)
            || matches!(&target, Hyperlink::Web(uri) if !web_address(uri))
        {
            return false;
        }
        if start < self.text.len() {
            // A single manual link may cross a text / inline formula
            // boundary. Join only touching ranges with the same target.
            if let Some((span, previous)) = self.references.last_mut()
                && span.end == start
                && *previous == target
            {
                span.end = self.text.len();
            } else {
                self.references.push((start..self.text.len(), target));
            }
        }
        true
    }

    /// Typeset ordinary text with an internal link to a zero-based paragraph.
    pub fn reference(&mut self, text: &str, face: usize, size: Option<f32>, target: usize) {
        let start = self.text.len();
        self.styled_text(text, face, size);
        self.references
            .push((start..self.text.len(), Hyperlink::Paragraph(target)));
    }

    /// The printed link under a glyph, even if wrapped over several lines.
    pub fn reference_caption(&self, byte: usize, target: usize) -> Option<&str> {
        let i = self.references.partition_point(|(r, _)| r.end <= byte);
        let (range, link) = self.references.get(i)?;
        if range.contains(&byte) && *link == Hyperlink::Paragraph(target) {
            self.text.get(range.clone())
        } else {
            None
        }
    }

    pub fn navigation_level(&self) -> Option<i8> {
        self.bookmarks
            .last()
            .map(|b| b.level)
            .or_else(|| match self.heading {
                Some(book::Heading::Chapter(_)) => Some(0),
                Some(book::Heading::Section(_)) => Some(1),
                None => None,
            })
    }

    /// Select the clickable areas of a contents row. Keep the original
    /// references for source mapping and reserve the page number even
    /// when the printed page is not itself a link.
    pub fn outline_links(&mut self, title: bool, page: bool, leaders: [u8; 3]) {
        self.outline_links = Some(OutlineLinks {
            title,
            page,
            leaders,
        });
    }

    /// Link a reserved page number to the first line of its target.
    pub fn page_reference(&mut self, slot: PageSlot, face: usize, size: Option<f32>) {
        self.reserve_page(slot, face, size, false);
    }

    /// Start with the given sample and grow the reservation on overflow.
    /// Page placement and line breaking may change before painting.
    pub fn auto_page_reference(&mut self, slot: PageSlot, face: usize, size: Option<f32>) {
        self.reserve_page(slot, face, size, true);
    }

    fn reserve_page(&mut self, slot: PageSlot, face: usize, size: Option<f32>, automatic: bool) {
        let start = self.text.len();
        let target = slot.target;
        self.page_number(slot, face, size, automatic);
        self.references
            .push((start..self.text.len(), Hyperlink::Paragraph(target)));
    }

    /// Reserve a live page number without creating a clickable region.
    pub fn page_number(&mut self, slot: PageSlot, face: usize, size: Option<f32>, automatic: bool) {
        let kind = ReservationKind::Page {
            target: slot.target,
            trailing: slot.trailing,
            automatic,
        };
        self.reserve(slot.sample, slot.description, face, size, kind);
    }

    /// One indivisible inline text box. The computation may be reused at
    /// several positions, each with its own font, dependencies and result.
    pub fn deferred_text(
        &mut self,
        id: usize,
        sample: &str,
        description: String,
        face: usize,
        size: Option<f32>,
    ) {
        self.reserve(
            sample.to_owned(),
            description,
            face,
            size,
            ReservationKind::Deferred(id),
        );
    }

    fn reserve(
        &mut self,
        sample: String,
        description: String,
        face: usize,
        size: Option<f32>,
        kind: ReservationKind,
    ) {
        let start = self.text.len();
        self.runs.push(Run {
            points: self.font_points,
            start,
            face,
            size,
            form: Default::default(),
            content: Content::Page(self.slots.len()),
        });
        self.text.push('\u{fffc}');
        self.slots.push(Reservation {
            sample,
            description,
            run: self.runs.len() - 1,
            kind,
        });
    }

    pub fn object(&mut self, object: Object) {
        self.styled_object(object, None);
    }

    pub fn styled_object(&mut self, object: Object, size: Option<f32>) {
        self.append_object(object, size, Default::default());
    }

    /// An unbroken inline formula, or the final box of a split formula.
    pub fn styled_inline_math(&mut self, object: Object, size: Option<f32>) {
        self.append_object(object, size, runs::TextForm::MathEnd);
    }

    fn append_object(&mut self, object: Object, size: Option<f32>, form: runs::TextForm) {
        self.runs.push(Run {
            points: self.font_points,
            start: self.text.len(),
            face: 0,
            size,
            form,
            content: Content::Object(object),
        });
        self.text.push('\u{fffc}');
    }

    pub fn grid(cells: Vec<Vec<String>>, face: usize, size: Option<f32>) -> Self {
        let mut p = Self {
            cells,
            ..Self::default()
        };
        p.runs.push(Run {
            points: None,
            start: 0,
            face,
            size,
            form: Default::default(),
            content: Content::Grid,
        });
        p.text.push('\u{fffc}');
        p
    }

    /// Place one unbreakable derivation. The tag shares only the last row.
    pub fn multline(rows: Vec<Object>, gap: u32, size: Option<f32>) -> Result<Self, Error> {
        if rows.len() < 2 || rows.iter().any(|r| r.width == 0) {
            return Err(Error::Geometry);
        }
        let (envelope, parts) = equations::stack(rows, gap)?;
        let mut p = Self::styled_display(envelope, size);
        p.multline = parts;
        p.block.align = Alignment::Left;
        Ok(p)
    }

    pub fn display(object: Object) -> Self {
        Self::styled_display(object, None)
    }

    pub fn styled_display(object: Object, size: Option<f32>) -> Self {
        let mut p = Self {
            block: Block {
                align: Alignment::Center,
                ..Block::default()
            },
            ..Self::default()
        };
        p.styled_object(object, size);
        p
    }
}

// Class dimensions are expressed in TeX points. The page breaker works
// in thousandths of a PDF point (bp), including the baseline pitch.
fn tex_pitch(milli: u64) -> u64 {
    (milli * 7200 + 3613) / 7227
}

#[derive(Clone)]
struct Row {
    table: Option<Box<japanese::table::Placement>>,
    paragraph: usize,
    glyphs: Range<usize>,
    up: u64,
    down: u64,
    baseline: u64,
    before: u64,
    pitch: Option<NonZeroU32>,
    inset: f32,
    right: bool,
    // Absolute left edge in points and line measure in body font units.
    area: Option<(f32, u32)>,
    locked: bool,
    // The first row of a box placed above the page's text area.
    top_float: bool,
    // Space above the ink of an AMS float or opening display when
    // the list begins with a box other than the first visible row.
    top_padding: Option<u32>,
    // The vertical list already includes all required interline glue
    // in "before". An explicit zero skip must remain zero.
    exact_gap: bool,
    // Decisions made while assembling the jsclasses vertical list.
    // Pagination must use the same skips, including after a moved float.
    short_display: bool,
    replaces_below_display: bool,
    // Retain the actual break even when the current page penalty is zero.
    divided_word: bool,
    // Horizontal expansion of eligible Latin text, in thousandths.
    expansion: i8,
    // Cost of starting a page here. The line cache carries the cost of
    // a split word. Add the paragraph edge costs after restoring it.
    page_penalty: i32,
    extra: u64,
    // Prefix through this line, (last footnote row + 1, insertion skip).
    note_rule: (u32, u32),
}

mod columns;
mod cuts;
mod tex_cost;
#[cfg(test)]
fn pages(
    rows: &mut [Row],
    lengths: &[NonZeroU32],
    height: NonZeroU32,
    leading: NonZeroU32,
    gap: u32,
) -> Result<pagination::Layout, Error> {
    cuts::pages(
        rows,
        lengths,
        height,
        leading,
        gap,
        book::PageStyle::Standard,
    )
}

/// Break Japanese text with inline objects, then paginate the resulting
/// lines. The paint callback is invoked once per placed object, after search.
/// Its arguments are the surface, object ID and baseline x and y in points.
pub fn render(
    paragraphs: &[Paragraph],
    font: Vec<u8>,
    s: &Settings,
    min_gap: f32,
    max_pieces: usize,
    mut paint: impl FnMut(&mut Surface<'_>, usize, f32, f32),
) -> Result<Vec<u8>, Error> {
    render_with_fonts(
        paragraphs,
        vec![font],
        s,
        min_gap,
        max_pieces,
        |surface, id, x, y, _| paint(surface, id, x, y),
    )
}

/// Use each run's body font and size for measurement and drawing. The
/// object painter receives its local em size in points as the last argument.
pub fn render_with_fonts(
    paragraphs: &[Paragraph],
    bodies: Vec<Vec<u8>>,
    s: &Settings,
    min_gap: f32,
    max_pieces: usize,
    mut paint: impl FnMut(&mut Surface<'_>, usize, f32, f32, f32),
) -> Result<Vec<u8>, Error> {
    render_with_ink(
        paragraphs,
        bodies,
        s,
        min_gap,
        max_pieces,
        |surface, id, x, y, size, _| paint(surface, id, x, y, size),
    )
}

/// The painter receives the local em in points and the same RGB ink as
/// adjacent text. The callback paints the object, including rules.
pub fn render_with_ink(
    paragraphs: &[Paragraph],
    bodies: Vec<Vec<u8>>,
    s: &Settings,
    min_gap: f32,
    max_pieces: usize,
    paint: impl FnMut(&mut Surface<'_>, usize, f32, f32, f32, [u8; 3]),
) -> Result<Vec<u8>, Error> {
    render_observed(paragraphs, bodies, s, min_gap, max_pieces, paint, None)
}

/// Observe the final advance rectangles in drawing order. The label
/// (if present) shares the source of its display object. Discard all
/// observations on error.
pub fn render_observed(
    paragraphs: &[Paragraph],
    bodies: Vec<Vec<u8>>,
    s: &Settings,
    min_gap: f32,
    max_pieces: usize,
    paint: impl FnMut(&mut Surface<'_>, usize, f32, f32, f32, [u8; 3]),
    observe: Option<&mut dyn FnMut(super::Placement)>,
) -> Result<Vec<u8>, Error> {
    render_book(
        paragraphs,
        bodies,
        &Book::symmetric(s.clone()),
        min_gap,
        max_pieces,
        paint,
        observe,
    )
}

/// Page-specific margins and running matter are applied after breaking lines.
pub fn render_book(
    paragraphs: &[Paragraph],
    bodies: Vec<Vec<u8>>,
    book: &Book,
    min_gap: f32,
    max_pieces: usize,
    paint: impl FnMut(&mut Surface<'_>, usize, f32, f32, f32, [u8; 3]),
    observe: Option<&mut dyn FnMut(super::Placement)>,
) -> Result<Vec<u8>, Error> {
    render_book_traced(
        paragraphs,
        bodies,
        book,
        min_gap,
        max_pieces,
        paint,
        BookTrace {
            placements: observe,
            phase: &mut |_| {},
        },
    )
}

/// Completed phases, in order. Serialization starts after Drawing.
#[derive(Clone, Copy, Debug)]
pub enum BookPhase {
    Fonts,
    Lines,
    Pages,
    Drawing,
}

pub struct BookTrace<'a, 'b> {
    pub placements: Option<&'a mut dyn FnMut(super::Placement)>,
    pub phase: &'b mut dyn FnMut(BookPhase),
}

/// Same layout as render_book, reporting four boundaries per book.
pub fn render_book_traced(
    paragraphs: &[Paragraph],
    bodies: Vec<Vec<u8>>,
    book: &Book,
    min_gap: f32,
    max_pieces: usize,
    paint: impl FnMut(&mut Surface<'_>, usize, f32, f32, f32, [u8; 3]),
    trace: BookTrace<'_, '_>,
) -> Result<Vec<u8>, Error> {
    render_book_with_cache(
        paragraphs, bodies, book, min_gap, max_pieces, paint, trace, None,
    )
}

/// A caller may keep prepared paragraphs across edits. Pagination, resolved
/// references, placement callbacks and painting run on every call.
pub fn render_book_with_cache(
    paragraphs: &[Paragraph],
    bodies: Vec<Vec<u8>>,
    book: &Book,
    min_gap: f32,
    max_pieces: usize,
    paint: impl FnMut(&mut Surface<'_>, usize, f32, f32, f32, [u8; 3]),
    trace: BookTrace<'_, '_>,
    cache: Option<&mut LineCache>,
) -> Result<Vec<u8>, Error> {
    render_book_deferred(
        paragraphs, bodies, book, min_gap, max_pieces, paint, trace, cache, None,
    )
}

pub fn render_book_deferred(
    paragraphs: &[Paragraph],
    bodies: Vec<Vec<u8>>,
    book: &Book,
    min_gap: f32,
    max_pieces: usize,
    paint: impl FnMut(&mut Surface<'_>, usize, f32, f32, f32, [u8; 3]),
    trace: BookTrace<'_, '_>,
    cache: Option<&mut LineCache>,
    deferred: Option<Deferred<'_>>,
) -> Result<Vec<u8>, Error> {
    let data: Vec<Data> = bodies.into_iter().map(Data::from).collect();
    layout_book_deferred(
        paragraphs,
        &data,
        book,
        min_gap,
        max_pieces,
        pdf_target(paint),
        trace,
        cache,
        deferred,
    )
}

/// Create the PDF target independently of pagination. A preview can replay
/// the exact pages it displayed without re-evaluating document effects.
pub fn pdf_target(
    paint: impl FnMut(&mut Surface<'_>, usize, f32, f32, f32, [u8; 3]),
) -> impl BookTarget<Output = Vec<u8>> {
    output::Pdf {
        pdf: krilla::Document::new(),
        fonts: Vec::new(),
        object: paint,
    }
}

/// Run the same shaping, pagination and placement for any drawing target.
/// Borrow immutable font data so a preview can retain faces across edits.
pub fn layout_book<T: BookTarget>(
    paragraphs: &[Paragraph],
    data: &[Data],
    book: &Book,
    min_gap: f32,
    max_pieces: usize,
    target: T,
    trace: BookTrace<'_, '_>,
    cache: Option<&mut LineCache>,
) -> Result<T::Output, Error> {
    layout_book_deferred(
        paragraphs, data, book, min_gap, max_pieces, target, trace, cache, None,
    )
}

pub fn layout_book_deferred<T: BookTarget>(
    paragraphs: &[Paragraph],
    data: &[Data],
    book: &Book,
    min_gap: f32,
    max_pieces: usize,
    mut target: T,
    trace: BookTrace<'_, '_>,
    cache: Option<&mut LineCache>,
    deferred: Option<Deferred<'_>>,
) -> Result<T::Output, Error> {
    let mut observe = trace.placements;
    book.validate()?;
    let s = &book.settings;
    if paragraphs.is_empty() {
        return Err(Error::Empty);
    }
    if !s.japanese || s.joint || s.manuscript.is_some() || !min_gap.is_finite() || min_gap < 0. {
        return Err(Error::Geometry);
    }
    let arranged = slides::fit(paragraphs, data, book, min_gap, max_pieces)?;
    let paragraphs = arranged.as_deref().unwrap_or(paragraphs);
    target.prepare(data)?;
    if data.is_empty() {
        return Err(Error::Font);
    }
    let mut shapers = data
        .iter()
        .map(|d| Shaper::new(d.as_ref()))
        .collect::<Result<Vec<_>, _>>()?;
    let roman_ink = book
        .composition
        .as_ref()
        .and_then(japanese::ptex::Roman::read);
    // JS supplies its own lineskip and validates actual line extents
    // below. The generic 2bp minimum exceeds a standard article's 2pt.
    if book.frame.is_some() && book.composition.is_none() && s.size + min_gap > s.leading {
        return Err(Error::Geometry);
    }
    let mut geo = Geometry::for_body(s, &shapers[0], book.width(), book.height(), book.frame)?;
    geo.breaks = book.policy();
    geo.display_margin = (japanese::display_margin(book) / geo.scale).floor() as u32;
    geo.inline_margin = japanese::inline_margin(book).map(|m| (m / geo.scale).floor() as u32);
    geo.display_shift = (japanese::display_shift(book) / geo.scale).floor() as u32;
    if book.composition.is_some() {
        // A full-width rule and a row of whole ems round upwards in the
        // shaper. Use the same unit and rounding for fractional frames.
        let units = book.width() * f64::from(shapers[0].face.units_per_em()) / f64::from(s.size);
        geo.width = NonZeroU32::new(units.ceil() as u32).ok_or(Error::Geometry)?;
    }
    let narrow = if let Some(c) = book.columns {
        if !c.gutter.is_finite() || c.gutter < 0. || c.start > paragraphs.len() {
            return Err(Error::Geometry);
        }
        let width = (book.width() - f64::from(c.gutter)) / 2.;
        let mut narrow = Geometry::for_body(s, &shapers[0], width, book.height(), book.frame)?;
        narrow.breaks = geo.breaks;
        if book.composition.is_some() {
            let units = width * f64::from(shapers[0].face.units_per_em()) / f64::from(s.size);
            narrow.width = NonZeroU32::new(units.ceil() as u32).ok_or(Error::Geometry)?;
        }
        Some(narrow)
    } else {
        None
    };
    let geometry = |i: usize| {
        let parent = paragraphs[i].bottom_at.map_or(i, |(anchor, _)| anchor);
        if let (Some(c), Some(n)) = (book.columns, &narrow)
            && parent >= c.start
            && !paragraphs.get(parent).is_some_and(|p| p.full_width)
        {
            n
        } else {
            &geo
        }
    };
    let columns = japanese::table::fit_columns(
        paragraphs,
        data,
        geometry,
        japanese::table_margin(book),
        max_pieces,
    )?;
    let paragraphs = columns.as_deref().unwrap_or(paragraphs);
    let labels = slides::fit_labels(paragraphs, &mut shapers)?;
    let paragraphs = labels.as_deref().unwrap_or(paragraphs);
    // Ordinary articles also know the exact measure of a display,
    // including its equation number. Keep pictures and inline objects
    // outside the Japanese layout on the strict path.
    let fitted = japanese::horizontal::fit_objects(
        paragraphs,
        &shapers,
        geometry,
        book.composition.is_some(),
    )?;
    let paragraphs = fitted.as_deref().unwrap_or(paragraphs);
    let left = |index, row: &Row| {
        if let Some((x, _)) = row.area {
            return x;
        }
        book.left(index)
            + paragraphs[row.paragraph].composition.pane_left()
            + row
                .table
                .as_ref()
                .and_then(|t| t.parallel.as_ref())
                .map_or(0., |p| p.dx)
            + if row.right {
                book.columns
                    .map_or(0., |c| (book.width() as f32 + c.gutter) / 2.)
            } else {
                0.
            }
    };
    (trace.phase)(BookPhase::Fonts);
    let mut rows = Vec::new();
    let mut lengths = Vec::new();
    let mut ranges = Vec::new();
    let mut shaped = Vec::new();
    let mut budget = max_pieces;
    let markers = list::measure(paragraphs, &shapers, geo.scale, s.size, &mut budget)?;
    let marker = |i: usize| markers.get(i).and_then(Option::as_deref);
    let mut automatic = Vec::new();
    let mut slides = slides::Flow::new(paragraphs, book, min_gap)?;
    let guide = if slides.is_some() {
        book.slide_guide.as_deref()
    } else if book.style == book::PageStyle::AmsArticle {
        book.article_guide.as_deref()
    } else {
        book.composition.as_ref().and_then(|s| s.guides.as_deref())
    };
    let mut layers = std::collections::BTreeMap::new();
    let mut guided = false;
    // A measured reflow changes advances. Never put these in the editor's
    // reusable cache of natural paragraph shapes.
    let mut pass = cache.filter(|_| guide.is_none()).and_then(|c| {
        c.begin(
            data,
            &mut shapers,
            slides.is_none().then_some(paragraphs.len()),
        )
    });
    for (i, p) in paragraphs.iter().enumerate() {
        let (g, len) = if let Some(flow) = &mut slides {
            runs::reflow(
                p,
                i,
                &mut shapers,
                geometry(i),
                marker(i),
                &mut budget,
                &mut rows,
                Vec::new(),
                Some(flow),
            )?
        } else if let Some(pass) = &mut pass {
            pass.lines(
                p,
                i,
                &mut shapers,
                geometry(i),
                marker(i),
                &mut budget,
                &mut rows,
            )?
        } else {
            prepare(
                p,
                i,
                &mut shapers,
                geometry(i),
                marker(i),
                &mut budget,
                &mut rows,
            )?
        };
        if p.slots.iter().any(|r| {
            !matches!(
                r.kind,
                ReservationKind::Page {
                    automatic: false,
                    ..
                }
            )
        }) {
            automatic.push(outline::Entry::new(i));
        }
        let start = rows.len() - len.get() as usize;
        if p.bottom_at.is_none() {
            if lengths.len() != i {
                return Err(Error::Furniture("body after bottom material".into()));
            }
            lengths.push(len);
        }
        ranges.push(start..rows.len());
        shaped.push(g);
    }
    if book.style == book::PageStyle::AmsArticle || book.composition.is_some() {
        ams_align::place(paragraphs, &mut shaped, &ranges, &mut rows, &geo);
    }
    (trace.phase)(BookPhase::Lines);
    let frame = book.height() * 1000.;
    let height = NonZeroU32::new(if book.style == book::PageStyle::AmsArticle {
        // A difference of two rounded baselines can round up by a millibp.
        frame.ceil() as u32
    } else {
        frame.floor() as u32
    })
    .ok_or(Error::Geometry)?;
    let pitch = s.leading * 1000.;
    let leading = NonZeroU32::new(if book.style == book::PageStyle::AmsArticle {
        pitch.round() as u32
    } else {
        pitch.ceil() as u32
    })
    .ok_or(Error::Geometry)?;
    let metrics = cuts::Metrics {
        height,
        leading,
        gap: (min_gap * 1000.).ceil() as u32,
    };
    #[cfg(feature = "layout-trace")]
    if book.style == book::PageStyle::AmsArticle && layout_trace::enabled() {
        layout_trace::record(serde_json::json!({
            "kind": "frame", "width": book.width(), "height": book.height(),
            "top": s.margin_y, "left": s.margin_x, "leading": s.leading, "gap": min_gap,
        }));
    }
    let mut destinations = vec![None; paragraphs.len()];
    let mut boxes = deferred::Boxes::default();
    let mut unplaced = Vec::new();
    let panels = japanese::PanelMetrics::for_book(book, paragraphs);
    let mut folios = japanese::Folios::new(book);
    let mut layout = loop {
        // Placement can reorder footnotes and change row heights. Keep only
        // the unplaced rows for retries, never a second copy of the book.
        if !automatic.is_empty() && slides.is_none() {
            unplaced.clone_from(&rows);
        }
        let layout = if let Some(flow) = &slides {
            flow.align(&mut rows, paragraphs);
            flow.counts.clone()
        } else {
            if let Some(js) = book.composition.as_ref() {
                japanese::formula_index::prepare(js, paragraphs, &mut rows, &shaped, geo.scale);
            }
            if let Some(frame) = &panels {
                japanese::table::prepare(frame, paragraphs, &mut rows, &shaped, geo.scale);
                japanese::graph::prepare(frame, paragraphs, &mut rows, &shaped, geo.scale);
            }
            cuts::place(
                paragraphs, &shaped, &ranges, &mut rows, &lengths, metrics, book, budget,
            )?
        };
        let mut first = 0;
        folios.reset();
        for (index, &count) in layout.iter().enumerate() {
            let page_rows = &rows[first..first + count as usize];
            folios.page(index, page_rows, paragraphs);
            for row in page_rows {
                boxes.locate(
                    index,
                    row,
                    &paragraphs[row.paragraph],
                    &shaped[row.paragraph],
                );
                let top = row.baseline - row.up;
                destinations[row.paragraph].get_or_insert((
                    index,
                    Point::from_xy(
                        left(index, row),
                        if row.area.is_some() { 0. } else { s.margin_y } + top as f32 / 1000.,
                    ),
                ));
            }
            first += count as usize;
        }
        let mut changed = false;
        for entry in &mut automatic {
            let i = entry.index;
            changed |= entry.widen(&paragraphs[i], &shaped[i], &shapers, &folios, &destinations)?;
        }
        if !boxes.is_empty() {
            let context = deferred::Context {
                provider: deferred
                    .as_ref()
                    .ok_or_else(|| Error::Deferred("missing deferred evaluator".into()))?,
                book,
                destinations: &destinations,
                pages: layout.len(),
            };
            changed |=
                boxes.resolve(&context, &mut automatic, paragraphs, &shaped, &mut shapers)?;
            if changed {
                boxes.check_cycle(&automatic, &shaped)?;
            }
        }
        if !changed {
            break layout;
        }
        // Only dimensions change. Each paragraph has the same pieces and
        // fonts as on the first pass, which already checked the book limit.
        destinations.fill(None);
        rows.clear();
        if let Some(flow) = &mut slides {
            flow.restart();
        }
        let mut updates = automatic.iter_mut().filter(|e| e.changed()).peekable();
        let mut remaining = max_pieces;
        for (i, range) in ranges.iter_mut().enumerate() {
            let start = rows.len();
            if let Some(entry) = updates.next_if(|e| e.index == i) {
                let (g, length) = runs::reflow(
                    &paragraphs[i],
                    i,
                    &mut shapers,
                    geometry(i),
                    marker(i),
                    &mut remaining,
                    &mut rows,
                    entry.take_widths(),
                    slides.as_mut(),
                )?;
                entry.replace(&mut shaped[i], g, pass.is_some());
                if i < lengths.len() {
                    lengths[i] = length;
                }
            } else if let Some(flow) = &mut slides {
                // Earlier edits and changed deferred boxes can move this
                // paragraph beside a different set of obstacles.
                let reserved = std::mem::take(&mut shaped[i].reserved);
                let (g, len) = runs::reflow(
                    &paragraphs[i],
                    i,
                    &mut shapers,
                    geometry(i),
                    marker(i),
                    &mut remaining,
                    &mut rows,
                    reserved,
                    Some(flow),
                )?;
                shaped[i] = g;
                lengths[i] = len;
            } else {
                rows.extend_from_slice(&unplaced[range.clone()]);
            }
            *range = start..rows.len();
        }
    };
    drop(unplaced);
    // The measured layout only applies once every page slot has reached
    // its final width. Never reuse a measured advance in a reflow retry.
    if let Some(src) = guide
        && boxes.is_empty()
        && book.columns.is_none()
        && !slides.as_ref().is_some_and(slides::Flow::has_continuations)
    {
        guided = japanese::guide::apply(
            src,
            book,
            paragraphs,
            &mut shaped,
            &mut rows,
            &mut layout,
            &geo,
            &mut layers,
            &shapers,
            &folios,
        );
        if guided {
            // A measured guide contains only non-empty glyph ranges. Frame
            // anchors have no glyphs, but still identify the first overlay.
            // Slide guides cannot move a paragraph to another slide, so
            // these destinations stay valid at the original frame origin.
            for (i, target) in destinations.iter_mut().enumerate() {
                if paragraphs[i].slide.is_none() || !shaped[i].glyphs.items.is_empty() {
                    *target = None;
                }
            }
            let mut first = 0;
            for (page, &count) in layout.iter().enumerate() {
                for row in &rows[first..first + count as usize] {
                    destinations[row.paragraph].get_or_insert((
                        page,
                        Point::from_xy(
                            left(page, row),
                            if row.area.is_some() { 0. } else { s.margin_y }
                                + (row.baseline - row.up) as f32 / 1000.,
                        ),
                    ));
                }
                first += count as usize;
            }
        }
    }
    if let Some(provider) = &deferred {
        measurement::references(provider.labels, |paragraph| {
            destinations
                .get(paragraph)?
                .as_ref()
                .map(|(page, _)| folios.label(*page))
        });
    }
    measurement::observe(
        book,
        paragraphs,
        &rows,
        &layout,
        &shaped,
        &mut shapers,
        &geo,
        guided,
    );
    (trace.phase)(BookPhase::Pages);
    if let Some(flow) = &slides {
        target.slide_pages(&flow.pages);
    }
    let em = shapers[0].face.units_per_em() as f32;
    let mut offset = 0;
    let mut titles = Titles::default();
    let mut marks = japanese::decoration::Marks::default();
    // Attached notes have shifted row indices. Use the final destination
    // of each heading, in body order, just as for links and page slots.
    let mut headings = paragraphs[..lengths.len()]
        .iter()
        .zip(&destinations)
        .filter_map(|(p, dest)| Some((dest.as_ref()?.0, p.heading.as_ref()?)))
        .peekable();
    // Until this point all page indices are logical, including those
    // observed by deferred boxes. Replay each final layout for its steps
    // without changing line breaks or the rectangles excluded by panels.
    let physical = |index: usize| match &slides {
        Some(flow) => flow.pages[index].clone(),
        None => index..index + 1,
    };
    if let Some(outline) = bookmarks::build(paragraphs, &destinations, physical) {
        target.bookmarks(outline);
    }
    for (index, count) in layout.into_iter().enumerate() {
        // Slide margins denote fixed left and right edges, even for furniture.
        let origin = if slides.is_some() {
            s.margin_x
        } else {
            book.left(index)
        };
        let shown = titles.advance(std::iter::from_fn(|| {
            headings
                .next_if(|(page, _)| *page == index)
                .map(|(_, mark)| mark)
        }));
        let lines = &rows[offset..offset + count as usize];
        if book.composition.is_some() {
            marks.advance(lines, paragraphs);
        }
        let sheets = match &slides {
            Some(flow) => flow.sheets(index, lines, paragraphs)?,
            None => None,
        };
        let mut paint = |canvas: &mut dyn Page, page: usize, step: usize| {
            let sheet = sheets.as_ref().map(|sheets| sheets.page(lines, step));
            let lines = sheet.as_deref().unwrap_or(lines);
            if slides.is_some()
                && let Some(layer) = lines
                    .iter()
                    .map(|r| &paragraphs[r.paragraph])
                    .find(|p| p.slide_fill.is_some())
            {
                layer.paint_background(canvas, s.width, s.height)?;
            }
            if slides.is_some() {
                slides::paint(canvas, lines, paragraphs, step, &layers)?;
            }
            let mut borders = std::collections::BTreeMap::new();
            if lines
                .iter()
                .any(|r| !paragraphs[r.paragraph].callouts.is_empty())
            {
                callout::paint(
                    canvas,
                    lines,
                    paragraphs,
                    step,
                    slides.is_some().then_some(&mut borders),
                    |row| {
                        let geo = geometry(row.paragraph);
                        let units = row.area.map_or(geo.width.get(), |(_, w)| w);
                        let width = paragraphs[row.paragraph]
                            .composition
                            .pane_width()
                            .unwrap_or(units as f32 * geo.scale);
                        let top = if row.area.is_some() { 0. } else { s.margin_y };
                        (
                            left(index, row),
                            top,
                            width,
                            row.glyphs.end == shaped[row.paragraph].glyphs.items.len(),
                        )
                    },
                )?;
            }
            // Paint every rule and arrow before the labels. Japanese
            // layouts also paint list labels and running heads in decorate.
            if book.composition.is_none() && panels.is_some() {
                for row in lines {
                    if let Some(cell) = row.table.as_deref() {
                        cell.paint(
                            canvas,
                            left(index, row),
                            s.margin_y + row.baseline as f32 / 1000.,
                        )?;
                    }
                }
            }
            let running = if let Some(js) = &book.composition {
                js.decorate(
                    canvas,
                    japanese::decoration::PageData {
                        book,
                        folios: &folios,
                        rows: lines,
                        paragraphs,
                        destinations: &destinations,
                        shapers: &shapers,
                        index,
                    },
                    &marks,
                )?;
                true
            } else if lines
                .iter()
                .any(|r| paragraphs[r.paragraph].composition.hide_furniture())
            {
                true
            } else if let book::Folio::Running(face) = book.position {
                let width = book.width() as f32;
                let pt = 72. / 72.27;
                let ams = book.style == book::PageStyle::AmsArticle;
                let y = s.margin_y - if ams { 14. * pt } else { 15.5 };
                let design = if ams {
                    (s.size.round() - 3.).clamp(5., 9.)
                } else {
                    7.
                };
                let size = design * pt;
                let mut label = |text: &str,
                                 align: f32,
                                 y: f32,
                                 room: f32,
                                 title: bool|
                 -> Result<f32, Error> {
                    let shaper = shapers.get(face).ok_or(Error::Font)?;
                    let id = if text.chars().all(|c| shaper.face.glyph_index(c).is_some()) {
                        face
                    } else {
                        0
                    };
                    let measure = |value: &str| -> Result<_, Error> {
                        let (mut glyphs, advance) = shapers[id].label(value)?;
                        let measured = advance as f32 / shapers[id].face.units_per_em() as f32;
                        let width = if ams && id != 0 {
                            latin::running(
                                &mut glyphs,
                                value,
                                id,
                                design as u8,
                                title,
                                book.lmodern,
                            )
                            .unwrap_or(measured)
                        } else {
                            measured
                        };
                        Ok((glyphs, width * size))
                    };
                    let (mut glyphs, mut len) = measure(text)?;
                    let abbreviated;
                    let mut text = text;
                    let mut size = size;
                    // In amsart the folio is a zero-width box. Keep the
                    // same centre and design, but reserve the actual number
                    // before fitting a long title or list of coauthors.
                    if ams && room > 0. && len > room {
                        if room < 0.75 * len {
                            abbreviated = book::abbreviate(text, room / len);
                            text = &abbreviated;
                            (glyphs, len) = measure(text)?;
                        }
                        if len > room {
                            size *= room / len;
                            len = room;
                        }
                    }
                    if len <= room && !glyphs.is_empty() {
                        canvas.text(
                            Point::from_xy(origin + align * (width - len), y),
                            &glyphs,
                            id,
                            text,
                            size,
                            [0; 3],
                        );
                    }
                    Ok(len)
                };
                let mut room = width;
                if let Some((folio, align)) = book.folio(index) {
                    if index == 0 {
                        let skip = if ams { 12. * pt } else { 10.2 };
                        label(&folio, 0.5, s.margin_y + book.height() + skip, width, false)?;
                    } else {
                        let gap = if ams { size / 2. } else { size };
                        room -= 2. * (label(&folio, align, y, width, false)? + gap);
                    }
                }
                if let Some(text) = shown.pick(book.head(index)) {
                    label(
                        text,
                        0.5,
                        y,
                        room,
                        book.number(index) % 2 == 1
                            || matches!(&book.recto, book::Head::Fixed(title) if text==title),
                    )?;
                }
                true
            } else {
                false
            };
            if !running && let Some(text) = shown.pick(book.head(index)) {
                draw::Margin {
                    left: origin,
                    width: book.width() as f32,
                    space: s.margin_y,
                    align: 0.,
                    folio: false,
                }
                .paint(canvas, em, &geo, text, &shapers[0].label(text)?)?;
            }
            let mut ruled = [false; 2];
            let mut ptex_run = Vec::new();
            for (line, row) in lines.iter().enumerate() {
                let p = &paragraphs[row.paragraph];
                if p.slide.as_ref().is_some_and(|slide| slide.step > step)
                    && !p.slide_format.is_some_and(|style| style.running)
                {
                    // A running footline can follow the hidden body.
                    continue;
                }
                let runs = &shaped[row.paragraph];
                let g = &runs.glyphs;
                let y =
                    if row.area.is_some() { 0. } else { s.margin_y } + row.baseline as f32 / 1000.;
                let geo = geometry(row.paragraph);
                let row_width = row.area.map_or(geo.width.get(), |(_, width)| width);
                let row_width = p
                    .composition
                    .pane_width()
                    .map_or(row_width, |width| (width / geo.scale).round() as u32);
                // A slide panel stores its outer bounds on an integer
                // grid. Use the same fractional measure as the formula
                // when placing its tag and exporting the AMS environment.
                let display_width = if p.display_math && p.slide_format.is_some() {
                    row_width as f32 + p.slide_width_correction(row_width, geo.scale) as f32
                } else {
                    row_width as f32
                };
                let origin = left(index, row);
                let start = g.position(row.glyphs.start);
                let fine = !guided && !g.residual.is_empty();
                let mut ptex_pen = japanese::ptex::Pen::default();
                let residual = |i: usize| if i == 0 { 0. } else { g.residual[i - 1] };
                let inset = row.inset;
                let diagram_scale = row
                    .table
                    .as_ref()
                    .and_then(|c| c.diagram_scale)
                    .unwrap_or(1.);
                // An outline has a separate right-hand page field. Slide
                // only its reserved box; the heading stays at its own inset.
                let end = row.glyphs.end;
                let shift = if end > row.glyphs.start
                    && let Content::Page(k) = p.runs[runs.owners[end - 1]].content
                    && matches!(
                        p.slots[k].kind,
                        ReservationKind::Page { trailing: true, .. }
                    ) {
                    (row_width as f32 - (g.position(end) - start) as f32 - inset).max(0.)
                } else {
                    0.
                };
                let page_shift = |i| if i + 1 >= end { shift } else { 0. };
                let x = |i| {
                    let extra = page_shift(i);
                    let extra = if fine {
                        extra + residual(i) - residual(row.glyphs.start)
                    } else {
                        extra
                    };
                    origin
                        + (((g.position(i) - start) as f32 + extra) * diagram_scale + inset)
                            * geo.scale
                };
                let edge = Point::from_xy(origin + row_width as f32 * geo.scale, y);
                #[cfg(feature = "layout-trace")]
                if book.composition.is_some() && layout_trace::japanese() {
                    layout_trace::record_js(serde_json::json!({
                        "kind": "row", "page": index + 1, "line": line + 1,
                        "paragraph": row.paragraph, "start": row.glyphs.start, "end": end,
                        "x": x(row.glyphs.start), "y": y, "right": x(end), "locked": row.locked,
                    }));
                }
                #[cfg(feature = "layout-trace")]
                if book.style == book::PageStyle::AmsArticle && layout_trace::enabled() {
                    layout_trace::record(serde_json::json!({
                        "kind": "row", "page": index + 1, "line": line + 1, "paragraph": row.paragraph,
                        "start": row.glyphs.start, "end": end, "x": x(row.glyphs.start), "y": y,
                        "right": x(end), "before": row.before as f64 / 1000.,
                        "up": row.up as f64 / 1000., "down": row.down as f64 / 1000.,
                        "display": p.display_math, "locked": row.locked, "attachment": p.bottom_at.is_some(),
                    }));
                }
                if p.slide_format.is_some_and(|v| v.roman())
                    && lines
                        .get(line + 1)
                        .is_none_or(|next| next.paragraph != row.paragraph)
                {
                    p.paint_continuation(
                        canvas,
                        &shapers,
                        step,
                        Point::from_xy(x(end), y),
                        origin,
                        edge,
                    )?;
                }
                if let Some(format) = p.slide_format
                    && p.slide.as_ref().is_some_and(|s| s.step == step)
                    && !row.glyphs.is_empty()
                {
                    let left = x(row.glyphs.start);
                    // Preserve the beginning of a phrase after compressed
                    // punctuation as well as math, text and list boundaries.
                    let anchors = (row.glyphs.start + 1..end)
                        .filter(|&i| {
                            if runs.owners[i] != runs.owners[i - 1] {
                                return true;
                            }
                            let before = &g.items[i - 1];
                            let here = &g.items[i];
                            let at = here.text_range.start;
                            let j = p.references.partition_point(|(range, _)| range.end < at);
                            if p.references
                                .get(j)
                                .is_some_and(|(r, _)| r.start == at || r.end == at)
                            {
                                return true;
                            }
                            before.text_range.end == here.text_range.start
                                && (before.x_advance - 1.).abs() > 0.002
                                && p.text
                                    .get(before.text_range.clone())
                                    .and_then(|s| s.chars().last())
                                    .is_some_and(|c| !spacing::is_letter(c))
                                && p.text
                                    .get(here.text_range.clone())
                                    .and_then(|s| s.chars().next())
                                    .is_some_and(spacing::is_letter)
                        })
                        .map(|i| (g.items[i].text_range.start, x(i) - left))
                        .collect();
                    // Discarded leading spaces don't have a glyph on the
                    // first line. It still owns the formula and label ranges
                    // for this paragraph, as well as its panel decorations.
                    let first = row.glyphs.start == 0
                        || p.text[..g.items[row.glyphs.start].text_range.start]
                            .trim()
                            .is_empty();
                    canvas.slide_line(
                        row.paragraph,
                        SlideLine {
                            x: left,
                            baseline: y,
                            depth: row.down as f32 * 0.001,
                            width: x(end) - left,
                            start: g.items[row.glyphs.start].text_range.start,
                            end: g.items[end - 1].text_range.end,
                            em: p.composition.quad,
                            display: p.display_math.then_some([
                                origin,
                                y - row.up as f32 * 0.001,
                                display_width * geo.scale,
                            ]),
                            anchors,
                            references: if first {
                                p.references.iter().map(|(r, _)| r.clone()).collect()
                            } else {
                                Vec::new()
                            },
                            inline_cuts: if first {
                                p.inline_cuts.iter().map(|s| s.byte).collect()
                            } else {
                                Vec::new()
                            },
                            layer: if first {
                                p.slide_layer(layers.get(&row.paragraph))
                            } else {
                                None
                            },
                            table: if first { p.slide_table(y) } else { None },
                            rules: if first {
                                let mut rules = borders.remove(&row.paragraph).unwrap_or_default();
                                rules.extend_from_slice(p.slide_rules());
                                rules
                            } else {
                                Vec::new()
                            },
                            marker_raise: format.marker_raise(),
                        },
                    );
                }
                if row.glyphs.start == 0
                    && !ruled[usize::from(row.right)]
                    && let Some(note) = p.marks.as_ref().and_then(|m| m.body).or_else(|| {
                        (p.article_note == Some(true)).then(|| footnotes::Style::ams(10))
                    })
                {
                    let (above, width, weight) = note.rule(
                        geo.width.get() as f32 * geo.scale,
                        row.up,
                        ranges[row.paragraph].len() == 1,
                    );
                    canvas.rule(left(index, row), y - above, width, weight, [0; 3])?;
                    ruled[usize::from(row.right)] = true;
                }
                p.composition
                    .draw_lines(canvas, row, runs, x, edge, s.size)?;
                // Source mapping and paint use exactly the same row origins.
                let lines = runs.wrapped.as_ref().map_or(&p.multline, |w| &w.rows);
                let ams_multline = p.article_ink && !p.multline.is_empty();
                let first_tag = ams_multline && p.left_label;
                let tag_y = if first_tag {
                    let size = p.runs[0].size.unwrap_or(s.size);
                    y - p.multline[0].1 as f32 * size / 1000.
                } else {
                    y + runs.tag_offset
                };
                let tag_left = |width: u64| {
                    if p.left_label {
                        origin
                    } else {
                        origin + (display_width - width as f32).max(0.) * geo.scale
                    }
                };
                let derivation = || {
                    let size = p.runs[0].size.unwrap_or(s.size);
                    let width = row_width as f32 * geo.scale;
                    let reserve = runs
                        .label
                        .as_ref()
                        .filter(|_| runs.tag_offset == 0.)
                        .map_or(0., |(_, w)| *w as f32 * geo.scale + s.size);
                    lines.iter().enumerate().map(move |(i, (part, above))| {
                        let slack = width - part.width as f32 * size / 1000.;
                        let dx = if ams_multline {
                            // The two outside rows keep a 10pt margin.
                            // leqno puts the tag beside the first, reqno
                            // beside the last. Interior rows stay centered.
                            let label = runs
                                .label
                                .as_ref()
                                .map_or(0., |(_, w)| *w as f32 * geo.scale);
                            let margin = 10. * (72. / 72.27);
                            if i == 0 {
                                ((if first_tag { label } else { 0. }) + margin).min(slack)
                            } else if i + 1 == lines.len() {
                                (slack - margin - if first_tag { 0. } else { label }).max(0.)
                            } else {
                                slack / 2.
                            }
                        } else if i == 0 {
                            inset * geo.scale
                        } else if i + 1 == lines.len() {
                            if p.left_label { slack } else { slack - reserve }
                        } else {
                            (slack + inset * geo.scale) / 2.
                        };
                        (part, origin + dx, y - *above as f32 * size / 1000., size)
                    })
                };
                let turn = row
                    .table
                    .as_ref()
                    .and_then(|t| t.turn)
                    .map(|(dx, dy, angle)| (x(row.glyphs.start) + dx, y + dy, angle));
                let bounds = |left, right| {
                    japanese::graph::turned_bounds(
                        turn,
                        [
                            left,
                            y - row.up as f32 / 1000.,
                            right,
                            y + row.down as f32 / 1000.,
                        ],
                    )
                };
                if let Some(report) = observe.as_deref_mut() {
                    if !lines.is_empty() {
                        for (part, left, baseline, size) in derivation() {
                            report(super::Placement {
                                paragraph: row.paragraph,
                                bytes: 0..p.byte_len(),
                                page,
                                row: line,
                                left,
                                right: left + part.width as f32 * size / 1000.,
                                top: baseline - part.up as f32 * size / 1000.,
                                bottom: baseline + part.down as f32 * size / 1000.,
                            });
                        }
                    }
                    let mut cluster = |bytes, left, right| {
                        let [left, top, right, bottom] = bounds(left, right);
                        report(super::Placement {
                            paragraph: row.paragraph,
                            bytes,
                            page,
                            row: line,
                            left,
                            right,
                            top,
                            bottom,
                        })
                    };
                    let mut i = row.glyphs.start;
                    while lines.is_empty() && i < row.glyphs.end {
                        let bytes = &g.items[i].text_range;
                        let mut end = i + 1;
                        while end < row.glyphs.end && g.items[end].text_range == *bytes {
                            end += 1;
                        }
                        if g.position(end) > g.position(i) {
                            cluster(bytes.clone(), x(i), x(end));
                        }
                        i = end;
                    }
                    if let Some((_, width)) = &runs.label {
                        let left = tag_left(*width);
                        let right = left + *width as f32 * geo.scale;
                        if ams_multline || runs.tag_offset != 0. {
                            report(super::Placement {
                                paragraph: row.paragraph,
                                bytes: 0..p.byte_len(),
                                page,
                                row: line,
                                left,
                                right,
                                top: tag_y - 0.75 * s.size,
                                bottom: tag_y + 0.25 * s.size,
                            });
                        } else {
                            cluster(0..p.byte_len(), left, right);
                        }
                    }
                }
                let skip = runs
                    .links
                    .partition_point(|link| link.glyphs.end <= row.glyphs.start);
                for link in &runs.links[skip..] {
                    let range = &link.glyphs;
                    let target = &link.target;
                    if range.start >= row.glyphs.end {
                        break;
                    }
                    let page_slot = range.end == g.items.len()
                        && matches!(p.runs[runs.owners[range.start]].content, Content::Page(_));
                    if let Some(policy) = p.outline_links
                        && !(if page_slot { policy.page } else { policy.title })
                    {
                        continue;
                    }
                    let left = x(range.start.max(row.glyphs.start));
                    let mut right = x(range.end.min(row.glyphs.end));
                    if range.end <= row.glyphs.end && link.trailing > 0 {
                        let edge = right - link.trailing as f32 * diagram_scale * geo.scale;
                        if edge > left {
                            right = edge;
                        }
                    }
                    // Only the reserved page number is shifted. The text
                    // link ends before the dot leaders that fill the gap.
                    if shift > 0. && range.end + 1 == end {
                        right -= shift * diagram_scale * geo.scale;
                    }
                    // A directory row is one control, including the blank
                    // measure. Shared footer controls keep disjoint hits.
                    let full_row = p.reader.is_some()
                        && p.outline_links.is_none_or(|c| c.title && c.page)
                        && (p.contents_target.is_some()
                            || runs.links[skip..]
                                .get(1)
                                .is_none_or(|next| next.glyphs.start >= row.glyphs.end));
                    if full_row
                        && p.contents_target.is_some()
                        && range.start != runs.links[skip].glyphs.start
                        && p.outline_links.is_none_or(|style| style.title)
                    {
                        continue;
                    }
                    let (left, right) = if full_row {
                        (origin, edge.x)
                    } else {
                        (left, right)
                    };
                    let [left, top, right, bottom] = bounds(left, right);
                    let rect = Rect::from_xywh(left, top, right - left, bottom - top)
                        .ok_or(Error::Geometry)?;
                    let target = match target {
                        Hyperlink::Web(uri) => {
                            canvas.web_link(rect, uri);
                            continue;
                        }
                        Hyperlink::Paragraph(index) => index,
                    };
                    let (page, point) = destinations
                        .get(*target)
                        .copied()
                        .flatten()
                        .ok_or(Error::Geometry)?;
                    // A destination may be introduced after the title.
                    let first = paragraphs[*target].first_step();
                    canvas.internal_link(
                        rect,
                        physical(page).start + first,
                        point,
                        row.paragraph,
                        Some((range.start, g.items[range.start].text_range.start)),
                        *target,
                    );
                }
                if row.glyphs.start == 0
                    && let Some(mark) = marker(row.paragraph)
                    && !mark.glyphs.is_empty()
                {
                    let x = origin + mark.left * geo.scale;
                    canvas.text(
                        Point::from_xy(x, y),
                        &mark.glyphs,
                        mark.face,
                        mark.text,
                        mark.size,
                        [0; 3],
                    );
                }
                if let Some((label, width)) = &runs.label {
                    label.draw(canvas, tag_left(*width), tag_y);
                }
                if let Some((cx, cy, angle)) = turn {
                    canvas.rotate_row(Point::from_xy(cx, cy), angle);
                }
                let mut a = row.glyphs.start;
                let mut stop = runs.colors.partition_point(|&(i, _)| i < a);
                while a < row.glyphs.end {
                    while runs.colors.get(stop).is_some_and(|&(i, _)| i <= a) {
                        stop += 1;
                    }
                    let color = runs.colors[..stop].last().map_or([0; 3], |&(_, c)| c);
                    let k = runs.owners[a];
                    let run = p.runs[k];
                    let expansion = if p.in_fixed_label(run.start) || run.boxed_reference() {
                        0
                    } else {
                        row.expansion
                    };
                    let size = run.size.unwrap_or(s.size) * diagram_scale;
                    if let Content::Glue(index) = run.content {
                        if let Ok(at) = p.leaders.binary_search_by_key(&index, |e| e.0) {
                            p.leaders[at]
                                .1
                                .paint(canvas, x(a), x(a + 1), y, size, color)?;
                        }
                        a += 1;
                    } else if let Content::Object(obj) = run.content {
                        if p.display_math && p.slide.is_none() {
                            canvas.display_size(row.paragraph, size);
                        }
                        // A number on an arrow or a script can occupy only
                        // a fraction of a cell. Use the same origin as the
                        // final drawing, including wrapped parts and turns.
                        let mut draw =
                            |id, left: f32, baseline: f32, size: f32| -> Result<(), Error> {
                                if expansion != 0
                                    && let Some(ink) = p.inline_ink.get(id, run.size)
                                {
                                    ink.paint(canvas, left, baseline, size, color, expansion);
                                } else {
                                    canvas.object(id, left, baseline, size, color);
                                }
                                if let Some(provider) = &deferred {
                                    for link in provider.labels.object_links(id) {
                                        let scale = size / 1000.;
                                        let x = left + link.x * scale;
                                        let y = baseline + link.y * scale;
                                        let [a, b, c, d] = japanese::graph::turned_bounds(
                                            turn,
                                            [x, y, x + link.width * scale, y + link.height * scale],
                                        );
                                        let rect = Rect::from_xywh(a, b, c - a, d - b)
                                            .ok_or(Error::Geometry)?;
                                        let (page, point) = destinations
                                            .get(link.paragraph)
                                            .copied()
                                            .flatten()
                                            .ok_or(Error::Geometry)?;
                                        let first = paragraphs[link.paragraph].first_step();
                                        canvas.internal_link(
                                            rect,
                                            physical(page).start + first,
                                            point,
                                            row.paragraph,
                                            None,
                                            link.paragraph,
                                        );
                                        if let Some(slot) = link.folio {
                                            // Never bake a page number into a cached formula.
                                            // As for prose page references, use the logical
                                            // folio, including front matter and counter resets.
                                            let number = folios.label(page);
                                            if number.is_empty() {
                                                continue;
                                            }
                                            provider.labels.math_folio(link.paragraph, &number);
                                            let text = format!("p.{number}");
                                            let face = shapers.get(slot.face).ok_or(Error::Font)?;
                                            let (glyphs, used) = face.label(&text)?;
                                            let em = (scale * slot.size).min(
                                                scale
                                                    * slot.width
                                                    * face.face.units_per_em() as f32
                                                    / used.max(1) as f32,
                                            );
                                            canvas.text(
                                                Point::from_xy(
                                                    x + (link.width + slot.gap) * scale,
                                                    y + slot.baseline * scale,
                                                ),
                                                &glyphs,
                                                slot.face,
                                                &text,
                                                em,
                                                slot.ink.unwrap_or(color),
                                            );
                                        }
                                    }
                                }
                                Ok(())
                            };
                        if lines.is_empty()
                            && runs.alignment_extra > 0.
                            && let Some(pairs) = p.alignment_boxes()
                        {
                            for &(index, id) in pairs {
                                draw(id, x(a) + index as f32 * runs.alignment_extra, y, size)?;
                            }
                        } else if lines.is_empty() {
                            // The shaping grid rounds both the measure and
                            // the object. Center measured pTeX displays in
                            // the original text frame, in PDF points.
                            let left = if !guided
                                && p.display_math
                                && p.ptex_math()
                                && row.area.is_none()
                                && runs.frames.is_empty()
                                && p.callouts.is_empty()
                                && runs.wrapped.is_none()
                                && let Some(width) =
                                    p.inline_advances.as_ref().and_then(|m| m.get(&obj.id))
                                && let space = geo.measure as f32 - width.units * (size / 1000.)
                                && space >= 0.
                            {
                                origin + space / 2.
                            } else {
                                x(a)
                            };
                            draw(obj.id, left, y, size)?;
                            if fine
                                && let Some(metric) =
                                    p.inline_advances.as_ref().and_then(|m| m.get(&obj.id))
                            {
                                ptex_pen.after_math(metric);
                            }
                        } else {
                            for (i, (part, left, baseline, size)) in derivation().enumerate() {
                                if let Some(w) = &runs.wrapped {
                                    for &(id, offset) in &w.offsets[i] {
                                        draw(
                                            id,
                                            left + offset as f32 * size / 1000.,
                                            baseline,
                                            size,
                                        )?;
                                    }
                                } else {
                                    draw(part.id, left, baseline, size)?;
                                }
                            }
                        }
                        a += 1;
                    } else {
                        let stacked =
                            !p.lmodern && run.content == Content::Text && !run.typewriter();
                        let fraction = |i: usize| {
                            let range = &g.items[i].text_range;
                            if !stacked || range.len() != 2 {
                                return None;
                            }
                            latin::StackedFraction::read(p, run.face, &p.text[range.clone()])
                        };
                        if let Some(fraction) = fraction(a) {
                            fraction.paint(
                                canvas,
                                &shapers,
                                Point::from_xy(x(a), y),
                                size,
                                color,
                            )?;
                            a += 1;
                            continue;
                        }
                        let mut b = a + 1;
                        let end = runs
                            .colors
                            .get(stop)
                            .map_or(row.glyphs.end, |&(i, _)| i.min(row.glyphs.end));
                        while b < end && runs.owners[b] == k && fraction(b).is_none() {
                            b += 1;
                        }
                        let expansion = if expansion != 0
                            && run.content == Content::Text
                            && latin::metric_face(p, run.face).is_some_and(latin::expandable)
                        {
                            expansion
                        } else {
                            0
                        };
                        if let Content::Grid = run.content {
                            runs.grid.as_ref().ok_or(Error::Geometry)?.paint(
                                canvas,
                                run.face,
                                color,
                                x(a),
                                y,
                                size,
                            );
                        } else if let Content::Page(slot) = run.content {
                            let reserved = runs.reserved[slot].width;
                            let reservation = &p.slots[slot];
                            let number = match reservation.kind {
                                ReservationKind::Page { target, .. } => {
                                    let (page, _) = destinations
                                        .get(target)
                                        .copied()
                                        .flatten()
                                        .ok_or(Error::Geometry)?;
                                    folios.label(page)
                                }
                                ReservationKind::Deferred(_) => {
                                    boxes.text(row.paragraph, slot)?.to_owned()
                                }
                            };
                            if number.is_empty() {
                                a = b;
                                continue;
                            }
                            let face = &shapers[run.face];
                            let (items, used) = face.label(&number)?;
                            let scale = size / face.face.units_per_em() as f32;
                            if used > reserved {
                                return Err(Error::Furniture(format!(
                                    "{}: page {number} requires {:.3} pt, reserved {:.3} pt",
                                    reservation.description,
                                    used as f32 * scale,
                                    reserved as f32 * scale
                                )));
                            }
                            let left = x(a) + (reserved - used) as f32 * scale;
                            if p.composition.dotted() && shift > 0. {
                                // jsclasses' \leaders repeats a period between
                                // two 4.5mu kerns, up to the 1.55em page box.
                                let (dot, width) = face.label(".")?;
                                let stride = width as f32 * scale + size * 0.5;
                                let start = x(a) - shift * geo.scale;
                                let finish = edge.x - size * 1.55;
                                let first = ((start - origin) / stride).ceil().max(0.) as usize;
                                let end = ((finish - origin) / stride).floor().max(0.) as usize;
                                for k in first..end.min(first.saturating_add(4096)) {
                                    canvas.text(
                                        Point::from_xy(origin + k as f32 * stride + size * 0.25, y),
                                        &dot,
                                        run.face,
                                        ".",
                                        size,
                                        p.outline_links.map_or(color, |policy| policy.leaders),
                                    );
                                }
                            }
                            canvas.text(
                                Point::from_xy(left, y),
                                &items,
                                run.face,
                                &number,
                                size,
                                color,
                            );
                        } else if p.slide_format.is_some()
                            && let Some(ball) =
                                p.slide_ball(g.items[a].text_range.start, x(a), x(b), y, size)
                        {
                            canvas.slide_ball(ball)?;
                            if let Some(at) = ball.digit {
                                canvas.text(
                                    Point::from_xy(x(a), at),
                                    &g.items[a..b],
                                    run.face,
                                    &p.text,
                                    size,
                                    if ball.gray { [0; 3] } else { [255; 3] },
                                );
                            }
                        } else if fine
                            && expansion == 0
                            && diagram_scale == 1.
                            && let Some((start, size)) = japanese::ptex::position(
                                &mut ptex_pen,
                                &mut ptex_run,
                                &g.items[a..b],
                                p,
                                run.face,
                                size,
                                |i| {
                                    let j = a + i;
                                    if p.lmodern {
                                        return f64::from(x(j));
                                    }
                                    let shift = page_shift(j);
                                    let units = (g.position(j) - start) as f64
                                        + f64::from(shift)
                                        + f64::from(residual(j))
                                        - f64::from(residual(row.glyphs.start))
                                        + f64::from(inset);
                                    f64::from(origin)
                                        + units * f64::from(geo.settings.size)
                                            / f64::from(shapers[0].face.units_per_em())
                                },
                            )
                        {
                            japanese::ptex::paint(
                                &mut ptex_run,
                                &p.text,
                                run.face,
                                roman_ink
                                    .as_ref()
                                    .and_then(|ink| ink.design(&shapers, p, run.face)),
                                |dx, items, face, text| {
                                    canvas.text(
                                        Point::from_xy(start + dx * size, y),
                                        items,
                                        face,
                                        text,
                                        size,
                                        color,
                                    );
                                },
                            );
                        } else {
                            canvas.expanded_text(
                                Point::from_xy(x(a), y),
                                &g.items[a..b],
                                run.face,
                                &p.text,
                                size,
                                color,
                                expansion,
                            );
                        }
                        // The discretionary mark has no manuscript bytes.
                        // Paint it with the preceding run's style but never
                        // report it as a selectable glyph or source range.
                        if b == row.glyphs.end
                            && let Ok(i) = runs.hyphens.binary_search_by_key(&b, |h| h.0)
                        {
                            canvas.expanded_text(
                                Point::from_xy(x(b), y),
                                std::slice::from_ref(runs.hyphens[i].1.as_ref()),
                                run.face,
                                "",
                                size,
                                color,
                                expansion,
                            );
                        }
                        a = b;
                    }
                }
                if turn.is_some() {
                    canvas.rotate_row(Point::from_xy(0., 0.), 0.);
                }
            }
            if let Some(flow) = &slides {
                flow.folio(canvas, &shapers, index, step, s)?;
            }
            if !running && let Some((folio, align)) = book.folio(index) {
                draw::Margin {
                    left: origin,
                    width: book.width() as f32,
                    space: book.bottom,
                    align,
                    folio: true,
                }
                .paint(canvas, em, &geo, &folio, &shapers[0].label(&folio)?)?;
            }
            Ok(())
        };
        for (step, page) in physical(index).enumerate() {
            target.page(page, s, |canvas| paint(canvas, page, step))?;
        }
        offset += count as usize;
    }
    (trace.phase)(BookPhase::Drawing);
    let result = target.finish()?;
    if let Some(pass) = pass {
        for entry in automatic {
            entry.restore(&mut shaped);
        }
        pass.finish(shaped);
    }
    Ok(result)
}

#[cfg(test)]
mod tests {
    use super::*;

    pub(super) fn row(up: u64, down: u64) -> Row {
        Row {
            table: None,
            paragraph: 0,
            glyphs: 0..0,
            up,
            down,
            baseline: 0,
            before: 0,
            pitch: None,
            inset: 0.,
            right: false,
            area: None,
            locked: false,
            top_float: false,
            top_padding: None,
            exact_gap: false,
            short_display: false,
            replaces_below_display: false,
            divided_word: false,
            expansion: 0,
            page_penalty: 0,
            extra: 0,
            note_rule: (0, 0),
        }
    }

    pub(super) fn n(value: u32) -> NonZeroU32 {
        NonZeroU32::new(value).unwrap()
    }

    #[test]
    fn a_soft_penalty_changes_the_native_cut_without_changing_the_slack_measure() {
        let choose = |at: usize, penalty: i32| {
            let mut rows = vec![row(80, 20); 6];
            rows[at].page_penalty = penalty;
            pages(&mut rows, &[n(6)], n(400), n(100), 0).unwrap()
        };
        let balanced = choose(3, 100);
        assert_eq!(balanced.lines, [3, 3]);
        assert_eq!(balanced.squared_slack, 20000);
        let earlier = choose(2, -250);
        assert_eq!(earlier.lines, [2, 4]);
        assert_eq!(earlier.squared_slack, 40000);
        let later = choose(3, 250);
        assert_eq!(later.lines, [4, 2]);
        assert_eq!(later.squared_slack, 40000);
    }

    #[test]
    fn balance_only_the_last_page_including_notes_and_opening() {
        let plan = |nrows: usize, opening, note: Option<usize>| {
            let mut rows: Vec<_> = (0..nrows)
                .map(|paragraph| Row {
                    paragraph,
                    extra: if note == Some(paragraph) { 2 } else { 0 },
                    ..row(1, 1)
                })
                .collect();
            columns::plan(
                &mut rows,
                cuts::Metrics {
                    height: n(8),
                    leading: n(2),
                    gap: 0,
                },
                opening,
                2,
            )
            .map(|rs| {
                rs.into_iter()
                    .map(|r| (r.end, r.new_page, r.right, r.top))
                    .collect::<Vec<_>>()
            })
        };
        // Eight lines fill page one, then four split 2+2.
        assert_eq!(
            plan(12, 0, None).unwrap(),
            [
                (4, true, false, 0),
                (8, false, true, 0),
                (10, true, false, 0),
                (12, false, true, 0)
            ]
        );
        // Notes on the right take one line, making 3+2 the balanced choice.
        assert_eq!(plan(5, 0, Some(4)).unwrap()[0].0, 3);
        assert_eq!(plan(5, 0, Some(0)).unwrap()[0].0, 2);
        assert_eq!(
            plan(5, 1, None).unwrap(),
            [
                (1, true, false, 0),
                (3, false, false, 4),
                (5, false, true, 4)
            ]
        );
        assert_eq!(
            plan(6, 4, None).unwrap(),
            [
                (4, true, false, 0),
                (5, true, false, 0),
                (6, false, true, 0)
            ]
        );
        assert!(plan(6, 5, None).is_err());
    }

    #[test]
    fn two_columns_do_not_split_a_short_paragraph_or_strand_its_heading() {
        let metrics = cuts::Metrics {
            height: n(6),
            leading: n(2),
            gap: 0,
        };
        let mut rows = vec![row(1, 1); 5];
        rows[0].paragraph = 1;
        rows[1].locked = true;
        let plan = columns::plan(&mut rows, metrics, 0, 0).unwrap();
        assert_eq!(plan.iter().map(|r| r.end).collect::<Vec<_>>(), [3, 5]);
        // Only one line fits below the opening, which cannot take just
        // the first line of the next paragraph.
        let mut rows = vec![row(1, 1); 4];
        rows[0].paragraph = 1;
        let plan = columns::plan(&mut rows, metrics, 1, 2).unwrap();
        assert!(plan[1].new_page && plan[1].end == 4);
    }

    #[test]
    fn footnote_rule_belongs_to_the_column_containing_the_first_marker() {
        let mut rows = vec![row(4, 2); 5];
        for (r, (total, at)) in rows
            .iter_mut()
            .zip([(0, 0), (11, 2), (11, 2), (22, 4), (22, 4)])
        {
            r.extra = total;
            r.note_rule = (at, 9);
        }
        assert_eq!(cuts::insertion(&rows, 0, &rows[0]), 0);
        assert_eq!(cuts::insertion(&rows, 0, &rows[1]), 20);
        assert_eq!(cuts::insertion(&rows, 0, &rows[4]), 31);
        assert_eq!(cuts::insertion(&rows, 2, &rows[2]), 0);
        assert_eq!(cuts::insertion(&rows, 2, &rows[4]), 20);
        assert_eq!(cuts::insertion(&rows, 4, &rows[4]), 0);
    }

    #[test]
    fn pinned_material_is_charged_only_on_the_page_of_its_line() {
        let mut rows = [row(10, 5), row(10, 5), row(10, 5)];
        rows[1].extra = 16;
        let layout = pages(&mut rows, &[n(1); 3], n(50), n(19), 2).unwrap();
        assert_eq!(layout.lines, [2, 1]);
        assert_eq!(layout.squared_slack, 35 * 35);
        let mut rows = [row(10, 5), row(10, 5), row(10, 5)];
        rows[1].extra = 17;
        let layout = pages(&mut rows, &[n(1); 3], n(50), n(19), 2).unwrap();
        assert_eq!(layout.lines, [1, 1, 1]);
    }

    #[test]
    fn ams_front_matter_follows_the_abstract_box_at_each_design_size() {
        use cuts::ams::Skips;
        // The first and last abstract line have different heights.
        // Only the first receives the opening skip. The final depth
        // belongs to the vtop, followed by the section's own skip.
        for (normal, small) in [(10, 7), (11, 8), (12, 10), (13, 11), (14, 12)] {
            let lead = n(tex_pitch(normal * 1000) as u32);
            let notes = n(tex_pitch(small * 1000) as u32);
            let mut ps: [Paragraph; 5] = std::array::from_fn(|_| Paragraph::default());
            ps[0].article_metrics(None, true);
            ps[1].article_skip = ArticleSkip::Author;
            ps[1].line_pitch = Some(notes);
            ps[2].article_abstract();
            ps[2].line_pitch = Some(notes);
            ps[3].article_skip = ArticleSkip::Section;
            let mut rows = [
                row(6_000, 0),
                row(5_000, 0),
                row(6_500, 0),
                row(4_000, 1_700),
                row(6_000, 0),
                row(5_000, 0),
            ];
            for (r, i) in rows.iter_mut().zip([0, 1, 2, 2, 3, 4]) {
                r.paragraph = i;
            }
            rows[3].pitch = Some(notes);
            rows[4].before = ((7 * normal + 5) / 10) * 1000;
            rows[5].before = normal.div_ceil(2) * 1000;
            Skips::measure(
                &ps,
                &mut rows,
                lead,
                u64::from(lead.get()),
                &[0; 5],
                Default::default(),
                Default::default(),
            );
            cuts::chain(&mut rows, n(500_000), lead, 0).unwrap();
            let [title, author, first, last, section, body] = rows.map(|r| r.baseline);
            let topsep = tex_pitch(175 * small);
            assert_eq!(author - title, 29_888);
            assert!((first - author).abs_diff(19_925 + topsep + 6_500) <= 1);
            assert_eq!(last - first, u64::from(notes.get()));
            assert!(
                (section - last).abs_diff(33_873 + topsep + 1_700 + tex_pitch(700 * normal)) <= 2
            );
            assert!((body - section).abs_diff(tex_pitch(1_500 * normal)) <= 1);
        }
    }

    #[test]
    fn tex_breaks_keep_table_rows_and_reserve_the_repeated_header() {
        use book::PageStyle;
        use japanese::table::{Header, Placement};
        // Five two-cell rows. One is the repeated header. Each page
        // has room for three physical rows, never half of a cell pair.
        let ps: Vec<_> = (0..10).map(|_| Paragraph::default()).collect();
        let mut rows = Vec::new();
        for i in 0..ps.len() {
            let mut place = Placement::default();
            place.continuation = i % 2 == 1;
            place.repeat = (i >= 4 && !place.continuation).then_some(Header {
                first: 0,
                end: 2,
                height: 10_000,
            });
            let mut line = row(8_000, 2_000);
            line.table = Some(Box::new(place));
            line.locked = i == 2;
            line.paragraph = i;
            line.baseline = i as u64 / 2 * 10_000;
            rows.push(line);
        }
        let layout = cuts::tex::paginate(
            &rows,
            &ps,
            30_000,
            PageStyle::Standard,
            &[],
            &[],
            &cuts::ams::Skips::default(),
        )
        .unwrap();
        assert_eq!(layout.lines, [6, 4]);
        // Reduce the sheet so a repeated heading changes both cuts.
        let layout = cuts::tex::paginate(
            &rows,
            &ps,
            25_000,
            PageStyle::Standard,
            &[],
            &[],
            &cuts::ams::Skips::default(),
        )
        .unwrap();
        assert_eq!(layout.lines, [4, 2, 2, 2]);
    }

    #[test]
    fn tex_need_lines_explicit_starts_and_footnote_reservations() {
        use book::PageStyle;
        let ps: Vec<_> = (0..9).map(|_| Paragraph::default()).collect();
        let mut rows = vec![row(8_000, 2_000); 9];
        for (i, line) in rows.iter_mut().enumerate() {
            line.paragraph = i;
            line.baseline = i as u64 * 10_000;
            if i >= 3 {
                line.extra = 5_000;
                line.note_rule = (4, 5_000);
            }
        }
        let plan = |starts: &[usize], need: &[(usize, u64)]| {
            cuts::tex::paginate(
                &rows,
                &ps,
                40_000,
                PageStyle::Standard,
                starts,
                need,
                &cuts::ams::Skips::default(),
            )
            .unwrap()
            .lines
        };
        assert_eq!(plan(&[], &[]), [3, 3, 3]);
        assert_eq!(plan(&[7], &[(2, 30_000)]), [2, 3, 2, 2]);
        assert_eq!(plan(&[], &[(1, 30_000)]), [3, 3, 3]);
    }

    #[test]
    fn ams_keeps_the_first_skip_on_ties_and_the_fixed_proof_skip() {
        use ArticleSkip::*;
        use cuts::ams::Skips;
        // A theorem can end with body text or a display. Its postskip
        // survives both, including before a run-in subsection.
        let ps = [
            (Fixed, Fixed),
            (Minor, Theorem),
            (Proof, Theorem),
            (Fixed, Proof),
        ]
        .map(|(article_skip, article_after)| Paragraph {
            article_skip,
            article_after,
            ..Paragraph::default()
        });
        let mut rows = [row(1, 2), row(1, 2), row(1, 2), row(1, 2)];
        let lead = tex_pitch(13_000);
        for (i, r) in rows.iter_mut().enumerate() {
            r.paragraph = i;
            r.before = [0, 7_000, 7_000, 6_000][i];
        }
        let glue = Skips::measure(
            &ps,
            &mut rows,
            n(lead as u32),
            lead,
            &[0; 4],
            Default::default(),
            Default::default(),
        );
        assert_eq!(
            rows.clone().map(|r| r.before),
            [0, lead.div_ceil(2), lead.div_ceil(2), tex_pitch(6000)]
        );
        // Both theorem skips shrink by .2 baselines. Proof glue has no shrink.
        cuts::chain(&mut rows, n(100_000), n(lead as u32), 0).unwrap();
        let natural = rows[3].baseline + rows[3].down;
        let previous = rows.clone().map(|r| r.baseline);
        glue.fit(&mut rows, 0, natural - 2_000, false);
        assert_eq!(rows[1].baseline, previous[1] - 1_000);
        assert_eq!(rows[2].baseline, previous[2] - 2_000);
        assert_eq!(rows[3].baseline, previous[3] - 2_000);

        // With a 12.5pt pitch the stream uses a nominal 13pt.
        // A run-in heading after a theorem inherits the longer skip.
        rows[1].before = 7_000;
        Skips::measure(
            &ps,
            &mut rows,
            n(tex_pitch(12_500) as u32),
            tex_pitch(10_000),
            &[0; 4],
            Default::default(),
            Default::default(),
        );
        assert_eq!(rows[1].before, tex_pitch(12_500).div_ceil(2));
    }

    #[test]
    fn ams_short_display_skips_share_the_stretch_even_when_one_is_zero_length() {
        let ps: [Paragraph; 4] = std::array::from_fn(|_| Paragraph::default());
        let mut rows = [row(1, 2), row(1, 2), row(1, 2), row(1, 2)];
        for (i, r) in rows.iter_mut().enumerate() {
            r.paragraph = i;
            r.before = [0, 0, 2_100, 0][i];
        }
        let glue = cuts::ams::Skips::measure(
            &ps,
            &mut rows,
            n(12_000),
            12_000,
            &[0, 1, 1, 0],
            Default::default(),
            Default::default(),
        );
        cuts::chain(&mut rows, n(60_000), n(12_000), 0).unwrap();
        let before = rows.clone().map(|r| r.baseline);
        let natural = before[3] + rows[3].down;
        glue.fit(&mut rows, 0, natural + 4_000, false);
        assert_eq!(
            rows.map(|r| r.baseline),
            [0, before[1] + 2_000, before[2] + 4_000, before[3] + 4_000]
        );
    }

    #[test]
    fn ams_postskip_and_empty_first_line_precede_a_standalone_display() {
        use cuts::ams::Skips;
        for (after, postskip) in [
            (ArticleSkip::Proof, tex_pitch(6_000)),
            (ArticleSkip::Theorem, 7_000),
        ] {
            for (kind, above) in [(ArticleSkip::Fixed, 0), (ArticleSkip::Alignment, 4_900)] {
                let ps = [
                    Paragraph::default(),
                    Paragraph {
                        display_math: true,
                        article_after: after,
                        article_skip: kind,
                        ..Paragraph::default()
                    },
                ];
                let mut rows = [row(7_000, 2_000), row(9_000, 1_000)];
                rows[1].paragraph = 1;
                rows[1].before = if after == ArticleSkip::Proof {
                    6_000
                } else {
                    7_000
                };
                Skips::measure(
                    &ps,
                    &mut rows,
                    n(14_000),
                    14_000,
                    &[0, 1],
                    Default::default(),
                    Default::default(),
                );
                assert_eq!(rows[1].before, postskip + 12_000 + 5_000 + above);
                assert!(rows[1].exact_gap);
            }
        }
    }

    #[test]
    fn ams_first_statement_has_only_the_fixed_section_skip() {
        use cuts::ams::Skips;
        for (kind, before) in [(ArticleSkip::Theorem, 8_000), (ArticleSkip::Proof, 6_000)] {
            let ps = [
                Paragraph {
                    article_skip: ArticleSkip::Section,
                    keep_next: true,
                    ..Paragraph::default()
                },
                Paragraph {
                    article_skip: kind,
                    ..Paragraph::default()
                },
            ];
            let mut rows = [row(1, 2), row(1, 2)];
            rows[1].paragraph = 1;
            rows[1].before = before;
            // Leading can be changed independently of \linespacing.
            let glue = Skips::measure(
                &ps,
                &mut rows,
                n(15_600),
                12_000,
                &[0; 2],
                Default::default(),
                Default::default(),
            );
            assert_eq!(rows[1].before, 6_000);
            assert_eq!(glue.cost(0, 2, 10_001, 10_000, true), u64::MAX);
            rows[1].baseline = 21_600;
            glue.fit(&mut rows, 0, 26_000, false);
            assert_eq!(rows[1].baseline, 21_600);
        }
    }

    #[test]
    fn ams_last_section_reserves_its_depth_and_trailing_skip() {
        let ps = [
            Paragraph::default(),
            Paragraph {
                article_skip: ArticleSkip::Section,
                keep_next: true,
                ..Paragraph::default()
            },
        ];
        let mut rows = [row(7_000, 2_000), row(7_000, 2_000)];
        rows[1].paragraph = 1;
        rows[1].baseline = 20_000;
        let glue = cuts::ams::Skips::measure(
            &ps,
            &mut rows,
            n(12_000),
            12_000,
            &[0; 2],
            Default::default(),
            Default::default(),
        );
        let cuts = |height| {
            cuts::tex::paginate(
                &rows,
                &ps,
                height,
                book::PageStyle::AmsArticle,
                &[],
                &[],
                &glue,
            )
            .unwrap()
            .lines
        };
        let full = super::tex_pitch(10_000) + 20_000 + 2_000 + 6_000;
        assert_eq!(cuts(full), [2]);
        assert_eq!(cuts(full - 1), [1, 1]);
    }

    #[test]
    fn ams_page_glue_respects_the_cut_class_limits_and_footnote_reservation() {
        use cuts::ams::Skips;
        let ps = [
            ArticleSkip::Section,
            ArticleSkip::Theorem,
            ArticleSkip::Theorem,
            ArticleSkip::Fixed,
        ]
        .map(|article_skip| Paragraph {
            article_skip,
            ..Paragraph::default()
        });
        let mut rows = [row(1, 2), row(1, 2), row(1, 2), row(1, 2)];
        for (i, r) in rows.iter_mut().enumerate() {
            r.paragraph = i;
            r.before = [8_000, 6_000, 6_000, 6_000][i];
        }
        let glue = Skips::measure(
            &ps,
            &mut rows,
            n(12_000),
            12_000,
            &[0; 4],
            Default::default(),
            Default::default(),
        );
        cuts::chain(&mut rows, n(60_000), n(12_000), 0).unwrap();
        let natural = rows[3].baseline + rows[3].down;
        assert_eq!(natural, 54_002);
        let mut page = rows.clone();
        glue.fit(&mut page, 0, natural + 4_000, false);
        // The section skip at the top is discarded. The fixed gap above
        // the last paragraph does not receive a share.
        assert_eq!(page.map(|r| r.baseline), [0, 20_000, 40_000, 58_000]);
        // On a continuation page the first theorem's skip belongs to
        // neither page. Only the second one can shrink or stretch.
        let mut continuation = rows.clone();
        glue.fit(&mut continuation[1..], 1, 36_002 + 2_000, false);
        assert_eq!(
            continuation.map(|r| r.baseline),
            [0, 18_000, 38_000, 56_000]
        );
        assert_eq!(glue.cost(1, 4, 36_002, 33_601, true), u64::MAX);
        let mut last = rows.clone();
        glue.fit(&mut last, 0, natural + 4_000, true);
        assert_eq!(last[3].baseline, 54_000);
        assert_eq!(glue.cost(0, 4, natural, natural - 4_801, false), u64::MAX);
        assert!(glue.cost(0, 4, natural, natural - 4_800, false) <= natural - 4_800);
        glue.fit(&mut rows, 0, natural - 4_800, true);
        assert_eq!(rows.map(|r| r.baseline), [0, 15_600, 31_200, 49_200]);
    }

    #[test]
    fn ams_end_glue_does_not_balance_the_last_page_or_hide_an_overflow() {
        use book::PageStyle;
        let test = |style| {
            let mut rows = vec![row(13_000, 2_000); 7];
            // Four lines fit (15 + 3 * 19 = 72), except with a note.
            rows[6].extra = 1_000;
            cuts::pages(&mut rows, &[n(1); 7], n(72_000), n(19_000), 2_000, style).unwrap()
        };
        let ams = test(PageStyle::AmsArticle);
        assert_eq!(ams.lines, [4, 3]);
        assert_eq!(ams.squared_slack, 0);
        assert_eq!(test(PageStyle::Standard).squared_slack, 18_000 * 18_000);
        let mut rows = vec![row(13_000, 2_000); 6];
        let standard = cuts::pages(
            &mut rows,
            &[n(1); 6],
            n(72_000),
            n(19_000),
            2_000,
            PageStyle::Standard,
        )
        .unwrap();
        assert_eq!(standard.lines, [3, 3]);
        let ams = cuts::pages(
            &mut rows,
            &[n(1); 6],
            n(72_000),
            n(19_000),
            2_000,
            PageStyle::AmsArticle,
        )
        .unwrap();
        assert_eq!(ams.lines, [4, 2]);
    }

    #[test]
    fn ams_top_skip_reserves_the_first_baseline_for_short_lines_only() {
        let fit = |up, height| {
            let mut rows = vec![row(8_000, 5_000); 4];
            rows[0] = row(up, 5_000);
            cuts::pages(
                &mut rows,
                &[n(1); 4],
                n(height),
                n(19_000),
                2_000,
                book::PageStyle::AmsArticle,
            )
            .unwrap()
            .lines
        };
        // max(10 TeX pt, up) + 3 * 19bp + 5bp, in thousandths of a bp.
        assert_eq!(fit(8_000, 71_963), [4]);
        assert_eq!(fit(8_000, 71_962), [3, 1]);
        assert_eq!(fit(14_000, 76_000), [4]);
        assert_eq!(fit(14_000, 75_999), [3, 1]);
    }

    #[test]
    fn an_indivisible_caption_moves_with_its_figure() {
        let mut rows = [row(10, 5), row(10, 5), row(10, 5)];
        rows[2].locked = true;
        let layout = pages(&mut rows, &[n(1); 3], n(34), n(19), 2).unwrap();
        assert_eq!(layout.lines, [1, 2]);
        assert!(pages(&mut rows, &[n(1); 3], n(33), n(19), 2).is_err());
    }

    #[test]
    fn paragraph_space_counts_only_on_the_same_page() {
        let mut rows = [row(10, 5), row(10, 5)];
        rows[0].before = 100;
        rows[1].before = 8;
        let lengths = [n(1), n(1)];
        let fit = pages(&mut rows, &lengths, n(42), n(19), 2).unwrap();
        assert_eq!(fit.lines, [2]);
        assert_eq!(fit.squared_slack, 0);
        let cut = pages(&mut rows, &lengths, n(41), n(19), 2).unwrap();
        assert_eq!(cut.lines, [1, 1]);
        assert_eq!(cut.squared_slack, 2 * 26 * 26);
    }

    #[test]
    fn clearance_is_local_and_resets_across_a_page_break() {
        let mut rows = [row(10, 10), row(11, 5), row(10, 5)];
        let layout = pages(&mut rows, &[n(1), n(2)], n(35), n(19), 2).unwrap();
        assert_eq!(rows.map(|r| r.baseline), [0, 23, 42]);
        assert_eq!(layout.lines, [1, 2]);
        assert_eq!(layout.squared_slack, 15 * 15);
    }

    #[test]
    fn measured_pages_preserve_the_two_line_rule() {
        let mut rows = [row(10, 5), row(10, 5), row(10, 5), row(10, 5)];
        let layout = pages(&mut rows, &[n(4)], n(53), n(19), 2).unwrap();
        assert_eq!(layout.lines, [2, 2]);
        assert!(pages(&mut rows[..3], &[n(3)], n(52), n(19), 2).is_err());
        assert!(pages(&mut rows[..1], &[n(1)], n(14), n(19), 2).is_err());
    }
}
