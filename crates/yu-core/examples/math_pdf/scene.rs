//! Immutable binary boxes. Node numbers are dense and all edges point backwards.
mod advances;
pub(super) mod array;
mod article;
mod assembly;
pub(super) mod bookmarks;
mod brace;
mod destinations;
mod footnote;
pub(super) mod graphic;
pub(super) mod language;
pub(super) mod line_gap;
pub(super) mod list;
mod math_links;
mod optical;
mod paper;
pub(super) mod references;
pub(super) mod rule;
pub(super) mod slides;
pub(super) mod viewport;
use super::{
    measure::Table,
    origins::Origins,
    panels::drawing::{Drawing, Part, Path, PlacedLabel},
    texts::Texts,
};
use yu_core::typeset::pdf::mixed::{
    Alignment, ArticleSkip, Block, Flex, FontPoints, Glue, Hyperlink, MathBreak, Object, PageSlot,
    Paragraph, QuarterEm, Spacing,
    book::{Book, BreakAlgorithm, Columns, Heading, PageStyle},
};

/// The scene parser only needs bounds for checked slot indices and
/// work per shaped text run. The HTML reader carries these measurements
/// without holding any of the original font files.
pub(super) trait Slots {
    fn measured(&self, face: usize, slot: usize) -> bool;
    fn glyph_count(&self, run: usize) -> Option<usize>;
}

impl Slots for (&[Table], Option<&Texts>) {
    fn measured(&self, face: usize, slot: usize) -> bool {
        self.0
            .get(face)
            .is_some_and(|table| slot < table.glyphs.len())
    }

    fn glyph_count(&self, run: usize) -> Option<usize> {
        Some(self.1?.runs.get(run)?.2.glyphs.len())
    }
}

/// Sizes in points nest just like the phrases that introduced them.
/// Keep the same bounds and scope check in all three export formats.
#[derive(Default)]
pub(super) struct FontSizes(Vec<FontPoints>);
impl FontSizes {
    pub(super) fn start(&mut self, spec: &str) -> Result<(), &'static str> {
        if self.0.len() >= 128 {
            return Err("too many nested font sizes");
        }
        self.0.push(FontPoints::parse(spec)?);
        Ok(())
    }
    pub(super) fn end(&mut self) -> Result<(), &'static str> {
        self.0.pop().map(|_| ()).ok_or("unmatched font size end")
    }
    pub(super) fn current(&self) -> Option<FontPoints> {
        self.0.last().copied()
    }
    pub(super) fn finish(&self) -> Result<(), &'static str> {
        if self.0.is_empty() {
            Ok(())
        } else {
            Err("unclosed font size")
        }
    }
}

/// A mathematical ellipsis, extensible norm or brace has one source character.
/// The step is measured in the same units as positions in the formula box.
#[derive(Clone, Copy)]
pub enum Cluster {
    Single,
    /// Offset only the fallback outline, in thousandths of the parent em.
    FallbackOffset(i16),
    /// A CMEX glyph has a different origin from the MATH variant
    /// in the fallback box. Apply the offset only if that glyph exists.
    Extension {
        index: u16,
        dx: i16,
        dy: i16,
    },
    Ellipsis(char, u16),
    /// Left edge of the box and vertical centre of its horizontal rules.
    Brace(brace::Brace),
    Stack(assembly::Stack),
    /// The position is the centre of the first stem on the math axis.
    Bars {
        height: i32,
        weight: u16,
        step: u16,
    },
}

impl Cluster {
    fn count(self) -> usize {
        match self {
            Self::Single
            | Self::Extension { .. }
            | Self::FallbackOffset(_)
            | Self::Brace(_)
            | Self::Stack(_) => 1,
            Self::Ellipsis(..) => 3,
            Self::Bars { step, .. } => 1 + usize::from(step != 0),
        }
    }
    pub fn symbol(self, original: char) -> char {
        match self {
            Self::Single | Self::Extension { .. } | Self::FallbackOffset(_) | Self::Stack(_) => {
                original
            }
            Self::Brace(b) => b.symbol(),
            Self::Ellipsis(c, _) => c,
            Self::Bars { step: 0, .. } => '|',
            Self::Bars { .. } => '‖',
        }
    }
    pub fn step(self) -> f32 {
        match self {
            Self::Single
            | Self::Extension { .. }
            | Self::FallbackOffset(_)
            | Self::Brace(_)
            | Self::Stack(_) => 0.,
            Self::Ellipsis(_, step) | Self::Bars { step, .. } => f32::from(step),
        }
    }
    pub fn resolve(
        self,
        designs: Option<&super::measure::optical::Designs>,
        face: usize,
        slot: usize,
        size: u16,
        scale: f32,
        origin: [f32; 2],
    ) -> (Self, Option<(usize, u16)>, [f32; 2]) {
        if let Self::Extension { index, dx, dy } = self {
            if let Some(glyph) = designs.and_then(|d| d.extension(face, index)) {
                let [x, y] = origin;
                return (
                    Self::Single,
                    Some(glyph),
                    [x + f32::from(dx) * scale, y + f32::from(dy) * scale],
                );
            }
            return (Self::Single, None, origin);
        }
        if matches!(self, Self::Single | Self::FallbackOffset(_))
            && let Some(glyph) = designs.and_then(|d| d.glyph(face, slot, f32::from(size) * scale))
        {
            (Self::Single, Some(glyph), origin)
        } else {
            (self, None, origin)
        }
    }
    pub fn origin(self, x: f32, scale: f32) -> f32 {
        match self {
            Self::FallbackOffset(dx) => x + f32::from(dx) * scale,
            _ => x,
        }
    }
    pub fn positions(self, x: f32, scale: f32) -> impl Iterator<Item = f32> {
        let x = self.origin(x, scale);
        (0..self.count()).map(move |i| x + i as f32 * self.step() * scale)
    }
}

#[derive(Clone, Copy)]
pub enum Mark<'a> {
    Image(&'a Image),
    Rectangle([f32; 4], [u8; 3]),
    Path(&'a Path),
    Label(&'a PlacedLabel),
    Glyph(usize, usize, u16, Cluster),
    Stroke(i32, i32, i32),
    Text(usize, u16),
}

#[derive(Clone, Copy)]
struct Placement {
    id: usize,
    x: i32,
    y: i32,
}

// A slide image belongs to a placed panel. An article figure takes its
// position from the paragraph that owns it, after pagination.
pub struct Image {
    pub viewport: Option<viewport::Viewport>,
    pub name: String,
    panel: Option<usize>,
    pub x: u32,
    pub y: u32,
    pub width: f32,
    pub height: f32,
}

impl Image {
    // Article figures reserve the same fractional rectangle as the
    // renderer. Round only once, in the vertical list's own units.
    fn millipoints(&self) -> (u32, u32) {
        (
            (self.width * 1000.).round() as u32,
            (self.height * 1000.).round() as u32,
        )
    }

    pub fn origin(&self, x: f32, y: f32) -> (f32, f32) {
        if self.panel.is_some() {
            (self.x as f32, self.y as f32)
        } else {
            (x, y)
        }
    }
}

pub fn valid_image_name(name: &str) -> bool {
    name.len() <= 255
        && !name.starts_with(['.', ' '])
        && name
            .chars()
            .all(|c| c.is_alphanumeric() || matches!(c, '-' | '_' | '.' | ' '))
        && name.rsplit_once('.').is_some_and(|(_, ext)| {
            ["png", "jpg", "jpeg", "pdf"]
                .iter()
                .any(|s| ext.eq_ignore_ascii_case(s))
        })
}

enum Item {
    Blank,
    Image(Box<Image>),
    Sketch(super::panels::Sketch),
    Drawing {
        up: u32,
        parts: Box<[Part<PlacedLabel>]>,
    },
    Leaf(Mark<'static>),
    Rule {
        width: i32,
        height: i32,
        lift: i32,
    },
    Paint(usize, [u8; 3]),
    Shift(Placement),
    Pair(Placement, Placement),
}

struct Node {
    item: Item,
    leaves: usize,
}

#[derive(Default)]
pub struct Scene {
    stacks: Vec<assembly::Request>,
    pub(super) optical: Option<super::measure::optical::Designs>,
    symbols: Option<usize>,
    pub(super) math_samples: String,
    nodes: Vec<Node>,
    /// Unrounded horizontal positions for verified pTeX math lists.
    exact_x: std::collections::BTreeMap<usize, Box<[f64]>>,
    roots: Vec<Placement>,
    pub leaves: usize,
    pub has_drawing_text: bool,
    pub slide_tags: Vec<(usize, std::sync::Arc<str>)>,
    pub display_sources: Vec<(std::ops::Range<usize>, Box<str>)>,
    pub book: Option<Book>,
    pub columns: Option<Columns>,
}

pub(super) fn after_line(spec: &str) -> Option<u32> {
    let n = spec.strip_prefix("after-line ")?.parse().ok()?;
    (1..=64000).contains(&n).then_some(n)
}

pub(super) fn glue(spec: &str) -> Option<Glue> {
    if spec == "newblock" {
        return Some(Glue::BIBLIOGRAPHY);
    }
    let mut words = spec.split_ascii_whitespace();
    let width = words.next()?.parse().ok()?;
    let mut flex = || {
        let limit = match words.next()? {
            "*" => None,
            value => Some(value.parse().ok()?),
        };
        let order = words.next()?.parse().ok()?;
        let weight = words.next()?.parse().ok()?;
        (weight > 0).then_some(Flex {
            limit,
            order,
            weight,
        })
    };
    let stretch = flex()?;
    let shrink = flex()?;
    let keep = match words.next() {
        Some("keep") => true,
        None => false,
        _ => return None,
    };
    (words.next().is_none() && shrink.limit? <= width).then_some(Glue {
        width,
        stretch,
        shrink,
        keep,
    })
}

impl Scene {
    #[allow(dead_code)] // Native publication only.
    pub fn images(&self) -> impl Iterator<Item = &Image> {
        self.nodes.iter().filter_map(|node| match &node.item {
            Item::Image(image) => Some(image.as_ref()),
            _ => None,
        })
    }

    #[allow(dead_code)] // Interactive preview only.
    pub fn move_image(&mut self, panel: usize, x: u32, y: u32) {
        for node in &mut self.nodes {
            if let Item::Image(image) = &mut node.item
                && image.panel == Some(panel)
            {
                image.x = x;
                image.y = y;
            }
        }
    }

    pub fn node_count(&self) -> usize {
        self.nodes.len()
    }

    pub fn parse(commands: &str, tables: &[Table], limit: usize) -> Result<Self, String> {
        let mut scene = Self::default();
        for (i, line) in commands.lines().enumerate() {
            scene
                .push(line, &(tables, None), limit)
                .map_err(|msg| format!("drawing command {}: {msg}", i + 1))?;
        }
        if scene.roots.is_empty() {
            return Err("no box placed".into());
        }
        Ok(scene)
    }

    #[cfg(test)]
    pub fn flow(
        commands: &str,
        tables: &[Table],
        limit: usize,
    ) -> Result<(Self, Vec<Paragraph>), String> {
        Self::flow_observed(
            commands,
            tables,
            limit,
            None,
            &Texts::default(),
            &[] as &[&[u8]],
        )
        .map(|(scene, paragraphs, _)| (scene, paragraphs))
    }

    pub(super) fn flow_observed<'a>(
        commands: &'a str,
        tables: &[Table],
        limit: usize,
        mapping: Option<(&str, &mut Origins)>,
        texts: &Texts,
        bodies: &[impl AsRef<[u8]>],
    ) -> Result<(Self, Vec<Paragraph>, references::Index<'a>), String> {
        let (mut scene, mut paragraphs, labels) = Self::flow_with_objects(
            commands,
            &(tables, Some(texts)),
            limit,
            mapping,
            bodies,
            |_| {},
        )?;
        scene.inline_expansion(&mut paragraphs, tables, &labels.math);
        scene.inline_advances(&mut paragraphs, tables);
        scene.optical = scene.book.as_ref().and_then(|book| {
            let magnification = match book.style {
                PageStyle::AmsArticle if !book.lmodern => 1.,
                PageStyle::Standard => book.composition.as_ref()?.cm_math_magnification()?,
                _ => return None,
            };
            super::measure::optical::Designs::read(scene.symbols?, bodies, tables, magnification)
        });
        scene.resolve_stacks(tables);
        Ok((scene, paragraphs, labels))
    }

    // HTML collects the intact boxes before paragraph wrapping. Keep the
    // validation of command operands, alternatives and budgets in one place.
    pub(super) fn flow_with_objects<'a>(
        commands: &'a str,
        slots: &impl Slots,
        limit: usize,
        mut mapping: Option<(&str, &mut Origins)>,
        bodies: &[impl AsRef<[u8]>],
        mut observe: impl FnMut(Object),
    ) -> Result<(Self, Vec<Paragraph>, references::Index<'a>), String> {
        let mut scene = Self::default();
        let mut article =
            super::texts::english_article(commands).then(|| article::Article::new(bodies));
        let fallback = if article.is_none() && super::texts::extra_latin(commands) {
            article::Fallback::new(bodies)
        } else {
            None
        };
        let mut labels = references::Index::read(commands)?;
        let mut tag = None;
        let mut notes = vec![];
        let mut title_notes = 0;
        let mut pending_note: Option<footnote::Pending> = None;
        let mut paragraphs = Vec::<Paragraph>::new();
        let mut bookmarks = bookmarks::Bookmarks::default();
        let mut ams_japanese = None;
        let mut xurl = false;
        let mut open = false;
        let mut link = None;
        let mut lists = list::Lists::default();
        let mut languages = language::Languages::default();
        let mut pending_item = None;
        let mut wide = None;
        let mut slides = slides::Slides::default();
        let beamer = commands.lines().next() == Some("beamer-169");
        let reading = !beamer
            && mapping.is_some()
            && std::env::var_os("YUMARK_READER_LABELS").as_deref() == Some("1".as_ref());
        let source = mapping.as_ref().map(|(s, _)| *s).unwrap_or_default();
        let captions = if reading {
            destinations::captions(commands, &labels)
        } else {
            Default::default()
        };
        let mut spacing = Spacing::default();
        let mut body_ink = [0; 3];
        let links = labels.colors;
        let mut toc_row = None;
        let mut layout = yu_core::typeset::pdf::mixed::japanese::Layout::default();
        let mut callouts = yu_core::typeset::pdf::mixed::callout::Groups::default();
        let mut multicol = yu_core::typeset::pdf::mixed::multicol::Groups::default();
        let roman = bodies.len() >= 7 && super::texts::has_roman(&bodies[..7]);
        let fonts = if roman {
            super::texts::extended_fonts(&bodies[7..]).unwrap_or_default()
        } else {
            Default::default()
        };
        scene.symbols = fonts.symbols;
        let mut drawing_face = None;
        let mut slide_formats = Vec::new();
        let mut label_shapers = std::collections::BTreeMap::new();
        let mut slide_graphics = std::collections::BTreeMap::new();
        let mut stock = std::collections::BTreeMap::new();
        let mut slide_fills = Vec::new();
        let mut block = Block::default();
        let mut auto = true;
        let mut face = 0;
        let mut typewriter = false;
        let mut emphasis = false;
        let mut size = None;
        let mut point_fonts = FontSizes::default();
        let mut display_group = None;
        let mut slide_jot = None;
        for (i, line) in commands.lines().enumerate() {
            let fail = |msg: &str| format!("flow command {}: {msg}", i + 1);
            // The intact alternative can carry finer vertical metrics.
            // Keep legacy displays, break candidates and inline objects
            // on the drawing stream's ordinary thousandth-em grid.
            let (line, bounds) = if line.starts_with("display ")
                && let Some((line, rest)) = line.rsplit_once(" bounds ")
            {
                let edges = rest
                    .split_once(' ')
                    .and_then(|(u, d)| Some([u.parse().ok()?, d.parse().ok()?]))
                    .ok_or_else(|| fail("invalid display bounds"))?;
                (line, Some(edges))
            } else {
                (line, None)
            };
            if pending_item.is_some() && line != "paragraph" {
                return Err(fail("list item requires a paragraph"));
            }
            let before = mapping.as_ref().map(|_| {
                (
                    paragraphs.len(),
                    paragraphs.last().map_or(0, Paragraph::byte_len),
                )
            });
            let mut literal = None;
            let toc = toc_row == Some(paragraphs.len()) && open;
            let ink = match (links, link.as_ref()) {
                (Some(colors), Some((_, _, Hyperlink::Web(_)))) => colors.url,
                (Some(colors), _) if toc => {
                    if matches!(colors.toc, "all" | "section") {
                        colors.link
                    } else {
                        body_ink
                    }
                }
                (Some(colors), Some(_)) => colors.link,
                _ => body_ink,
            };
            // The AMS manuscript emits LaTeX design names for text and
            // for math. The same physical em applies to both, including
            // the 10.95pt design of an 11pt article.
            let math_size = if article.is_some() && point_fonts.current().is_none() {
                size.map(article::Article::physical_size)
            } else {
                size
            };
            if i == 0 && (article.is_some() || beamer) {
                continue;
            } else if let Some(data) = line.strip_prefix("display-source ") {
                if display_group.is_some() || !data.starts_with("<mtable") {
                    return Err(fail("invalid display source"));
                }
                display_group = Some((paragraphs.len(), data));
                continue;
            } else if let Some(raw) = line.strip_prefix("slide-align ") {
                if !beamer || slide_jot.is_some() || display_group.is_none() {
                    return Err(fail("expected slide alignment"));
                }
                slide_jot = Some(
                    raw.parse::<u32>()
                        .ok()
                        .filter(|&v| v <= 72000)
                        .ok_or_else(|| fail("invalid slide alignment spacing"))?,
                );
                continue;
            } else if let Some(spec) = line.strip_prefix("ams-fields ") {
                let (fields, pairs) = spec
                    .split_once(" pairs ")
                    .map_or((spec, None), |(f, p)| (f, Some(p)));
                let alignment = article.is_some() || layout.active() && display_group.is_some();
                let p = paragraphs
                    .last_mut()
                    .filter(|p| alignment && p.display_math)
                    .ok_or_else(|| fail("alignment fields outside an AMS display"))?;
                p.article_fields(fields).map_err(fail)?;
                if let Some(data) = pairs {
                    p.article_pairs(data, |id| match &scene.nodes.get(id)?.item {
                        Item::Pair(l, r) if l.x == 0 && l.y == 0 && r.x == 0 && r.y == 0 => {
                            Some((l.id, r.id))
                        }
                        _ => None,
                    })
                    .map_err(fail)?;
                }
            } else if line == "display-end" {
                let (start, data) = display_group
                    .take()
                    .ok_or_else(|| fail("missing display source"))?;
                if let Some(jot) = slide_jot.take() {
                    // One authored display produces one formatted paragraph
                    // per row. Only the group has its own slide-format tag.
                    let style = slide_formats
                        .last()
                        .copied()
                        .filter(|(i, _, _)| *i == start);
                    let mut first = true;
                    for (i, p) in paragraphs[start..].iter_mut().enumerate() {
                        if i != 0
                            && let Some((_, spec, _)) = style
                        {
                            slide_formats.push((start + i, spec, false));
                        }
                        if p.display_math {
                            p.slide_alignment(first, jot);
                            p.block.align = Alignment::Center;
                        }
                        first = !p.display_math;
                    }
                }
                // align/gather/multline use normal display skips even
                // with just one row. An aligned box is a single equation.
                if article.is_some() && !data.starts_with("<mtable data-split=") {
                    let mut kind = ArticleSkip::Alignment;
                    for p in &mut paragraphs[start..] {
                        if p.display_math {
                            p.article_skip = kind;
                            kind = ArticleSkip::AlignmentRow;
                        } else {
                            kind = ArticleSkip::Alignment;
                        }
                    }
                }
                scene
                    .display_sources
                    .push((start..paragraphs.len(), data.into()));
                continue;
            } else if let Some(address) = line
                .strip_prefix("web-url ")
                .or_else(|| line.strip_prefix("text-link "))
            {
                let p = paragraphs
                    .last()
                    .filter(|_| open && link.is_none())
                    .ok_or_else(|| fail("link outside paragraph or nested"))?;
                let destination = if line.starts_with("web-url ") {
                    Hyperlink::Web(address.into())
                } else {
                    Hyperlink::Paragraph(labels.named(address).map_err(|e| fail(&e))?.paragraph)
                };
                link = Some((paragraphs.len(), p.byte_len(), destination));
            } else if line == "end-link" {
                let (count, start, target) = link.take().ok_or_else(|| fail("extra link end"))?;
                if !open
                    || paragraphs.len() != count
                    || !paragraphs
                        .last_mut()
                        .is_some_and(|p| p.link_from(start, target))
                {
                    return Err(fail("invalid hyperlink range or URI"));
                }
            } else if let Some(role) = line.strip_prefix("article-part ") {
                let class = article
                    .as_mut()
                    .ok_or_else(|| fail("article role outside English article"))?;
                if let Some(name) = role.strip_prefix("japanese=") {
                    ams_japanese = Some(
                        yu_core::typeset::pdf::mixed::book::ArticleJapanese::parse(name)
                            .map_err(fail)?,
                    );
                } else if role == "xurl" {
                    xurl = true;
                } else if role == "heading-end" {
                    bookmarks.whole(&paragraphs);
                } else if matches!(role, "italic-correction" | "italic-before") {
                    let p = paragraphs
                        .last_mut()
                        .filter(|_| open)
                        .ok_or_else(|| fail("italic correction outside paragraph"))?;
                    if role == "italic-before" {
                        p.article_initial_correction();
                    } else {
                        p.italic_correction();
                    }
                } else if let Some(number) = role.strip_prefix("theorem-number ") {
                    paragraphs
                        .last_mut()
                        .filter(|_| open)
                        .ok_or_else(|| fail("theorem number outside paragraph"))?
                        .article_theorem_number(number)
                        .map_err(fail)?;
                } else if role == "run-in" {
                    class.run_in(
                        paragraphs
                            .last_mut()
                            .filter(|_| open)
                            .ok_or_else(|| fail("run-in heading outside paragraph"))?,
                        size,
                    );
                } else if let Some(lengths) = role.strip_prefix("captions=") {
                    class.captions =
                        yu_core::typeset::pdf::mixed::book::CaptionSettings::parse(lengths)
                            .map_err(fail)?;
                } else if let Some(lengths) = role.strip_prefix("floats=") {
                    class.floats =
                        yu_core::typeset::pdf::mixed::book::FloatSettings::parse(lengths)
                            .map_err(fail)?;
                } else if role == "caption-stop" {
                    class.caption_stop(
                        paragraphs
                            .last_mut()
                            .filter(|_| open)
                            .ok_or_else(|| fail("caption stop outside paragraph"))?,
                    );
                } else if let Some(spec) = role.strip_prefix("end-abstract ") {
                    let indent = spec
                        .parse()
                        .ok()
                        .filter(|&n| n <= 120)
                        .ok_or_else(|| fail("invalid abstract indent"))?;
                    class.end_abstract(&mut paragraphs, indent);
                } else if role == "work-gap" || role == "bysame" {
                    let p = paragraphs
                        .last_mut()
                        .filter(|_| open)
                        .ok_or_else(|| fail("bibliography label outside paragraph"))?;
                    if role == "bysame" {
                        class.bysame(p);
                    } else {
                        class.work_gap(p);
                    }
                } else if let Some(join) = role.strip_prefix("author-join ") {
                    let p = paragraphs
                        .last_mut()
                        .filter(|_| open)
                        .ok_or_else(|| fail("author separator outside paragraph"))?;
                    p.set_ink(ink);
                    literal = Some(class.join_author(p, join, face, size).map_err(fail)?);
                } else if matches!(role, "label-space" | "label-stop") {
                    let p = paragraphs
                        .last_mut()
                        .filter(|_| open)
                        .ok_or_else(|| fail("theorem punctuation outside paragraph"))?;
                    let stop = role == "label-stop";
                    p.set_ink(ink);
                    p.article_head_punctuation(stop);
                    literal = Some(if stop { ". " } else { " " });
                } else {
                    class.part(role);
                }
            } else if let Some(spec) = line.strip_prefix("enter ") {
                if let Some((source, origins)) = &mut mapping {
                    origins.enter(spec, source).map_err(|e| fail(&e))?;
                }
            } else if matches!(line, "column-separator" | "runin-separator") {
                if let Some((source, origins)) = &mut mapping {
                    let separator = if line == "column-separator" {
                        " & "
                    } else {
                        " "
                    };
                    origins.separator(source, separator).map_err(|e| fail(&e))?;
                }
            } else if line == "leave" {
                if let Some((_, origins)) = &mut mapping {
                    origins.leave().map_err(|e| fail(&e))?;
                }
            } else if slides
                .mark(line, &mut paragraphs, |panel| {
                    if let Some((_, origins)) = &mut mapping {
                        origins.panel(panel);
                    }
                })
                .map_err(fail)?
            {
                #[cfg(not(target_arch = "wasm32"))]
                if let Some((_, origins)) = &mut mapping {
                    origins.slide_boundary(line);
                }
                open = false;
            } else if line == "wide-start" {
                if wide.replace(paragraphs.len()).is_some() {
                    return Err(fail("nested full-width panel"));
                }
                open = false;
            } else if line == "wide-end" {
                let start = wide.take().ok_or_else(|| fail("no full-width panel"))?;
                let count = paragraphs.len() - start;
                if count == 0 {
                    return Err(fail("empty full-width panel"));
                }
                // Body paragraphs and caption move together. Notes stay
                // attached to their owners and are appended after parsing.
                for (index, paragraph) in paragraphs[start..].iter_mut().enumerate() {
                    paragraph.full_width = true;
                    paragraph.keep_whole = true;
                    paragraph.keep_next = index + 1 < count;
                }
                open = false;
            } else if let Some(spec) = line.strip_prefix("columns ") {
                if wide.is_some() {
                    return Err(fail("column start inside full-width panel"));
                }
                if scene.columns.is_some() {
                    return Err(fail("multiple column starts"));
                }
                let (gutter, before) = spec
                    .split_once(' ')
                    .ok_or_else(|| fail("expected column gutter and space"))?;
                scene.columns = Some(Columns {
                    start: paragraphs.len(),
                    gutter: gutter.parse().map_err(|_| fail("invalid gutter"))?,
                    before: before.parse().map_err(|_| fail("invalid opening space"))?,
                });
            } else if let Some(spec) = line.strip_prefix("layout beamer-v1 ") {
                let frame = slides
                    .current()
                    .filter(|_| beamer)
                    .ok_or_else(|| fail("expected Beamer slide"))?;
                if spec.split_ascii_whitespace().nth(4) == Some("medium") {
                    drawing_face = Some((frame, 1));
                }
                if stock.insert(frame, spec).is_some() {
                    return Err(fail("duplicate Beamer settings"));
                }
            } else if let Some(spec) = line.strip_prefix("layout slide-labels ") {
                let frame = slides
                    .current()
                    .filter(|_| beamer)
                    .ok_or_else(|| fail("expected Beamer slide"))?;
                let slot = match spec {
                    "ipa" if fonts.ipa => 18,
                    "ipa" | "medium" => 1,
                    _ => return Err(fail("invalid slide label face")),
                };
                drawing_face = Some((frame, slot));
            } else if let Some(spec) = line.strip_prefix("layout article-guide ") {
                let book = scene
                    .book
                    .as_mut()
                    .filter(|b| b.style == PageStyle::AmsArticle)
                    .ok_or_else(|| fail("expected AMS article sheet"))?;
                if spec.len() > 786432 || book.article_guide.is_some() {
                    return Err(fail("invalid AMS article guide"));
                }
                book.article_guide = Some(spec.to_owned());
            } else if let Some(spec) = line.strip_prefix("layout slide-guide ") {
                let book = scene
                    .book
                    .as_mut()
                    .filter(|_| beamer)
                    .ok_or_else(|| fail("expected Beamer sheet"))?;
                if spec.len() > 786432 || book.slide_guide.is_some() {
                    return Err(fail("invalid Beamer guide"));
                }
                book.slide_guide = Some(spec.to_owned());
            } else if let Some(spec) = line.strip_prefix("layout slide-fill ") {
                if !beamer {
                    return Err(fail("expected Beamer sheet"));
                }
                slide_fills.push((paragraphs.len(), spec));
            } else if let Some(spec) = line.strip_prefix("layout slide-v1 ") {
                if !beamer {
                    return Err(fail("expected Beamer sheet"));
                }
                slide_formats.push((paragraphs.len(), spec, true));
            } else if let Some(tag) = line.strip_prefix("layout line ") {
                // Markers can precede the first painted item in a paragraph.
                let (index, byte) = if let Some(p) = paragraphs.last().filter(|_| open) {
                    (paragraphs.len() - 1, p.byte_len())
                } else {
                    (paragraphs.len(), 0)
                };
                layout.line_mark(index, byte, tag).map_err(fail)?;
            } else if let Some(spec) = line.strip_prefix("layout tabular ") {
                let book = scene
                    .book
                    .as_ref()
                    .ok_or_else(|| fail("missing tabular sheet"))?;
                layout
                    .record_tabular(paragraphs.len(), book, spec)
                    .map_err(fail)?;
            } else if let Some(spec) = line.strip_prefix("layout callout ") {
                callouts.record(paragraphs.len(), spec).map_err(fail)?;
            } else if let Some(spec) = line.strip_prefix("layout multicol ") {
                multicol.record(paragraphs.len(), spec).map_err(fail)?;
            } else if line == "layout ams-heading-item" {
                let index = paragraphs
                    .len()
                    .checked_sub(1)
                    .filter(|_| open)
                    .ok_or_else(|| fail("AMS heading marker outside list item"))?;
                let class = article
                    .as_ref()
                    .ok_or_else(|| fail("AMS heading marker outside article"))?;
                let p = &mut paragraphs[index];
                layout
                    .article_heading_item(index, p, |p, label, italic| {
                        class.item_label(p, label, italic);
                    })
                    .map_err(fail)?;
                class.label_sep(p);
            } else if matches!(line, "layout proof-item" | "layout heading-item") {
                let index = paragraphs
                    .len()
                    .checked_sub(1)
                    .filter(|_| open)
                    .ok_or_else(|| fail("heading marker outside list item"))?;
                layout
                    .heading_item(index, &mut paragraphs[index])
                    .map_err(fail)?;
            } else if matches!(line, "layout item-label-start" | "layout item-label-end") {
                let index = paragraphs
                    .len()
                    .checked_sub(1)
                    .filter(|_| open)
                    .ok_or_else(|| fail("label outside list item"))?;
                layout
                    .item_label(index, &mut paragraphs[index], line.ends_with("-start"))
                    .map_err(fail)?;
            } else if matches!(
                line,
                "layout description-title" | "layout runin-end" | "layout proof-label-end"
            ) {
                let index = paragraphs
                    .len()
                    .checked_sub(1)
                    .filter(|_| open)
                    .ok_or_else(|| fail("inline heading outside paragraph"))?;
                let end = paragraphs[index].byte_len();
                if line == "layout runin-end" {
                    layout.runin_title(index, end);
                } else if line == "layout proof-label-end" {
                    layout.proof_label(index, &paragraphs[index]);
                } else {
                    layout.description_term(index, end);
                }
            } else if let Some(kind) = match line {
                "layout runin-title" => Some("runin"),
                "layout runin-title-star" => Some("runin-star"),
                "layout noindent-title" => Some("noindent"),
                "layout noindent-title-star" => Some("noindent-star"),
                _ => None,
            } {
                // An inline title follows the paragraph start. The older
                // standalone runin and noindent controls precede it.
                let index = paragraphs
                    .len()
                    .checked_sub(1)
                    .filter(|_| open)
                    .ok_or_else(|| fail("run-in title outside a paragraph"))?;
                layout.record(index, kind).map_err(fail)?;
            } else if line.starts_with("layout navigation-style ")
                || line.starts_with("layout link-colors ")
                || line.starts_with("layout ref-name ")
                || line.starts_with("layout ref-style")
            {
                continue;
            } else if let Some(spec) = line.strip_prefix("layout bookmarks ") {
                bookmarks.configure(spec).map_err(fail)?;
            } else if let Some(spec) = line.strip_prefix("layout contents-depth ") {
                bookmarks.contents(spec).map_err(fail)?;
            } else if let Some(spec) = line.strip_prefix("layout bookmark ") {
                bookmarks.standalone(paragraphs.len(), spec).map_err(fail)?;
            } else if let Some(spec) = line.strip_prefix("layout heading-bookmark ") {
                let (level, title) = bookmarks::entry(spec).map_err(fail)?;
                bookmarks.insert(paragraphs.len(), level, title);
            } else if let Some(spec) = line.strip_prefix("layout inline-bookmark ") {
                bookmarks.start(&paragraphs, spec).map_err(fail)?;
            } else if line == "layout end-bookmark" {
                bookmarks.end(&paragraphs).map_err(fail)?;
            } else if let Some(spec) = line.strip_prefix("layout enlarge-page ") {
                let change = yu_core::typeset::pdf::mixed::book::PageAdjustment::parse(spec)
                    .map_err(fail)?;
                let book = scene
                    .book
                    .as_mut()
                    .ok_or_else(|| fail("missing page settings"))?;
                book.page_adjustments.push((paragraphs.len(), change));
            } else if let Some(spec) = line.strip_prefix("layout ") {
                if let Some(class) = spec.strip_prefix("js-v1 class=") {
                    let depth = if class.starts_with("book ") || class.starts_with("report ") {
                        "1"
                    } else {
                        "2"
                    };
                    bookmarks.contents(depth).map_err(fail)?;
                }
                if let Some(value) = spec.strip_prefix("local-heading ") {
                    use yu_core::typeset::pdf::mixed::japanese::imported::heading_style;
                    let (_, level, _) = heading_style(value).map_err(fail)?;
                    bookmarks.insert(paragraphs.len(), level as i8, "");
                }
                if spec.starts_with("toc ") {
                    toc_row = Some(paragraphs.len() + 1);
                }
                layout.record(paragraphs.len(), spec).map_err(fail)?;
            } else if let Some(spec) = line.strip_prefix("paper ") {
                if scene.book.is_some() {
                    return Err(fail("multiple paper settings"));
                }
                let mut book = paper::read(spec).map_err(fail)?;
                if let Some(class) = &mut article {
                    class.set_size(book.settings.size, book.settings.leading);
                    bookmarks.contents("2").map_err(fail)?;
                    book.style = PageStyle::AmsArticle;
                } else if beamer {
                    book.style = PageStyle::Beamer;
                }
                scene.book = Some(book);
            } else if let Some(value) = line.strip_prefix("bookmark-math ") {
                bookmarks.formula(&paragraphs, value).map_err(fail)?;
            } else if let Some(value) = line.strip_prefix("bookmark ") {
                let index = paragraphs
                    .len()
                    .checked_sub(1)
                    .filter(|_| open)
                    .ok_or_else(|| fail("bookmark outside paragraph"))?;
                bookmarks.heading(index, value).map_err(fail)?;
            } else if let Some(title) = line.strip_prefix("running ") {
                let p = paragraphs
                    .last_mut()
                    .filter(|_| open)
                    .ok_or_else(|| fail("running head outside paragraph"))?;
                p.heading = Some(if let Some(text) = title.strip_prefix("chapter ") {
                    Heading::Chapter(text.into())
                } else if let Some(text) = title.strip_prefix("section ") {
                    Heading::Section(text.into())
                } else {
                    return Err(fail("unknown heading level"));
                });
            } else if let Some(settings) = line.strip_prefix("language-start ") {
                languages.push(settings).map_err(|e| fail(&e))?;
            } else if line == "language-end" {
                languages.pop().map_err(|e| fail(&e))?;
            } else if let Some(opts) = line.strip_prefix("spacing ") {
                let (quarter, japanese) = opts
                    .split_once(' ')
                    .ok_or_else(|| fail("expected two spacing choices"))?;
                spacing.quarter = match quarter {
                    "body" => QuarterEm::Body,
                    "math" => QuarterEm::Math,
                    "base" => QuarterEm::Base,
                    _ => return Err(fail("invalid quarter spacing")),
                };
                spacing.separate_sizes = match japanese {
                    "smaller" => false,
                    "separate" => true,
                    _ => return Err(fail("invalid Japanese spacing")),
                };
            } else if let Some(rgb) = line.strip_prefix("ink ") {
                let mut fields = rgb.split_whitespace();
                for c in &mut body_ink {
                    *c = fields
                        .next()
                        .and_then(|s| s.parse::<u8>().ok())
                        .ok_or_else(|| fail("expected three RGB channels in 0..255"))?;
                }
                if fields.next().is_some() {
                    return Err(fail("extra color arguments"));
                }
            } else if let Some(params) = line.strip_prefix("block ") {
                let mut fields = params.split_whitespace();
                let align = fields.next();
                auto = align == Some("auto");
                block.align = match align {
                    Some("auto" | "justify") => Alignment::Justify,
                    Some("left") => Alignment::Left,
                    Some("center") => Alignment::Center,
                    Some("right") => Alignment::Right,
                    _ => return Err(fail("invalid block alignment")),
                };
                block.indent = fields
                    .next()
                    .and_then(|s| s.parse().ok())
                    .ok_or_else(|| fail("invalid first line indent"))?;
                block.before = fields
                    .next()
                    .and_then(|s| s.parse().ok())
                    .ok_or_else(|| fail("invalid space before block"))?;
                if fields.next().is_some() {
                    return Err(fail("extra block arguments"));
                }
            } else if line.starts_with("font-size ") || line == "end-font-size" {
                // A display can start a size scope without a previous
                // paragraph. Remember it until the display box is assembled.
                if let Some(value) = line.strip_prefix("font-size ") {
                    point_fonts.start(value).map_err(fail)?;
                } else {
                    point_fonts.end().map_err(fail)?;
                }
                if let Some(p) = paragraphs.last_mut().filter(|_| open) {
                    p.font_points = point_fonts.current();
                }
            } else if let Some(style) = line.strip_prefix("style ") {
                let mut fields = style.split_whitespace();
                let name = fields.next().ok_or_else(|| fail("missing body font"))?;
                let pt = fields
                    .next()
                    .and_then(|s| s.parse::<f32>().ok())
                    .filter(|n| n.is_finite() && *n > 0.)
                    .ok_or_else(|| fail("invalid font size"))?;
                if fields.next().is_some() {
                    return Err(fail("extra style arguments"));
                }
                let design = if let Some(note) = pending_note.as_ref()
                    // The title/author wrapper assigns its own large
                    // size to all runs, including the inserted note.
                    && (note.title || pt == 8.)
                {
                    note.style.design()
                } else {
                    pt
                };
                let effective = point_fonts.current().map_or(design, |s| s.size);
                size = Some(effective);
                typewriter = name == "typewriter";
                emphasis = name == "emphasis";
                face = if name == "mono" || typewriter {
                    // Older font bundles and custom body pairs still render
                    // the literal with their ordinary face.
                    fonts.mono.map_or(0, |m| m.at(effective))
                } else if emphasis {
                    2
                } else {
                    name.parse::<usize>()
                        .map_err(|_| fail("invalid body font"))?
                };
            } else if let Some(text) = line.strip_prefix("intertext ") {
                let mut p = Paragraph::default();
                p.set_ink(ink);
                if let Some(ref extra) = fallback {
                    extra.text(&mut p, text, face, size);
                } else {
                    p.styled_text(text, face, size);
                }
                p.keep_whole = true;
                p.keep_next = true;
                paragraphs.push(p);
                open = false;
            } else if let Some(spec) = line.strip_prefix("item ") {
                pending_item = Some(lists.item(spec).map_err(fail)?);
            } else if line == "list-end" {
                lists.end().map_err(fail)?;
                open = false;
            } else if line == "paragraph" {
                let mut p = Paragraph::default();
                p.spacing = spacing;
                p.english = languages.current().cloned();
                p.block = block;
                if let Some(class) = &mut article {
                    class.start(paragraphs.len(), &mut p);
                }
                if let Some(item) = pending_item.take() {
                    if item.child {
                        paragraphs
                            .last_mut()
                            .ok_or_else(|| fail("missing parent item"))?
                            .keep_next = true;
                    }
                    p.list_item(item.depth, item.new_group, item.label());
                }
                paragraphs.push(p);
                open = true;
                // A generated paragraph prefix (e.g. Abstract.) has no source.
                // Map the following runs starting at their actual byte offset.
                continue;
            } else if line.starts_with("ref-text ")
                || line.starts_with("slide-anchor ")
                || line.starts_with("parent-tag ")
                || line.starts_with("end-tag ")
                || line.starts_with("parent-anchor ")
                || line.starts_with("anchor ")
                || line.starts_with("work-anchor ")
            {
                // Already indexed, including forward references.
            } else if let Some(label) = references::equation_tag(line) {
                tag = Some(label);
            } else if let Some(spec) = line.strip_prefix("graphic ") {
                let area = layout
                    .picture_area()
                    .or_else(|| {
                        scene.book.as_ref().map(|book| {
                            let (_, width, bottom) = book.preview_area();
                            (width, bottom - book.settings.margin_y)
                        })
                    })
                    .unwrap_or((420., 650.));
                let graphic = graphic::Graphic::parse(spec).map_err(fail)?;
                let image = graphic.fit(area).map_err(fail)?;
                // Keep the resource in source order. The frame's column
                // and typography are not known until the layout pass below.
                if slide_formats
                    .last()
                    .is_some_and(|(i, _, _)| *i == paragraphs.len())
                {
                    slide_graphics.insert(paragraphs.len(), graphic);
                }
                let (width, up) = image.millipoints();
                let object = Object {
                    id: scene.nodes.len(),
                    width,
                    up,
                    down: 0,
                };
                scene.nodes.push(Node {
                    leaves: 1,
                    item: Item::Image(Box::new(image)),
                });
                scene.charge(object.id, limit).map_err(fail)?;
                let mut p = Paragraph::styled_display(object, Some(1.));
                p.block = block;
                if auto {
                    p.block.align = Alignment::Center;
                }
                layout.picture(paragraphs.len());
                paragraphs.push(p);
                open = false;
            } else if let Some((kind @ ("slide-image" | "slide-rect" | "slide-picture"), spec)) =
                line.split_once(' ')
            {
                let panel = slides.image(paragraphs.len()).map_err(fail)?;
                let item = if kind == "slide-rect" {
                    let (rect, color) = viewport::rectangle(spec).map_err(fail)?;
                    Item::Leaf(Mark::Rectangle(rect, color))
                } else {
                    let (viewport, name) = if kind == "slide-picture" {
                        let (v, name) = viewport::Viewport::parse(spec).map_err(fail)?;
                        (Some(v), name)
                    } else {
                        if !valid_image_name(spec) {
                            return Err(fail(
                                "expected a sibling PNG, JPEG or one-page PDF filename",
                            ));
                        }
                        (None, spec)
                    };
                    Item::Image(Box::new(Image {
                        viewport,
                        name: name.into(),
                        panel: Some(panel.id),
                        x: panel.x,
                        y: panel.y,
                        width: panel.width as f32,
                        height: panel.height as f32,
                    }))
                };
                // The panel reserves the entire rectangle, including any
                // letterboxing. A small display anchors its page and step.
                let object = Object {
                    id: scene.nodes.len(),
                    width: 1,
                    up: 1,
                    down: 0,
                };
                scene.nodes.push(Node { leaves: 1, item });
                scene.charge(object.id, limit).map_err(fail)?;
                paragraphs.push(Paragraph::styled_display(object, Some(1.)));
                open = false;
            } else if let Some((kind @ ("drawing" | "sketch" | "grid"), spec)) =
                line.split_once(' ')
            {
                let mut p = if kind == "grid" {
                    Paragraph::grid(super::panels::grid(spec).map_err(fail)?, face, size)
                } else {
                    let (w, up, down, leaves, item) = if kind == "drawing" {
                        let stock_sans = slide_formats.last().is_some_and(|(index, spec, _)| {
                            *index == paragraphs.len()
                                && matches!(
                                    spec.split_whitespace().next(),
                                    Some("ja" | "ptex-ja" | "medium-ja" | "mincho-ja")
                                )
                        });
                        let drawing = Drawing::read(spec, limit - scene.leaves, |label, bounds| {
                            scene.has_drawing_text = true;
                            // A diagram may be the only text in a column.
                            // Use the slide's Latin face when its ink fits
                            // the panel. An explicit face still takes priority.
                            if stock_sans
                                && face == 0
                                && label.text.is_ascii()
                                && let Some(slot) =
                                    fonts.sans(label.size as f32 * size.unwrap_or(10.) / 1000.)
                                && let Ok(shaped) =
                                    label.shape(bounds, slot, bodies, &mut label_shapers)
                            {
                                return Ok(shaped);
                            }
                            // A theme can select a Japanese face even on a
                            // drawing-only frame. Keep Latin-only labels and
                            // explicit faces. If a fallback symbol is missing
                            // or the new ink would escape the panel, retain
                            // the original label instead of losing the frame.
                            if let Some((frame, slot)) = drawing_face
                                && slides.current() == Some(frame)
                                && face == 0
                                && label.text.chars().any(
                                    |c| matches!(c,'\u{3000}'..='\u{9fff}'|'\u{ff00}'..='\u{ffef}'),
                                )
                                && let Ok(shaped) =
                                    label.shape(bounds, slot, bodies, &mut label_shapers)
                            {
                                return Ok(shaped);
                            }
                            label.shape(bounds, face, bodies, &mut label_shapers)
                        })
                        .map_err(|message| fail(&message))?;
                        // Only the display object has integer extents. Keep
                        // the paths and labels at their exact positions.
                        // Anchor the ink to the top left, leaving less than
                        // one unit of slack on the right and bottom.
                        let w = drawing.w.ceil() as u32;
                        let h = drawing.h.ceil() as u32;
                        let down = drawing.depth.round() as u32;
                        (
                            w,
                            h - down,
                            down,
                            drawing.cost,
                            Item::Drawing {
                                up: h - down,
                                parts: drawing.parts.into_boxed_slice(),
                            },
                        )
                    } else {
                        let graph = super::panels::Sketch::read(spec).map_err(fail)?;
                        (
                            graph.w as u32,
                            graph.h as u32,
                            0,
                            graph.lines.len(),
                            Item::Sketch(graph),
                        )
                    };
                    let object = Object {
                        id: scene.nodes.len(),
                        width: w,
                        up,
                        down,
                    };
                    scene.nodes.push(Node { leaves, item });
                    scene.charge(object.id, limit).map_err(fail)?;
                    Paragraph::styled_display(object, size)
                };
                p.block = block;
                if auto {
                    p.block.align = Alignment::Center;
                }
                p.set_initial_ink(ink);
                layout.picture(paragraphs.len());
                paragraphs.push(p);
                open = false;
            } else if line == "keep" || line == "whole" {
                if line == "whole" {
                    bookmarks.whole(&paragraphs)
                }
                let p = paragraphs
                    .last_mut()
                    .ok_or_else(|| fail("no block to keep"))?;
                if line == "keep" {
                    p.keep_next = true;
                } else {
                    p.keep_whole = true;
                }
            } else if let Some(mark) = line.strip_prefix("footnote-start ") {
                if !open || pending_note.is_some() || link.is_some() {
                    return Err(fail("footnote outside text, nested or in a link"));
                }
                let note = footnote::Pending::start(
                    &mut paragraphs,
                    mark,
                    labels.paragraphs + notes.len(),
                    spacing,
                    ink,
                    roman,
                    article
                        .as_ref()
                        .map_or_else(|| layout.footnotes(), |a| a.footnotes()),
                    &layout,
                    title_notes,
                )
                .map_err(fail)?;
                if mark == "thanks" {
                    title_notes += 1;
                }
                if let (Some((source, origins)), Some((len, start))) = (&mut mapping, before) {
                    origins
                        .record(len - 1, start..note.end(), None, source)
                        .map_err(|e| fail(&e))?;
                }
                pending_note = Some(note);
                continue;
            } else if line == "footnote-end" {
                if !open || link.is_some() {
                    return Err(fail("incomplete footnote body"));
                }
                let note = pending_note
                    .take()
                    .ok_or_else(|| fail("unmatched footnote end"))?;
                notes.push(note.close(&mut paragraphs).map_err(fail)?);
                continue;
            } else if let Some(spec) = line.strip_prefix("bottom ") {
                if pending_note.is_some() {
                    return Err(fail("nested footnote"));
                }
                let (pt, mark, text) = references::bottom(spec).map_err(fail)?;
                let owner = paragraphs.len().saturating_sub(1);
                let p = paragraphs
                    .last_mut()
                    .filter(|_| open)
                    .ok_or_else(|| fail("no anchor paragraph"))?;
                let mut note = Paragraph::default();
                note.bottom_at = Some((owner, p.byte_len()));
                note.block.before = 6;
                note.set_ink(ink);
                let content = format!("{mark} {text}");
                if let Some(ref extra) = fallback {
                    extra.text(&mut note, &content, face, Some(pt as f32));
                } else {
                    note.styled_text(&content, face, Some(pt as f32));
                }
                p.set_ink(ink);
                p.reference(mark, face, Some(pt as f32), labels.paragraphs + notes.len());
                notes.push(note);
            } else if let Some(spec) = line.strip_prefix("glue line-gap ") {
                let gap = line_gap::millipoints(spec, article.is_some(), point_fonts.current())
                    .ok_or_else(|| fail("invalid line gap"))?;
                let p = paragraphs
                    .last_mut()
                    .filter(|_| open)
                    .ok_or_else(|| fail("line gap without a break"))?;
                p.space_after_break(gap).map_err(fail)?;
            } else if let Some(gap) = line.strip_prefix("glue ").and_then(after_line) {
                let p = paragraphs
                    .last_mut()
                    .filter(|_| open)
                    .ok_or_else(|| fail("line skip outside paragraph"))?;
                p.slide_after_line(gap);
            } else if let Some(spec) = line
                .strip_prefix("glue ")
                .filter(|s| s.starts_with("rule "))
            {
                let p = paragraphs
                    .last_mut()
                    .filter(|_| open)
                    .ok_or_else(|| fail("rule outside a paragraph"))?;
                let rule = rule::Rule::read(spec).ok_or_else(|| fail("invalid inline rule"))?;
                p.set_ink(ink);
                rule.append(&mut scene, p, limit).map_err(fail)?;
            } else if let Some(spec) = line.strip_prefix("glue box ") {
                let p = paragraphs
                    .last_mut()
                    .filter(|_| open)
                    .ok_or_else(|| fail("text box outside a paragraph"))?;
                p.text_box(spec, size).map_err(fail)?;
            } else if let Some(spec) = line.strip_prefix("glue ") {
                let p = paragraphs
                    .last_mut()
                    .filter(|_| open)
                    .ok_or_else(|| fail("glue outside paragraph"))?;
                use yu_core::typeset::pdf::mixed::Leader;
                if let Some((pattern, style)) = spec
                    .strip_suffix(" dots")
                    .map(|s| (s, Leader::Dots))
                    .or_else(|| spec.strip_suffix(" rule").map(|s| (s, Leader::Rule)))
                {
                    p.set_ink(ink);
                    p.leader(
                        glue(pattern).ok_or_else(|| fail("invalid leaders"))?,
                        size,
                        style,
                    );
                } else if spec == "newblock" {
                    // amsart defines \newblock as empty. Even a zero-width
                    // object would introduce a spurious break opportunity.
                    if article.is_none() && !beamer {
                        p.bibliography_space(size);
                    }
                } else if let Some(space) = spec.strip_prefix("theorem ") {
                    p.theorem_head_glue(
                        glue(space).ok_or_else(|| fail("invalid theorem glue"))?,
                        size,
                    );
                } else {
                    let space = glue(spec).ok_or_else(|| fail("invalid glue"))?;
                    if layout.active() && space.keep && space.stretch.limit.is_none() {
                        // The colour can end at the fill before a proof box,
                        // even when no further text follows on that line.
                        p.set_ink(ink);
                    }
                    p.glue(space, size);
                }
            } else if let Some(spec) = line.strip_prefix("defer ") {
                let (id, sample) = spec
                    .split_once(' ')
                    .ok_or_else(|| fail("expected deferred id and sample"))?;
                let id = id.parse().map_err(|_| fail("invalid deferred id"))?;
                let location = mapping.as_ref().and_then(|(_, o)| o.current()).map_or_else(
                    || format!("command {}", i + 1),
                    |r| format!("source bytes {r:?}"),
                );
                let p = paragraphs
                    .last_mut()
                    .filter(|_| open)
                    .ok_or_else(|| fail("defer outside paragraph"))?;
                p.set_ink(ink);
                p.deferred_text(id, sample, location, face, size);
            } else if let Some(spec) = line
                .strip_prefix("page ")
                .or_else(|| line.strip_prefix("page-number "))
                .or_else(|| line.strip_prefix("page-end "))
                .or_else(|| line.strip_prefix("auto-page-end "))
            {
                let plain = line.starts_with("page-number ");
                let inline = plain || line.starts_with("page ");
                let (sample, name) = spec
                    .split_once('\t')
                    .filter(|(s, _)| !s.is_empty())
                    .ok_or_else(|| fail("expected a width sample and label"))?;
                let location = mapping.as_ref().and_then(|(_, o)| o.current()).map_or_else(
                    || format!("paragraph {}", paragraphs.len()),
                    |r| format!("source bytes {r:?}"),
                );
                let target = labels
                    .named(name)
                    .map_err(|e| fail(&format!("{location}: {e}")))?;
                let p = paragraphs
                    .last_mut()
                    .filter(|_| open)
                    .ok_or_else(|| fail("page reference outside paragraph"))?;
                if !inline {
                    p.contents_target = Some(target.paragraph);
                }
                if let Some(colors) = links
                    && toc
                    && !inline
                {
                    p.outline_links(
                        matches!(colors.toc, "section" | "all"),
                        matches!(colors.toc, "page" | "all"),
                        body_ink,
                    );
                }
                p.set_ink(match links {
                    _ if plain => ink,
                    Some(style) if toc && !matches!(style.toc, "all" | "page") => body_ink,
                    Some(style) => style.link,
                    None => ink,
                });
                // Beamer's frame number and PDF page number diverge at
                // the first pause. The complete stream determines both
                // before layout, so a page slot would display the wrong
                // (logical) page and leave unnecessary horizontal space.
                if let Some(first) = target.slide_page {
                    if plain {
                        p.styled_text(&first.to_string(), face, size);
                    } else {
                        p.reference(&first.to_string(), face, size, target.paragraph);
                    }
                } else {
                    let (face, size) = article
                        .as_ref()
                        .map_or((face, size), |a| a.page_style(face, size));
                    let slot = PageSlot {
                        target: target.paragraph,
                        sample: if layout.active() && inline {
                            "8".into()
                        } else {
                            sample.to_owned()
                        },
                        trailing: !inline,
                        description: format!("{location}, label {name:?}"),
                    };
                    if plain {
                        p.page_number(slot, face, size, layout.active());
                    } else if line.starts_with("auto-page-end ") || layout.active() && inline {
                        p.auto_page_reference(slot, face, size);
                    } else {
                        p.page_reference(slot, face, size);
                    }
                }
            } else if let Some((op, value)) = line.split_once(' ')
                && matches!(
                    op,
                    "ref"
                        | "citation"
                        | "prefix-ref"
                        | "auto-ref"
                        | "number-ref"
                        | "plain-number"
                        | "paren-ref"
                        | "Cref"
                        | "cref"
                )
            {
                let paragraph = paragraphs.len().saturating_sub(1);
                let p = paragraphs
                    .last_mut()
                    .filter(|_| open)
                    .ok_or_else(|| fail("reference outside paragraph"))?;
                let ref_face = if op == "paren-ref" && layout.sans_label() {
                    9
                } else {
                    face
                };
                for mut part in labels.parts(op, value).map_err(|e| fail(&e))? {
                    let target = part.target;
                    let claim = op == "auto-ref" && target.is_some_and(|to| to.claim);
                    if claim {
                        // A claim heading joins its name and serial directly.
                        // In prose \autoref uses a nonbreaking word space.
                        let name = part.text.trim_end_matches(|c: char| c.is_ascii_digit());
                        if !name.is_empty()
                            && name.len() < part.text.len()
                            && !name.ends_with(char::is_whitespace)
                        {
                            part.text.insert(name.len(), '\u{a0}');
                        }
                    }
                    if op == "ref" {
                        layout.contents_number(paragraph, &mut part.text);
                    }
                    let color = match (links, target) {
                        (_, None) => ink,
                        (Some(style), Some(to)) if op == "citation" || to.family == "tex-bib" => {
                            style.cite
                        }
                        (Some(_), _) if toc => ink,
                        (Some(style), _) => style.link,
                        (None, _) if matches!(op, "cref" | "Cref") => {
                            layout.explicit_link_ink().unwrap_or(ink)
                        }
                        (None, _) => layout.link_ink().unwrap_or(ink),
                    };
                    p.set_ink(color);
                    if let Some(class) = &article {
                        let start = p.byte_len();
                        for (text, slot) in part.runs(face) {
                            class.text(p, text, slot, size, target.map(|to| to.paragraph));
                        }
                        if target.is_some_and(|to| to.family == "tex-bib") {
                            p.boxed_bibliography_from(start);
                        } else if op == "paren-ref" {
                            p.boxed_reference_from(start);
                        } else if op == "citation"
                            && let Some(to) = target
                        {
                            p.boxed_citation_from(start, to.text);
                        }
                        if part.separate_initial {
                            p.isolate_initial(start);
                        }
                    } else {
                        let start = p.byte_len();
                        for (text, slot) in part.runs(ref_face) {
                            if let Some(to) = target {
                                p.reference(text, slot, size, to.paragraph);
                            } else {
                                p.styled_text(text, slot, size);
                            }
                        }
                        if claim {
                            p.claim_reference_from(start);
                        }
                    }
                }
            } else if let Some(text) = line
                .strip_prefix("text ")
                .or_else(|| line.strip_prefix("heading "))
                .or_else(|| (line == "section-sign").then_some("§"))
                .or_else(|| (line == "word-space").then_some("\u{a0}"))
                .or_else(|| (line == "unresolved-number").then_some("??"))
                .or_else(|| (line == "ja-dash").then_some("–"))
                .or_else(|| {
                    line.strip_prefix("ja-fraction ")
                        .filter(|s| matches!(*s, "¼" | "½" | "¾"))
                })
            {
                let original = text;
                let text = if let Some(caption) = captions.get(&i) {
                    caption.as_str()
                } else if line.starts_with("heading ") {
                    layout.heading(paragraphs.len().saturating_sub(1), text)
                } else {
                    text
                };
                let p = paragraphs
                    .last_mut()
                    .filter(|_| open)
                    .ok_or_else(|| fail("text outside paragraph"))?;
                p.set_ink(ink);
                let start = p.byte_len();
                if matches!(
                    line,
                    "section-sign" | "ja-dash" | "word-space" | "unresolved-number"
                ) || line.starts_with("ja-fraction ")
                {
                    p.mark_script_sign();
                }
                if let Some(class) = &article {
                    p.xurl = xurl;
                    class.text(p, text, face, size, None);
                } else if let Some(ref extra) = fallback {
                    extra.text(p, text, face, size);
                } else {
                    p.styled_text(text, face, size);
                }
                if typewriter {
                    p.typewriter_from(start);
                } else if emphasis {
                    p.emphasis_from(start);
                }
                literal = Some(if captions.contains_key(&i) {
                    original
                } else {
                    text
                });
            } else if line == "newline" {
                literal = Some("\n");
                paragraphs
                    .last_mut()
                    .filter(|_| open)
                    .ok_or_else(|| fail("break outside paragraph"))?
                    .styled_text("\n", face, size);
            } else if let Some(spec) = line
                .strip_prefix("display wrap ")
                .or_else(|| line.strip_prefix("inline wrap "))
            {
                let mut words = spec.split_whitespace();
                let gap = words
                    .next()
                    .and_then(|s| s.parse().ok())
                    .ok_or_else(|| fail("invalid display gap"))?;
                let object = |words: &mut std::str::SplitWhitespace<'_>| {
                    let mut next = || {
                        words
                            .next()
                            .and_then(|s| s.parse().ok())
                            .ok_or_else(|| fail("invalid display part"))
                    };
                    let b = Object {
                        id: next()? as usize,
                        width: next()?,
                        up: next()?,
                        down: next()?,
                    };
                    Ok::<_, String>(b)
                };
                // Both alternatives reference the same marks. Charge the
                // visible leaves once, checking both sets of references.
                let whole = object(&mut words)?;
                let intact = scene
                    .nodes
                    .get(whole.id)
                    .ok_or_else(|| fail("missing display box"))?
                    .leaves;
                let before = scene.leaves;
                let first = object(&mut words)?;
                scene.charge(first.id, limit).map_err(fail)?;
                let mut rest = Vec::new();
                let mut joined = Vec::new();
                while let Some(kind) = words.next() {
                    let space = words
                        .next()
                        .and_then(|s| s.parse().ok())
                        .ok_or_else(|| fail("invalid operator space"))?;
                    let kind = match kind {
                        "pre-rel" | "pre-bin" | "pre-word" | "pre-word-it"
                            if line.starts_with("inline ") =>
                        {
                            joined.push(rest.len());
                            &kind[4..]
                        }
                        "join-bin" if line.starts_with("display ") => {
                            joined.push(rest.len());
                            "bin"
                        }
                        _ => kind,
                    };
                    let cut = match kind {
                        "wide" => MathBreak::Wide(space),
                        "rel" => MathBreak::Relation(space),
                        "bin" => MathBreak::Binary(space),
                        "bmod" => MathBreak::Modulo(space),
                        "pre-mapping" if line.starts_with("inline ") => {
                            joined.push(rest.len());
                            MathBreak::Mapping(space)
                        }
                        "word" | "word-it" => MathBreak::Word {
                            space,
                            italic: kind == "word-it",
                        },
                        _ => return Err(fail("invalid math break")),
                    };
                    let part = object(&mut words)?;
                    scene.charge(part.id, limit).map_err(fail)?;
                    rest.push((cut, part));
                }
                if scene.leaves - before != intact {
                    return Err(fail("inconsistent display marks"));
                }
                observe(whole);
                if line.starts_with("inline ") {
                    let ams = article.is_some();
                    let tex_lines = scene
                        .book
                        .as_ref()
                        .and_then(|b| b.breaks)
                        .is_none_or(|mode| mode.lines == BreakAlgorithm::Tex);
                    let slide_run = slide_formats
                        .last()
                        .is_some_and(|(i, _, _)| *i + 1 == paragraphs.len())
                        || slides.current().is_some_and(|n| stock.contains_key(&n));
                    let p = paragraphs
                        .last_mut()
                        // A slide may carry only a background color. Its
                        // formulas still have a whole, unbroken alternative.
                        .filter(|_| open && (layout.active() || beamer || ams))
                        .ok_or_else(|| fail("inline break outside a supported paragraph"))?;
                    p.set_ink(ink);
                    if beamer && !slide_run
                        || ams
                            && (!tex_lines
                                || p.english.is_none()
                                || p.block.align != Alignment::Justify)
                    {
                        p.styled_inline_math(whole, math_size);
                    } else {
                        p.spaced_inline(whole, first, rest, math_size, &joined);
                    }
                } else {
                    let mut p =
                        Paragraph::spaced_display(whole, first, rest, gap, math_size, &joined)
                            .map_err(|_| fail("invalid breakable display"))?;
                    p.block = block;
                    if auto {
                        p.block.align = Alignment::Center;
                    }
                    p.set_initial_ink(ink);
                    p.set_equation_tag(tag.take());
                    paragraphs.push(p);
                    open = false;
                }
            } else if let Some(spec) = line.strip_prefix("display multline ") {
                let mut words = spec.split_whitespace();
                let gap = words
                    .next()
                    .and_then(|s| s.parse::<u32>().ok())
                    .ok_or_else(|| fail("invalid multline gap"))?;
                let mut rows = Vec::new();
                while let Some(id) = words.next() {
                    let mut next = || {
                        words
                            .next()
                            .and_then(|s| s.parse().ok())
                            .ok_or_else(|| fail("invalid multline row"))
                    };
                    let row = Object {
                        id: id.parse().map_err(|_| fail("invalid multline object"))?,
                        width: next()?,
                        up: next()?,
                        down: next()?,
                    };
                    scene.charge(row.id, limit).map_err(fail)?;
                    rows.push(row);
                }
                let mut p = Paragraph::multline(rows, gap, math_size)
                    .map_err(|_| fail("invalid multline dimensions"))?;
                p.block.before = block.before;
                p.set_initial_ink(ink);
                p.set_equation_tag(tag.take());
                paragraphs.push(p);
                open = false;
            } else if line.starts_with("inline ") || line.starts_with("display ") {
                let mut fields = line.split_whitespace();
                let display = fields.next() == Some("display");
                let mut number = || {
                    fields
                        .next()
                        .and_then(|s| s.parse::<u32>().ok())
                        .ok_or_else(|| fail("invalid object"))
                };
                let obj = Object {
                    id: number()? as usize,
                    width: number()?,
                    up: number()?,
                    down: number()?,
                };
                if fields.next().is_some() || obj.width == 0 {
                    return Err(fail("invalid object dimensions"));
                }
                scene.charge(obj.id, limit).map_err(fail)?;
                observe(obj);
                if display {
                    let mut p = Paragraph::default();
                    p.block = block;
                    if auto {
                        p.block.align = Alignment::Center;
                    }
                    p.set_ink(ink);
                    p.styled_object(obj, math_size);
                    p.set_equation_tag(tag.take());
                    paragraphs.push(p);
                    open = false;
                } else {
                    let p = paragraphs
                        .last_mut()
                        .filter(|_| open)
                        .ok_or_else(|| fail("inline box outside paragraph"))?;
                    p.set_ink(ink);
                    p.styled_inline_math(obj, math_size);
                }
            } else if line.split_whitespace().next() == Some("put") {
                return Err(fail("absolute placement in flow"));
            } else if let Some(value) = line
                .strip_prefix("mlink ")
                .or_else(|| line.strip_prefix("mjump "))
            {
                let (spec, name) = value
                    .rsplit_once(' ')
                    .ok_or_else(|| fail("expected a math reference"))?;
                let target = labels.named(name)?.paragraph;
                labels
                    .math
                    .linked_box(
                        &mut scene.nodes,
                        spec,
                        target,
                        links.map(|c| c.link),
                        line.starts_with("mjump ")
                            .then_some(if roman { 6 } else { 0 }),
                    )
                    .map_err(fail)?;
            } else {
                scene.push(line, slots, limit).map_err(fail)?;
                labels.math.inherit(&scene.nodes);
            }
            if line.starts_with("display ")
                && let Some(p) = paragraphs.last_mut()
            {
                // A display creates a paragraph without the "paragraph"
                // token. Consume the preceding statement's skip here too.
                if let Some(class) = &mut article {
                    class.take_postskip(p);
                }
                if let Some(points) = point_fonts.current() {
                    p.set_display_points(points);
                }
                p.display_math = true;
                p.article_ink = article.is_some();
                if let Some(edges) = bounds {
                    p.set_display_bounds(edges).map_err(fail)?;
                }
            }
            if beamer
                && let Some(p) = paragraphs.last_mut()
                && p.line_pitch.is_none()
                && p.byte_len() > 0
                && let Some(pt) = size
            {
                p.line_pitch = slides::beamer_pitch(pt);
            }
            if let (Some((source, origins)), Some((len, start)), Some(p)) =
                (&mut mapping, before, paragraphs.last())
            {
                let a = if len == paragraphs.len() { start } else { 0 };
                let paragraph = if pending_note.is_some() {
                    labels.paragraphs + notes.len()
                } else {
                    paragraphs.len() - 1
                };
                origins
                    .record(paragraph, a..p.byte_len(), literal, source)
                    .map_err(|e| fail(&e))?;
                if captions.contains_key(&i) {
                    origins.generated_caption(paragraph, a..p.byte_len());
                }
            }
        }
        if pending_note.is_some() {
            return Err("unclosed footnote".into());
        }
        if link.is_some() {
            return Err("unclosed link".into());
        }
        point_fonts.finish()?;
        bookmarks.finish(&mut paragraphs)?;
        languages.finish()?;
        slides.finish(paragraphs.len())?;
        slides.number(&mut paragraphs, fonts);
        if wide.is_some() {
            return Err("unclosed full-width panel".into());
        }
        if display_group.is_some() {
            return Err("unclosed display source".into());
        }
        if pending_item.is_some() {
            return Err("list item requires a paragraph".into());
        }
        if let Some((_, origins)) = mapping {
            origins.finish()?;
        }
        // Article divisions stay whole and bind to the next body block
        // only when one exists. Attached notes are never that successor.
        if let Some(last) = paragraphs.last_mut()
            && last.heading.is_some()
            && last.keep_whole
        {
            last.keep_next = false;
        }
        if let Some(class) = article {
            class.finish(scene.book.as_mut(), &mut paragraphs);
            if let Some(last) = paragraphs.iter_mut().rev().find(|p| p.bottom_at.is_none()) {
                last.keep_next = false;
            }
        }
        for (index, spec) in slide_fills {
            paragraphs
                .get_mut(index)
                .ok_or("missing slide background layer")?
                .set_slide_background(spec)?;
        }
        if !stock.is_empty() {
            let mut start = 0;
            for frame in paragraphs.chunk_by_mut(|a, b| {
                a.slide.as_ref().map(|s| s.page) == b.slide.as_ref().map(|s| s.page)
            }) {
                if let Some(spec) = frame[0].slide.as_ref().and_then(|s| stock.get(&s.page)) {
                    Paragraph::beamer_frame(frame, spec, fonts)?;
                    let tag: std::sync::Arc<str> = format!("beamer-v1 {spec}").into();
                    scene
                        .slide_tags
                        .extend((start..start + frame.len()).map(|i| (i, tag.clone())));
                }
                start += frame.len();
            }
        }
        for (index, spec, authored) in slide_formats {
            let previous = index
                .checked_sub(1)
                .and_then(|i| paragraphs[i].slide.as_ref()?.panel);
            if let Some(p) = paragraphs.get_mut(index) {
                let first = previous != p.slide.as_ref().and_then(|s| s.panel);
                let sheet = &scene.book.as_ref().ok_or("missing slide sheet")?.settings;
                p.slide_format_on(spec, fonts, first, (sheet.width, sheet.height))?;
                if let Some(graphic) = slide_graphics.remove(&index) {
                    p.fit_slide_graphic(|id, area| {
                        let mut image = graphic.fit(area)?;
                        image.width = image.width.round();
                        image.height = image.height.round();
                        let size = (image.width as u32, image.height as u32);
                        scene.nodes[id].item = Item::Image(Box::new(image));
                        Ok(size)
                    })?;
                }
                // Flowing frames are exported directly as Beamer source.
                // Their proof positions must not invalidate the next
                // ordinary frame's layout tags.
                if !slides.flowing(index, p) && authored {
                    scene.slide_tags.push((index, spec.into()));
                }
            }
        }
        if !stock.is_empty() {
            scene.slide_tags.sort_by_key(|p| p.0);
        }
        layout.apply(scene.book.as_mut(), &mut paragraphs, roman, fonts, |name| {
            labels.named(name).ok().map(|l| l.paragraph)
        })?;
        callouts.apply(&mut paragraphs)?;
        multicol.apply(&mut paragraphs, scene.book.as_ref())?;
        if let Some(book) = &scene.book
            && book.composition.is_some()
        {
            scene.columns = book.columns;
        }
        if let Some(js) = scene
            .book
            .as_ref()
            .and_then(|book| book.composition.as_ref())
        {
            js.style_notes(&mut notes, fonts);
        }
        if reading {
            let hidden: std::collections::BTreeSet<_> = source
                .lines()
                .take_while(|line| line.trim() != "...")
                .filter_map(|line| line.trim().strip_prefix("// nav-fold:"))
                .flat_map(str::split_whitespace)
                .collect();
            let mut math = std::collections::BTreeSet::new();
            let mut folded = std::collections::BTreeSet::new();
            for (name, label) in labels.navigation_labels() {
                if hidden.contains(name) {
                    folded.insert(label.paragraph);
                }
                if matches!(
                    label.family,
                    "definition"
                        | "proposition"
                        | "theorem"
                        | "lemma"
                        | "corollary"
                        | "remark"
                        | "example"
                ) {
                    math.insert(label.paragraph);
                }
            }
            let em = scene.book.as_ref().map_or(10., |b| b.settings.size);
            let auto = scene
                .book
                .as_ref()
                .is_none_or(|b| b.article_guide.is_none() && b.composition.is_none())
                && !source
                    .lines()
                    .take_while(|line| line.trim() != "...")
                    .any(|s| s.trim() == "// nav-local: off");
            Paragraph::reader_lists(
                &mut paragraphs,
                &math,
                &folded,
                links.map_or([21, 87, 176], |c| c.link),
                em,
                auto,
            );
        }
        paragraphs.extend(notes);
        if scene.book.as_ref().is_some_and(|b| b.lmodern) {
            if roman
                && !super::texts::english_article(commands)
                && super::texts::grid_roman(commands)
            {
                article::Fallback::latin(&mut paragraphs, bodies);
            }
            for p in &mut paragraphs {
                p.lmodern = p.article_ink;
            }
        }
        if fonts.extra {
            let body = scene.book.as_ref().map(|book| book.settings.size);
            article::complete_runs(bodies, &mut paragraphs, body);
        }
        if let Some(mode) = ams_japanese {
            let base = scene.book.as_ref().map_or(10., |b| b.settings.size);
            for p in &mut paragraphs {
                p.article_japanese(mode, base);
            }
        }
        Ok((scene, paragraphs, labels))
    }

    fn charge(&mut self, id: usize, limit: usize) -> Result<(), &'static str> {
        let node = self.nodes.get(id).ok_or("box must already exist")?;
        self.leaves = self.leaves.saturating_add(node.leaves);
        if self.leaves > limit {
            return Err("too many visible marks");
        }
        Ok(())
    }

    fn push(&mut self, line: &str, slots: &impl Slots, limit: usize) -> Result<(), &'static str> {
        let mut words = line.split_whitespace();
        let op = words.next().ok_or("empty command")?;
        let mut number = || {
            words
                .next()
                .and_then(|w| w.parse::<i32>().ok())
                .ok_or("expected integer")
        };
        let index = |n| usize::try_from(n).map_err(|_| "negative index");
        let mut placed = || {
            let id = index(number()?)?;
            if id >= self.nodes.len() {
                return Err("box must already exist");
            }
            Ok(Placement {
                id,
                x: number()?,
                y: number()?,
            })
        };
        if op == "put" {
            let root = placed()?;
            self.charge(root.id, limit)?;
            self.roots.push(root);
        } else {
            let node = match op {
                // Width belongs to the layout box. Count even inkless leaves
                // against the expansion budget for repeated subtrees.
                "blank" => Node {
                    item: Item::Blank,
                    leaves: 1,
                },
                "paint" => {
                    let id = index(number()?)?;
                    let child = self.nodes.get(id).ok_or("box must already exist")?;
                    let mut channel = || u8::try_from(number()?).map_err(|_| "invalid box color");
                    Node {
                        item: Item::Paint(id, [channel()?, channel()?, channel()?]),
                        leaves: child.leaves,
                    }
                }
                "vstack" => {
                    let fallback = index(number()?)?;
                    let child = self.nodes.get(fallback).ok_or("box must already exist")?;
                    let face = index(number()?)?;
                    let slot = index(number()?)?;
                    let size = u16::try_from(number()?).map_err(|_| "invalid stack size")?;
                    let design = u8::try_from(number()?).map_err(|_| "invalid stack design")?;
                    let steps = u16::try_from(number()?).map_err(|_| "invalid stack height")?;
                    let width = u32::try_from(number()?).map_err(|_| "invalid stack advance")?;
                    let up = number()?;
                    if !slots.measured(face, slot)
                        || size == 0
                        || design > 3
                        || !(2..=4096).contains(&steps)
                        || width == 0
                        || width > u32::from(size) * 2
                        || up < 0
                        || up > i32::from(steps) * i32::from(size)
                    {
                        return Err("invalid CMEX assembly");
                    }
                    if face == 0 {
                        self.stacks.push(assembly::Request {
                            node: self.nodes.len(),
                            slot,
                            size,
                            design,
                            steps,
                            width,
                            up,
                        });
                    }
                    Node {
                        item: Item::Shift(Placement {
                            id: fallback,
                            x: 0,
                            y: 0,
                        }),
                        // A brace has up to two extender runs, all other
                        // recipes use at most one piece per 0.6em step.
                        leaves: child.leaves.max(2 * usize::from(steps)),
                    }
                }
                "shift" => {
                    let p = placed()?;
                    Node {
                        item: Item::Shift(p),
                        leaves: self.nodes[p.id].leaves,
                    }
                }
                "pair" => {
                    let a = placed()?;
                    let b = placed()?;
                    Node {
                        item: Item::Pair(a, b),
                        leaves: self.nodes[a.id]
                            .leaves
                            .saturating_add(self.nodes[b.id].leaves),
                    }
                }
                "glyph" | "sized" | "ldots" | "cdots" | "bars" | "brace" => {
                    let face = index(number()?)?;
                    let slot = index(number()?)?;
                    let size = if op != "glyph" {
                        u16::try_from(number()?)
                            .ok()
                            .filter(|n| *n > 0)
                            .ok_or("invalid glyph size")?
                    } else {
                        1000
                    };
                    if !slots.measured(face, slot) {
                        return Err("unmeasured glyph");
                    }
                    let cluster = if matches!(op, "ldots" | "cdots") {
                        let step = u16::try_from(number()?)
                            .ok()
                            .filter(|n| *n > 0)
                            .ok_or("invalid ellipsis step")?;
                        Cluster::Ellipsis(if op == "ldots" { '…' } else { '⋯' }, step)
                    } else if op == "brace" {
                        Cluster::Brace(brace::Brace::new(size, number()?, number()?, number()?)?)
                    } else if op == "bars" {
                        let height = number()?;
                        let weight = u16::try_from(number()?).map_err(|_| "invalid bar width")?;
                        let step = u16::try_from(number()?).map_err(|_| "invalid bar step")?;
                        if height < i32::from(size)
                            || weight == 0
                            || weight >= size
                            || step >= size
                            || step != 0 && step <= weight
                        {
                            return Err("invalid vertical bars");
                        }
                        Cluster::Bars {
                            height,
                            weight,
                            step,
                        }
                    } else if op == "sized" && words.clone().next() == Some("fallback") {
                        words.next();
                        let dx = words
                            .next()
                            .and_then(|w| w.parse::<i16>().ok())
                            .filter(|dx| dx.unsigned_abs() <= size)
                            .ok_or("invalid glyph fallback offset")?;
                        Cluster::FallbackOffset(dx)
                    } else if op == "sized" && matches!(words.clone().next(), Some("cmex" | "amsb"))
                    {
                        let amsb = words.next() == Some("amsb");
                        let index = words
                            .next()
                            .and_then(|s| s.parse::<u16>().ok())
                            .filter(|&i| i < if amsb { 12 } else { 512 })
                            .ok_or("invalid extension glyph index")?;
                        let mut offset = || {
                            words
                                .next()
                                .and_then(|s| s.parse::<i16>().ok())
                                .filter(|x| u32::from(x.unsigned_abs()) <= 4 * u32::from(size))
                                .ok_or("invalid extension glyph offset")
                        };
                        Cluster::Extension {
                            index: if amsb { 512 + index } else { index },
                            dx: offset()?,
                            dy: offset()?,
                        }
                    } else {
                        Cluster::Single
                    };
                    Node {
                        item: Item::Leaf(Mark::Glyph(face, slot, size, cluster)),
                        leaves: cluster.count(),
                    }
                }
                "mtext" => {
                    let i = index(number()?)?;
                    let size = u16::try_from(number()?)
                        .ok()
                        .filter(|n| *n > 0)
                        .ok_or("invalid text size")?;
                    let count = slots.glyph_count(i).ok_or("unmeasured formula text")?;
                    Node {
                        item: Item::Leaf(Mark::Text(i, size)),
                        // Account for every glyph even if a shared subtree is repeated.
                        leaves: count.max(1),
                    }
                }
                "stroke" => {
                    let (x, y, w) = (number()?, number()?, number()?);
                    if w <= 0 || (x == 0 && y == 0) {
                        return Err("empty stroke");
                    }
                    let item = match words.next() {
                        None => Item::Leaf(Mark::Stroke(x, y, w)),
                        Some("bottom") if x > 0 && y == 0 => Item::Rule {
                            width: x,
                            height: w,
                            lift: 0,
                        },
                        _ => return Err("extra arguments"),
                    };
                    Node { item, leaves: 1 }
                }
                _ => return Err("unknown drawing command"),
            };
            self.nodes.push(node);
        }
        if words.next().is_some() {
            return Err("extra arguments");
        }
        Ok(())
    }

    // No recursion, and no duplicated arrays of marks for intermediate boxes.
    pub fn visit(&self, mut draw: impl FnMut(f64, f64, Mark, Option<[u8; 3]>)) {
        for root in &self.roots {
            self.visit_box(root.id, |x, y, m, ink| {
                draw(x + f64::from(root.x), y + f64::from(root.y), m, ink)
            });
        }
    }

    // Print, preview and selection use the same point coordinates. Round
    // fractional drawing offsets once at the destination surface. Keep
    // the existing point arithmetic for integer glyph and rule boxes.
    pub fn visit_placed(
        &self,
        id: usize,
        origin: [f32; 2],
        scale: f32,
        mut draw: impl FnMut(f32, f32, Mark, Option<[u8; 3]>),
    ) {
        let mut exact_x = self.exact_x.get(&id).map(|xs| xs.iter());
        self.visit_box(id, |dx, dy, mark, ink| {
            let dx = exact_x
                .as_mut()
                .and_then(|xs| xs.next())
                .copied()
                .unwrap_or(dx);
            let point = |start: f32, offset: f64| match mark {
                Mark::Label(_) | Mark::Path(_) => {
                    (f64::from(start) + offset * f64::from(scale)) as f32
                }
                _ => start + offset as f32 * scale,
            };
            draw(point(origin[0], dx), point(origin[1], dy), mark, ink)
        });
    }

    pub fn visit_box(&self, id: usize, mut draw: impl FnMut(f64, f64, Mark, Option<[u8; 3]>)) {
        let mut stack = vec![(id, 0i64, 0i64, None)];
        while let Some((id, x, y, ink)) = stack.pop() {
            match self.nodes[id].item {
                Item::Blank => {}
                Item::Paint(child, color) => stack.push((child, x, y, Some(color))),
                Item::Leaf(mark) => draw(x as f64, y as f64, mark, ink),
                Item::Rule {
                    width,
                    height,
                    lift,
                } => draw(
                    x as f64,
                    y as f64 - f64::from(lift) - f64::from(height) / 2.,
                    Mark::Stroke(width, 0, height),
                    ink,
                ),
                Item::Image(ref image) => {
                    let up = if image.panel.is_none() {
                        image.millipoints().1
                    } else {
                        0
                    };
                    draw(x as f64, y as f64 - f64::from(up), Mark::Image(image), None)
                }
                Item::Drawing { up, ref parts } => {
                    let x = x as f64;
                    let top = (y - i64::from(up)) as f64;
                    for part in parts {
                        match part {
                            Part::Path(path) => draw(x, top, Mark::Path(path), None),
                            Part::Label(label) => {
                                let [left, baseline] = label.baseline;
                                draw(x + left, top + baseline, Mark::Label(label), None);
                            }
                        }
                    }
                }
                Item::Sketch(ref figure) => {
                    for &[a, b, u, v] in &figure.lines {
                        draw(
                            (x + i64::from(a)) as f64,
                            (y + i64::from(b - figure.h)) as f64,
                            Mark::Stroke(u - a, v - b, figure.stroke),
                            ink,
                        );
                    }
                }
                Item::Shift(p) => stack.push((p.id, x + i64::from(p.x), y + i64::from(p.y), ink)),
                Item::Pair(left, right) => {
                    for p in [right, left] {
                        stack.push((p.id, x + i64::from(p.x), y + i64::from(p.y), ink));
                    }
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn point_sizes_restore_the_outer_scope_and_validate_both_coordinates() {
        let mut stack = FontSizes::default();
        for spec in [
            "",
            "0 12",
            "8",
            "8 inf",
            "NaN 10",
            "128.01 12",
            "10 256.5",
            "10 0 1",
        ] {
            assert!(stack.start(spec).is_err());
        }
        assert!(stack.end().is_err());
        stack.start("8.5 11").unwrap();
        let small = stack.current().unwrap();
        assert_eq!((small.size, small.leading), (8.5, 11.));
        stack.start("12 0").unwrap();
        assert!(stack.finish().is_err());
        assert_eq!(stack.current().unwrap().size, 12.);
        stack.end().unwrap();
        assert_eq!(stack.current(), Some(small));
        stack.end().unwrap();
        stack.finish().unwrap();
        for _ in 0..128 {
            stack.start("9 0").unwrap();
        }
        assert!(stack.start("9 0").is_err());
    }

    #[test]
    fn drawing_uses_one_box_and_paragraph_but_charges_every_segment() {
        let input = "drawing 500 400\tP 5 0 0 0 -1 -1 -1 0 0 M 5 5 L 10 200 L 20 90\nparagraph\nanchor figure f\nheading 1\ntext caption";
        let (scene, blocks) = Scene::flow(input, &[], 2).unwrap();
        assert_eq!((blocks.len(), scene.node_count(), scene.leaves), (2, 1, 2));
        let index = references::Index::read(input).unwrap();
        assert_eq!(index.lookup("figure f").unwrap().paragraph, 1);
        let mut marks = vec![];
        scene.visit_box(0, |x, y, mark, _| {
            assert!(matches!(mark, Mark::Path(_)));
            marks.push((x, y));
        });
        assert_eq!(marks, [(0., -400.)]);
        assert!(
            matches!(Scene::flow(input, &[], 1), Err(msg) if msg.ends_with("too many visible marks"))
        );
    }

    #[test]
    fn drawing_rounds_only_the_display_extent_and_keeps_the_top_left_origin() {
        let input = "drawing 500.25 400.125\tP 0.25 0 0 0 -1 -1 -1 0 0 M 5 5 L 500.125 400";
        let (scene, _) = Scene::flow(input, &[], 1).unwrap();
        let mut paths = Vec::new();
        scene.visit_box(0, |x, y, mark, _| {
            let Mark::Path(path) = mark else { panic!() };
            paths.push((x, y, path.to_string()));
        });
        assert_eq!(paths, [(0., -401., "M5 5L500.125 400".into())]);
    }

    #[test]
    fn spanning_panels_group_their_caption_but_not_their_neighbours() {
        let commands = concat!(
            "columns 20 17\nparagraph\ntext Intro\nwide-start\n",
            "paragraph\ntext Body\nparagraph\ntext Caption\nwide-end\nparagraph\ntext End"
        );
        let (_, body) = Scene::flow(commands, &[], 8).unwrap();
        assert_eq!(
            body.iter()
                .map(|p| (p.full_width, p.keep_whole, p.keep_next))
                .collect::<Vec<_>>(),
            [
                (false, false, false),
                (true, true, true),
                (true, true, false),
                (false, false, false)
            ]
        );
        for bad in [
            "wide-end",
            "wide-start",
            "wide-start\nwide-end",
            "wide-start\nwide-start",
            "wide-start\ncolumns 20 17",
        ] {
            let error = Scene::flow(bad, &[], 8).err().unwrap();
            assert!(error.contains("full-width panel"), "{bad} {error}");
        }
    }

    #[test]
    fn only_terminal_article_headings_relax_the_keep_with_next_block() {
        let section = "paragraph\nrunning section End\nheading End\nwhole\nkeep";
        let chapter = "paragraph\nrunning chapter Start\nheading Start\nwhole\nkeep";
        let (_, sole) = Scene::flow(section, &[], 8).unwrap();
        assert!(sole[0].keep_whole && !sole[0].keep_next);

        let open = format!("{chapter}\nitem 0 -\nparagraph\ntext Item\nbottom 8 * Note\nlist-end");
        let (_, p) = Scene::flow(&format!("{open}\n{section}"), &[], 8).unwrap();
        assert!(p[0].keep_whole && p[0].keep_next);
        assert!(p[2].keep_whole && !p[2].keep_next);
        assert!(p[3].bottom_at.is_some());

        // Generic keep constraints remain strict, even after a "heading"
        // command. Captions and theorems also emit that inline command.
        for other in [
            "paragraph\nheading Caption\nwhole\nkeep",
            "paragraph\ntext End\nkeep",
            "paragraph\nrunning section Title\nheading Title\nkeep",
            "intertext Note",
        ] {
            let (_, body) = Scene::flow(other, &[], 8).unwrap();
            assert!(body[0].keep_next, "{other}");
        }
    }

    #[test]
    fn explanation_keeps_the_next_display_and_counts_towards_reference_targets() {
        let src = "stroke 1 0 1\ndisplay 0 1 1 1\nintertext note\nanchor equation end\ntag (A)\ndisplay 0 1 1 1";
        let (_, blocks) = Scene::flow(src, &[], 2).unwrap();
        assert_eq!(blocks.len(), 3);
        assert!(blocks[1].keep_next && blocks[1].keep_whole);
        let index = references::Index::read(src).unwrap();
        assert_eq!(index.lookup("equation end").unwrap().paragraph, 2);
    }

    #[test]
    fn ams_postskip_belongs_to_the_display_and_does_not_leak_into_text() {
        for (kind, expected) in [
            ("proof", ArticleSkip::Proof),
            ("theorem", ArticleSkip::Theorem),
        ] {
            let source = format!(
                "english-article\nstroke 1 0 1\narticle-part after-{kind}\n\
                 display 0 10 6 4\nparagraph\ntext Next."
            );
            let (_, blocks) = Scene::flow(&source, &[], 2).unwrap();
            assert_eq!(blocks.len(), 2);
            assert!(
                blocks[0].display_math && blocks[0].article_after == expected,
                "{kind}"
            );
            assert!(blocks[1].article_after == ArticleSkip::Fixed);
        }
    }

    #[test]
    fn alignment_pairs_must_partition_the_measured_tree_in_order() {
        let display = concat!(
            "english-article\nstroke 1 0 1\nstroke 1 0 1\npair 0 0 0 1 0 0\n",
            "display 2 10 6 4\nams-fields 0 0 5 4 pairs ",
        );
        for spec in ["2 2 0 1", "3 2 0 2"] {
            let (scene, _) = Scene::flow(&format!("{display}{spec}"), &[], 2).unwrap();
            assert_eq!(scene.leaves, 2);
        }
        for spec in [
            "1 1 0",
            "2 0 0 1",
            "2 11 0 1",
            "2 2",
            "2 2 1",
            "2 2 0",
            "2 2 0 0",
            "2 2 1 0",
            "2 2 0 2",
            "3 2 0 1 2",
            "3 4294967295 0 2",
            "2 2 0 x",
        ] {
            assert!(
                Scene::flow(&format!("{display}{spec}"), &[], 2).is_err(),
                "{spec}"
            );
        }
        let shifted = display.replace("0 0 0 1 0 0", "0 1 0 1 0 0");
        assert!(Scene::flow(&format!("{shifted}2 2 0 1"), &[], 2).is_err());
    }

    #[test]
    fn alignment_fields_are_bounded_by_their_display() {
        let row = "stroke 1 0 1\ndisplay 0 10 6 4\n";
        let article = format!("english-article\n{row}ams-fields ");
        let valid = "2 7 5 4";
        let (_, blocks) = Scene::flow(&format!("{article}{valid}"), &[], 1).unwrap();
        assert_eq!(blocks.len(), 1);
        for dimensions in [
            "3 8 5 4",
            "2 7 7 4",
            "2 7 6 5",
            "1 1 1",
            "0 0 0 0 0",
            "4294967295 4 0 0",
            "2 7 5 4\nams-fields 2 7 5 4",
        ] {
            let bad = format!("{article}{dimensions}");
            assert!(Scene::flow(&bad, &[], 1).is_err(), "{bad}");
        }
        for prefix in [
            row,
            "english-article\n",
            "english-article\nparagraph\ntext a\n",
        ] {
            let bad = format!("{prefix}ams-fields {valid}");
            assert!(Scene::flow(&bad, &[], 1).is_err(), "{bad}");
        }
    }

    #[test]
    fn fractional_bounds_belong_to_the_intact_display() {
        let commands = "stroke 1 0 1\npair 0 0 0 0 4 0\n";
        for body in [
            "display 1 7 1651 1416",
            "display wrap 400 1 7 1651 1416 0 3 1651 1416 bin 1 0 3 1 1",
        ] {
            let line = format!("{commands}{body}");
            assert!(Scene::flow(&line, &[], 2).is_ok());
            let with = |edges| Scene::flow(&format!("{line} bounds {edges}"), &[], 2);
            assert!(with("1651393 1415974").is_ok());
            for invalid in [
                "1651500 1415974",
                "1651393 1415499",
                "-1 0",
                "0",
                "0 0 0",
                "4294967296 0",
            ] {
                assert!(with(invalid).is_err(), "{invalid}");
            }
        }
        let inline = format!("{commands}paragraph\ninline 1 7 1651 1416 bounds 1651393 1415974");
        assert!(Scene::flow(&inline, &[], 2).is_err());
    }

    #[test]
    fn wrapping_checks_both_layouts_but_charges_the_marks_once() {
        let drawing = "stroke 1 0 1\npair 0 0 0 0 4 0\ndisplay wrap 400 ";
        let valid = "1 7 1 1 0 3 1 1 bin 1 0 3 1 1";
        let (scene, blocks) = Scene::flow(&format!("{drawing}{valid}"), &[], 2).unwrap();
        assert_eq!((scene.leaves, blocks.len()), (2, 1));
        assert!(Scene::flow(&format!("{drawing}{valid}"), &[], 1).is_err());
        for bad in [
            "1 7 1 1 0 3 1 1",
            "1 7 1 1 0 3 1 1 bin 2 0 3 1 1",
            "1 7 1 1 0 3 1 1 unary 1 0 3 1 1",
            "1 7 1 1 0 3 1 1 rel 1 2 3 1 1",
            "0 7 1 1 0 3 1 1 rel 1 0 3 1 1",
        ] {
            assert!(
                Scene::flow(&format!("{drawing}{bad}"), &[], 10).is_err(),
                "{bad}"
            );
        }
    }

    #[test]
    fn inline_code_accepts_a_body_pair_without_optional_fonts() {
        let (_, p) = Scene::flow("paragraph\nstyle mono 11\ntext --flag_i\n", &[], 8).unwrap();
        assert_eq!(p.len(), 1);
        assert!(Scene::flow("paragraph\nstyle mono -1\ntext x\n", &[], 8).is_err());
        assert!(Scene::flow("paragraph\nstyle mono1 9\ntext x\n", &[], 8).is_err());
    }

    #[test]
    fn flow_validates_the_box_before_placing_it() {
        let prefix = "stroke 1 0 1\n";
        for bad in [
            "ink 255 0 256",
            "ink 0 0",
            "block left -1 0",
            "block nowhere 0 0",
            "style 0 NaN",
            "style 0 -1",
            "style 0 11 extra",
            "inline 0 1 1 1",
            "paragraph\ninline 1 1 1 1",
            "display 0 0 1 1",
            "display 0 1 1 1\ntext unexpected",
            "display 0 1 1 1\ndisplay 0 1 1 1",
            "paragraph\nput 0 0 0",
        ] {
            assert!(Scene::flow(&format!("{prefix}{bad}"), &[], 1).is_err());
        }
        let commands =
            format!("{prefix}paragraph\ntext put 0 0 0\ninline 0 1 1 1\ndisplay 0 1 1 1");
        let (scene, paras) = Scene::flow(&commands, &[], 2).unwrap();
        assert_eq!((paras.len(), scene.leaves), (2, 2));
        assert!(!paras[0].display_math && paras[1].display_math);
    }

    #[test]
    fn math_space_advances_without_painting_or_evading_the_leaf_limit() {
        let input = "blank\nstroke 10 0 1\npair 0 0 0 1 2000 0\nput 2 0 0";
        assert!(Scene::parse(input, &[], 1).is_err());
        let scene = Scene::parse(input, &[], 2).unwrap();
        let mut points = Vec::new();
        scene.visit(|x, y, _, _| points.push((x, y)));
        assert_eq!(points, [(2000., 0.)]);
        let (standalone, _) = Scene::flow("blank\nparagraph\ninline 0 1000 0 0", &[], 1).unwrap();
        standalone.visit_box(0, |_, _, _, _| panic!("a blank has no ink"));
    }

    #[test]
    fn inline_marks_attach_to_utf8_offsets_without_splitting_the_sentence() {
        let src = concat!(
            "paragraph\ntext 話\nfootnote-start 2\ntext First.\nfootnote-end\n",
            "text 題\nfootnote-start 7\nweb-url https://example.org/\ntext Second.\nend-link\nfootnote-end\ntext End."
        );
        let (_, p) = Scene::flow(src, &[], 8).unwrap();
        assert_eq!(p.len(), 3);
        assert_eq!(p[0].plain_text(), "話2題7End.");
        assert_eq!(p[1].bottom_at, Some((0, "話".len())));
        assert_eq!(p[2].bottom_at, Some((0, "話2題".len())));
        assert_eq!(p[2].plain_text(), "7Second.");
        for invalid in [
            "footnote-start 1\nparagraph",
            "paragraph\nfootnote-start 0\nfootnote-end",
            "paragraph\nfootnote-start 1\ntext note",
            "paragraph\nfootnote-end",
            "paragraph\nfootnote-start 1\nparagraph\ntext body\nfootnote-end",
            "paragraph\nfootnote-start 1\nfootnote-start 2\nfootnote-end\nfootnote-end",
            "paragraph\nweb-url https://example.org/\nfootnote-start 1\ntext note\nfootnote-end\nend-link",
        ] {
            assert!(Scene::flow(invalid, &[], 8).is_err(), "{invalid}");
        }
    }

    #[test]
    fn links_follow_text_and_references_without_changing_paragraphs() {
        let src = "paragraph\nweb-url https://example.org/chapter?a=2&b=1%20p#top\ntext 資料\nend-link\ntext-link point-x\ntext Code\nend-link\nparagraph\nref-text B.2\nanchor texpoint point-x\nheading \nauto-ref point-x";
        let (_, p) = Scene::flow(src, &[], 8).unwrap();
        assert_eq!(p.len(), 2);
        assert_eq!(p[0].byte_len(), "資料Code".len());
        assert_eq!(p[1].byte_len(), "B.2".len());
        for invalid in [
            "web-url https://example.org\nparagraph\nend-link",
            "paragraph\nweb-url file:///paper.pdf\ntext A\nend-link",
            "paragraph\nweb-url https://user@example.org\ntext A\nend-link",
            "paragraph\nweb-url javascript:open()\ntext plain\nend-link",
            "paragraph\nweb-url https://example.org\ntext plain",
            "paragraph\nweb-url https://example.org\nparagraph\ntext A\nend-link",
            "paragraph\ntext-link point-no-such-label\ntext A\nend-link",
            "paragraph\nweb-url https://example.org\nweb-url https://example.org\ntext X\nend-link\nend-link",
        ] {
            assert!(Scene::flow(invalid, &[], 8).is_err(), "{invalid}");
        }
    }

    #[test]
    fn a_radical_rule_keeps_its_bottom_on_the_sign_even_for_odd_thickness() {
        let scene = Scene::parse(
            "stroke 833 0 45 bottom\nstroke 833 0 45\npair 0 0 -700 1 0 -700\nput 2 0 0",
            &[],
            2,
        )
        .unwrap();
        let mut ys = vec![];
        scene.visit(|_, y, mark, _| {
            assert!(matches!(mark, Mark::Stroke(833, 0, 45)));
            ys.push(y);
        });
        assert_eq!(ys, [-722.5, -700.]);
    }

    #[test]
    fn shared_offsets_and_order() {
        let s = Scene::parse(
            "stroke 10 0 1\npair 0 1 -2 0 3 4\npair 1 10 10 1 20 20\nput 2 100 100",
            &[],
            4,
        )
        .unwrap();
        let mut at = vec![];
        s.visit(|x, y, _, _| at.push((x, y)));
        assert_eq!(at, [(111., 108.), (113., 114.), (121., 118.), (123., 124.)]);
        assert_eq!((s.node_count(), s.leaves), (3, 4));
    }
    #[test]
    fn translated_subtree_keeps_the_leaf_budget() {
        let input = "stroke 10 0 1\npair 0 0 0 0 1 2\nshift 1 -1 5\nput 2 0 0";
        assert!(Scene::parse(input, &[], 1).is_err());
        let s = Scene::parse(input, &[], 2).unwrap();
        let mut at = vec![];
        s.visit(|x, y, _, _| at.push((x, y)));
        assert_eq!(at, [(-1., 5.), (0., 7.)]);
    }

    struct TestGlyph;

    impl Slots for TestGlyph {
        fn measured(&self, face: usize, slot: usize) -> bool {
            face == 0 && slot == 1
        }
        fn glyph_count(&self, _: usize) -> Option<usize> {
            None
        }
    }

    #[test]
    fn horizontal_braces_keep_one_character_and_reject_unknown_designs() {
        for args in ["1799 3 0", "1800 0 1", "2000 -1 0", "2000 4 0", "2000 3 2"] {
            assert!(
                Scene::default()
                    .push(&format!("brace 0 1 1000 {args}"), &TestGlyph, 1)
                    .is_err()
            );
        }
        for (side, symbol) in [(0, '⏟'), (1, '⏞')] {
            let mut scene = Scene::default();
            scene
                .push(&format!("brace 0 1 1000 6400 3 {side}"), &TestGlyph, 1)
                .unwrap();
            scene.push("put 0 0 0", &TestGlyph, 1).unwrap();
            assert_eq!(scene.leaves, 1);
            scene.visit(|_, _, mark, _| {
                let Mark::Glyph(0, 1, em, Cluster::Brace(b)) = mark else {
                    panic!()
                };
                assert_eq!(b.symbol(), symbol);
                let path = b.path(em, [10, 20, 30]);
                assert_eq!(path.fill, Some([10, 20, 30]));
                // 0.45 em tips on each end of each half. The two rules
                // are 0.12 em high regardless of the full span.
                let mut edges = path
                    .segments
                    .iter()
                    .filter_map(|segment| {
                        if let super::super::panels::drawing::Segment::Line(point) = segment {
                            (point[0] != f64::from(b.width) / 2.).then_some(*point)
                        } else {
                            None
                        }
                    })
                    .collect::<Vec<_>>();
                edges.sort_by(|a, b| a[0].total_cmp(&b[0]));
                assert_eq!(edges.len(), 4);
                assert_eq!(edges[0][1], if side == 1 { 60. } else { -60. });
                for (edge, x) in edges.iter().zip([450., 2750., 3650., 5950.]) {
                    assert_eq!(edge[0], x);
                    assert_eq!(edge[1].abs(), 60.);
                }
            });
        }
    }

    #[test]
    fn an_extensible_bar_charges_each_stem_and_preserves_one_character() {
        for args in [
            "1000 -1 0",
            "1000 44 -1",
            "2400 44 43",
            "-100 40 0",
            "2400 0 0",
            "2400 43 1000",
        ] {
            assert!(
                Scene::default()
                    .push(&format!("bars 0 1 1000 {args}"), &TestGlyph, 2)
                    .is_err()
            );
        }
        for (step, symbol, count) in [(0, '|', 1), (222, '‖', 2)] {
            let mut scene = Scene::default();
            scene
                .push(&format!("bars 0 1 1000 3600 43 {step}"), &TestGlyph, count)
                .unwrap();
            scene.push("put 0 167 -250", &TestGlyph, count).unwrap();
            assert_eq!(scene.leaves, count);
            scene.visit(|x, y, m, _| {
                let Mark::Glyph(0, 1, 1000, cluster) = m else {
                    panic!()
                };
                assert_eq!(cluster.symbol('|'), symbol);
                assert_eq!(y, -250.);
                assert_eq!(
                    cluster.positions(x as f32, 1.).last(),
                    Some(167. + step as f32)
                );
            });
        }
    }

    #[test]
    fn ellipsis_keeps_one_character_but_charges_three_glyphs() {
        for (op, symbol) in [("ldots", '…'), ("cdots", '⋯')] {
            let mut scene = Scene::default();
            for args in [
                "1 1 1000 445",
                "0 1 0 445",
                "0 1 1000 -1",
                "0 1 1000 0",
                "0 1 1000 65536",
            ] {
                assert!(scene.push(&format!("{op} {args}"), &TestGlyph, 3).is_err());
            }
            scene
                .push(&format!("{op} 0 1 700 237"), &TestGlyph, 3)
                .unwrap();
            scene.push("put 0 5 10", &TestGlyph, 3).unwrap();
            assert_eq!(scene.leaves, 3);
            let mut text = String::new();
            scene.visit(|x, _, mark, _| {
                let Mark::Glyph(0, 1, 700, cluster) = mark else {
                    panic!()
                };
                text.push(cluster.symbol('.'));
                assert_eq!(
                    cluster.positions(x as f32, 0.5).collect::<Vec<_>>(),
                    [5., 123.5, 242.]
                );
            });
            assert_eq!(text, symbol.to_string());
            assert_eq!(
                scene.push("put 0 5 10", &TestGlyph, 5),
                Err("too many visible marks")
            );
        }
    }

    #[test]
    fn a_vertical_recipe_charges_the_larger_drawing_and_keeps_the_fallback() {
        for tail in [
            "1 0 1 1000 3 7 875 2350",
            "0 0 1 1000 3 65535 875 2350",
            "0 0 1 1000 4 7 875 2350",
            "0 0 2 1000 3 7 875 2350",
            "0 0 1 0 3 7 875 2350",
            "0 0 1 1000 3 7 875 -1",
        ] {
            let mut scene = Scene::default();
            scene.push("blank", &TestGlyph, 100).unwrap();
            assert!(
                scene
                    .push(&format!("vstack {tail}"), &TestGlyph, 100)
                    .is_err()
            );
        }
        let mut scene = Scene::default();
        scene.push("glyph 0 1", &TestGlyph, 14).unwrap();
        scene
            .push("vstack 0 0 1 1000 3 7 875 2350", &TestGlyph, 14)
            .unwrap();
        scene.push("put 1 10 20", &TestGlyph, 14).unwrap();
        scene.resolve_stacks(&[]);
        let mut positions = Vec::new();
        scene.visit(|x, y, mark, _| {
            assert!(matches!(mark, Mark::Glyph(0, 1, 1000, Cluster::Single)));
            positions.push((x, y));
        });
        assert_eq!(positions, [(10., 20.)]);
        assert_eq!(
            scene.push("put 1 10 20", &TestGlyph, 14),
            Err("too many visible marks")
        );
    }

    #[test]
    fn amsb_wide_accents_have_their_own_bounded_directory() {
        for tail in ["0 0 0", "5 -730 50", "11 20 -400"] {
            let mut scene = Scene::default();
            scene
                .push(&format!("sized 0 1 700 amsb {tail}"), &TestGlyph, 1)
                .unwrap();
        }
        for tail in ["12 0 0", "-1 0 0", "0 4", "5 0 -2801", "11 2801 0"] {
            let mut scene = Scene::default();
            assert!(
                scene
                    .push(&format!("sized 0 1 700 amsb {tail}"), &TestGlyph, 1)
                    .is_err()
            );
        }
    }

    #[test]
    fn a_cmex_variant_keeps_the_math_origin_without_the_companion() {
        for tail in ["512 0 0", "-1 0 0", "90 1", "90 0 4001", "90 -4001 0"] {
            let mut scene = Scene::default();
            assert!(
                scene
                    .push(&format!("sized 0 1 1000 cmex {tail}"), &TestGlyph, 1)
                    .is_err()
            );
        }
        let mut scene = Scene::default();
        scene
            .push("sized 0 1 1000 cmex 90 -33 -1024", &TestGlyph, 1)
            .unwrap();
        scene.push("put 0 5 10", &TestGlyph, 1).unwrap();
        assert_eq!(scene.leaves, 1);
        scene.visit(|x, y, mark, _| {
            let Mark::Glyph(f, i, size, cluster) = mark else {
                panic!()
            };
            let (cluster, glyph, pos) =
                cluster.resolve(None, f, i, size, 0.01, [x as f32, y as f32]);
            assert_eq!(glyph, None);
            assert_eq!(pos, [5., 10.]);
            assert_eq!(cluster.symbol('∫'), '∫');
        });
    }

    #[test]
    fn fallback_glyph_joins_the_rule_at_script_scale() {
        for value in ["", "701", "-701", "10 20"] {
            let mut scene = Scene::default();
            assert!(
                scene
                    .push(&format!("sized 0 1 700 fallback {value}"), &TestGlyph, 1)
                    .is_err()
            );
        }
        let mut scene = Scene::default();
        scene
            .push("sized 0 1 700 fallback 74", &TestGlyph, 1)
            .unwrap();
        scene.push("put 0 5 10", &TestGlyph, 1).unwrap();
        assert_eq!(scene.leaves, 1);
        scene.visit(|x, _, mark, _| {
            let Mark::Glyph(f, i, size, cluster) = mark else {
                panic!()
            };
            let (cluster, glyph, _) = cluster.resolve(None, f, i, size, 0.5, [0., 0.]);
            assert_eq!(glyph, None);
            assert_eq!(cluster.symbol('√'), '√');
            assert_eq!(cluster.positions(x as f32, 0.5).collect::<Vec<_>>(), [42.]);
        });
    }

    #[test]
    fn check_glyph_scale_before_drawing() {
        for size in [0, -1, 65536] {
            let input = format!("sized 0 0 {size}\nput 0 0 0");
            assert!(
                matches!(Scene::parse(&input,&[],1),Err(e) if e.ends_with("invalid glyph size"))
            );
        }
    }

    #[test]
    fn a_painted_branch_preserves_geometry_and_never_tints_its_sibling() {
        let scene = Scene::parse(
            "stroke 3 0 1\npaint 0 19 71 63\npair 1 2 4 0 8 6\nput 2 0 0",
            &[],
            4,
        )
        .unwrap();
        let mut seen = vec![];
        scene.visit(|x, y, _, color| seen.push((x, y, color)));
        assert_eq!(seen, vec![(2., 4., Some([19, 71, 63])), (8., 6., None)]);
        for bad in ["paint 1 0 0 0", "paint 0 0 0 -1", "paint 0 0 256 0"] {
            assert!(Scene::parse(&format!("stroke 3 0 1\n{bad}\nput 1 0 0"), &[], 4).is_err());
        }
    }

    #[test]
    fn reject_invalid_references_and_expansion_before_visiting() {
        for bad in [
            "glyph 0 0",
            "pair 0 0 0 0 0 0",
            "put 0 0 0",
            "stroke 1 0 0",
            "stroke 1 0 1 extra",
            "stroke 1 1 2 bottom",
            "stroke -1 0 1 bottom",
            "stroke 1 0 1 bottom extra",
        ] {
            assert!(Scene::parse(&format!("{bad}\nput 0 0 0"), &[], 4).is_err());
        }
        let mut s = String::from("stroke 1 0 1\n");
        for i in 0..80 {
            s.push_str(&format!("pair {i} 0 0 {i} 0 0\n"));
        }
        s.push_str("put 80 0 0");
        assert!(matches!(Scene::parse(&s,&[],1_000_000),Err(e) if e.contains("too many")));
    }
}

// The same eight decimal fields are written by highlight in the standard
// library. Only their numeric values cross into HTML or LaTeX.
pub(super) struct Highlight {
    pub pad: u32,
    pub ink: [u8; 3],
    pub fill: [u8; 3],
    pub heavy: bool,
}
impl Highlight {
    pub fn parse(raw: &str) -> Option<Self> {
        if !raw.bytes().all(|b| b == b' ' || b.is_ascii_digit()) {
            return None;
        }
        let mut fields = raw.split(' ');
        let pad = fields.next()?.parse().ok()?;
        let mut rgb = || {
            Some([
                fields.next()?.parse().ok()?,
                fields.next()?.parse().ok()?,
                fields.next()?.parse().ok()?,
            ])
        };
        let ink = rgb()?;
        let fill = rgb()?;
        let heavy = match fields.next()? {
            "1" => true,
            "0" => false,
            _ => return None,
        };
        fields.next().is_none().then_some(Self {
            pad,
            ink,
            fill,
            heavy,
        })
    }
}
