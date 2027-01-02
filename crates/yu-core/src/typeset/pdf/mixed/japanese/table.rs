//! Tabular cells are ordinary paragraphs. Shape fixed-width columns first,
//! measure natural columns from their actual glyphs, then align baselines.
//! No strings or formula outlines are copied into the rule decoration.
use super::super::{Data, Geometry, Page, Shaper, book::Overfull, runs, runs::Shaped};
use super::{Alignment, BlockStyle, Error, PT, PanelMetrics, Paragraph, Role, Row};
use std::collections::BTreeMap;

#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Rule {
    None,
    Top,
    Middle,
    Bottom,
    Line,
}

impl Rule {
    pub fn read(name: &str) -> Result<Self, &'static str> {
        Ok(match name {
            "none" => Self::None,
            "top" => Self::Top,
            "mid" => Self::Middle,
            "bottom" => Self::Bottom,
            "line" => Self::Line,
            _ => return Err("unknown table rule"),
        })
    }
    /// Parse a bottom rule and optional extra row depth (mm).
    pub fn after(value: &str) -> Result<(Self, f32), &'static str> {
        let (rule, extra) = value.split_once(':').unwrap_or((value, "0"));
        let gap = extra
            .parse::<f64>()
            .ok()
            .filter(|v| v.abs() <= 51.)
            .ok_or("invalid table row gap")?;
        Ok((Self::read(rule)?, (gap * 72. / 25.4) as f32))
    }
    /// A booktabs skip starts below the deepest cell, independently
    /// of the extra strut depth used by a LaTeX row terminator.
    pub fn spacing(value: &str) -> Result<(Self, f32, f32), &'static str> {
        let Some((spec, space)) = value.rsplit_once(':').filter(|(s, _)| s.contains(':')) else {
            let (rule, gap) = Self::after(value)?;
            return Ok((rule, gap, 0.));
        };
        let (rule, gap) = Self::after(spec)?;
        let space = space
            .parse::<f64>()
            .ok()
            .filter(|v| (0. ..=51.).contains(v))
            .ok_or("invalid space after row")?;
        Ok((rule, gap, (space * 72. / 25.4) as f32))
    }
    fn dimensions(self, em: f32, line: f32) -> (f32, f32, f32) {
        self.with_ex(em, em * 0.43055, line)
    }
    pub(in super::super) fn with_ex(self, em: f32, ex: f32, line: f32) -> (f32, f32, f32) {
        match self {
            Self::None => (0., 0., 0.),
            Self::Top => (0., 0.08 * em, 0.65 * ex),
            Self::Middle => (0.4 * ex, 0.05 * em, 0.65 * ex),
            Self::Bottom => (0.4 * ex, 0.08 * em, 0.),
            Self::Line => (0., line, 0.),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Spec {
    start: usize,
    pub centered: bool,
    /// Explicit placement of a breakable longtable. Unmarked tables
    /// retain ordinary tabular placement and stay together if they fit.
    pub long: Option<char>,
    pub head: usize,
    pub size: u8,
    pub left: f32,
    pub gap: f32,
    pub right: f32,
    pub bars: u32,
    pub advance: bool,
    pub stroke: f32,
    pub scale: f32,
    /// Percentage of the live measure for a resized box. Zero keeps the
    /// natural dimensions (or the explicit scale of older documents).
    pub width: u8,
    /// Like tabular* with \extracolsep{\fill}. Stretch the intercolumn
    /// glue to this percentage of the measure, never the contents.
    pub spread: u8,
    pub stretch: f32,
}
impl Spec {
    fn gaps(self, start: usize, end: usize) -> f32 {
        // The first @{\extracolsep{...}} replaces the two half-pads
        // at that boundary. Later gaps keep their ordinary padding.
        let gaps = end - start - 1;
        let replaced = self.spread != 0 && start == 0 && gaps > 0;
        (gaps - usize::from(replaced)) as f32 * self.gap
    }
}
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Col {
    pub width: Option<f32>,
    pub align: Alignment,
    pub flexible: bool,
    pub size: Option<u8>,
    pub color: Option<[u8; 3]>,
}

impl Col {
    /// Read one 1-based preamble declaration. Both writers use the
    /// parsed numbers, including for TeX's >{...} argument.
    pub fn set_style(cols: &mut [Self], text: &str) -> Result<(), &'static str> {
        let bad = "invalid table column style";
        let mut args = text.split_ascii_whitespace();
        let col = args
            .next()
            .and_then(|n| n.parse::<usize>().ok())
            .and_then(|n| n.checked_sub(1))
            .and_then(|i| cols.get_mut(i))
            .ok_or("invalid table column")?;
        let size = match args.next().ok_or(bad)?.parse::<u8>().map_err(|_| bad)? {
            0 => None,
            n @ 5..=48 => Some(n),
            _ => return Err("invalid table column size"),
        };
        let color = match args.next().ok_or(bad)? {
            "-" => None,
            hex => {
                let rgb = hex
                    .strip_prefix('#')
                    .filter(|s| s.len() == 6 && s.bytes().all(|b| b.is_ascii_hexdigit()))
                    .ok_or("invalid table column color")?;
                let n = u32::from_str_radix(rgb, 16).map_err(|_| bad)?;
                Some([(n >> 16) as u8, (n >> 8) as u8, n as u8])
            }
        };
        if args.next().is_some() || size.is_none() && color.is_none() {
            return Err(bad);
        }
        if col.size.is_some() || col.color.is_some() {
            return Err("duplicate table column style");
        }
        col.size = size;
        col.color = color;
        Ok(())
    }
}

#[derive(Clone, Copy, PartialEq)]
pub(super) struct Cell {
    spec: Spec,
    row: usize,
    column: usize,
    span: usize,
    col: Col,
    strut: f32,
    vertical_ink: bool,
    pub(super) final_strut: bool,
    stack: Option<Alignment>,
    before: Rule,
    after: Rule,
    extra: f32,
    space_after: f32,
}

/// Per-cell positioning, shared by the native table and the TeX writer.
/// Aligning a paragraph does not turn it into a stack of fixed lines.
#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub enum CellLayout {
    #[default]
    Column,
    Ink([u8; 3]),
    Align(Alignment),
    Span(usize, Alignment),
    Stack(Alignment),
}

impl CellLayout {
    pub fn columns(self) -> usize {
        match self {
            Self::Span(count, _) => count,
            _ => 1,
        }
    }

    pub fn read(text: &str) -> Result<Self, &'static str> {
        if let Some(tail) = text.strip_prefix("ink ") {
            let mut fields = tail.split_ascii_whitespace();
            let mut rgb = [0; 3];
            for c in &mut rgb {
                *c = fields
                    .next()
                    .and_then(|s| s.parse().ok())
                    .ok_or("invalid table cell color")?;
            }
            if fields.next().is_some() {
                return Err("invalid table cell color");
            }
            return Ok(Self::Ink(rgb));
        }
        if let Some(tail) = text.strip_prefix("span ") {
            let (count, side) = tail.split_once(' ').ok_or("invalid table span")?;
            let count = count
                .parse()
                .ok()
                .filter(|n| (1..=24).contains(n))
                .ok_or("invalid table span")?;
            let side = match side {
                "left" => Alignment::Left,
                "center" => Alignment::Center,
                "right" => Alignment::Right,
                _ => return Err("invalid table span alignment"),
            };
            return Ok(Self::Span(count, side));
        }
        Ok(match text {
            "" => Self::Column,
            "stack left" => Self::Stack(Alignment::Left),
            "stack center" => Self::Stack(Alignment::Center),
            "stack right" => Self::Stack(Alignment::Right),
            "align left" => Self::Align(Alignment::Left),
            "align center" => Self::Align(Alignment::Center),
            "align right" => Self::Align(Alignment::Right),
            _ if text.starts_with("align ") => return Err("invalid table cell alignment"),
            _ => return Err("invalid shortstack alignment"),
        })
    }
}

struct RowSpec {
    start: usize,
    before: Rule,
    after: Rule,
    extra: f32,
    space_after: f32,
    cells: Vec<(usize, CellLayout)>,
}

pub(super) struct Builder {
    spec: Spec,
    cols: Vec<Col>,
    rows: Vec<RowSpec>,
}

/// Widths, gaps and strokes are in PDF points after table scaling.
pub fn table(settings: &str) -> Result<(Spec, Vec<Col>), &'static str> {
    let b = Builder::read(0, settings, None)?;
    Ok((b.spec, b.cols))
}

/// Match amsart's sliding @typesizes table. Size names in a table are
/// relative to the class option, just as in the surrounding article.
pub fn ams_dimensions(base: u8, size: u8) -> (f32, f32) {
    let offset = match size {
        5..=10 => i16::from(size) - 10,
        12 => 1,
        14 => 2,
        17 => 3,
        20 => 4,
        22 => 5,
        n => return (f32::from(n) * PT, (f32::from(n) + 2.) * PT),
    };
    let (em, pitch) = match i16::from(base) + offset {
        ..=5 => (5., 6.),
        6 => (6., 7.),
        7 => (7., 8.),
        8 => (8., 10.),
        9 => (9., 11.),
        10 => (10., 12.),
        11 => (10.95, 13.),
        12 => (12., 14.),
        13 => (14.4, 17.),
        14 => (17.28, 20.),
        15 => (20.74, 24.),
        _ => (24.88, 30.),
    };
    (em * PT, pitch * PT)
}

/// Slide tables can share remaining space between X columns. A justified
/// column with no fixed width is measured after the natural columns.
pub(in super::super) fn slide(line: f32, settings: &str) -> Result<(Spec, Vec<Col>), &'static str> {
    let text = format!("{line} {PT} {settings}");
    let b = Builder::measured(0, &text, true, None)?;
    Ok((b.spec, b.cols))
}

impl Builder {
    pub fn read(start: usize, src: &str, class_pt: Option<f32>) -> Result<Self, &'static str> {
        let (src, long, head) = match src.trim_end().rsplit_once(" long-") {
            Some((s, option)) => {
                let (pos, head) = match option.split_once(':') {
                    Some((pos, h)) => (
                        pos,
                        h.parse::<usize>()
                            .ok()
                            .filter(|n| (1..=64).contains(n))
                            .ok_or("invalid table header")?,
                    ),
                    None => (option, 0),
                };
                let align = match pos {
                    "l" => 'l',
                    "c" => 'c',
                    "r" => 'r',
                    _ => return Err("invalid longtable position"),
                };
                (s, Some(align), head)
            }
            _ => (src, None, 0),
        };
        // New documents carry the original dimensions. The class resolves
        // its line width and point scale at layout time, so a 30% column
        // follows changes to the paper or margins.
        if let Some(text) = src.strip_prefix("measured ") {
            let mut table = Self::measured(start, text, false, class_pt)?;
            if long.is_some() && (table.spec.width != 0 || table.spec.spread != 0) {
                return Err("a longtable cannot be resized or spread as a single box");
            }
            table.spec.long = long;
            table.spec.head = head;
            return Ok(table);
        }
        let mut fields = src.split_ascii_whitespace();
        let mut take = |limit| {
            fields
                .next()
                .and_then(|s| s.parse::<u32>().ok())
                .filter(|&n| n <= limit)
                .ok_or("invalid table setting")
        };
        let size = take(48)? as u8;
        if size < 5 {
            return Err("invalid table font size");
        }
        let mut spec = Spec {
            start,
            size,
            long,
            head,
            centered: take(1)? == 1,
            left: take(144000)? as f32 / 1000.,
            gap: take(144000)? as f32 / 1000.,
            right: take(144000)? as f32 / 1000.,
            bars: 0,
            advance: false,
            stroke: 0.4 * PT,
            scale: 1.,
            width: 0,
            spread: 0,
            stretch: 1.,
        };
        let mut cols = vec![];
        for s in fields.next().ok_or("missing columns")?.split(',') {
            if cols.len() >= 24 {
                return Err("too many columns");
            }
            let (align, width) = match s {
                "l" => (Alignment::Left, None),
                "c" => (Alignment::Center, None),
                "r" => (Alignment::Right, None),
                _ => {
                    let pt = s
                        .strip_prefix('p')
                        .and_then(|v| v.parse::<u32>().ok())
                        .filter(|n| (1000..=4_000_000).contains(n))
                        .ok_or("invalid column width")?;
                    (Alignment::Justify, Some(pt as f32 / 1000.))
                }
            };
            cols.push(Col {
                align,
                width,
                flexible: false,
                size: None,
                color: None,
            });
        }
        if let Some(tag) = fields.next() {
            spec.advance = match tag {
                "grid" => true,
                "overlap" => false,
                _ => return Err("unexpected table option"),
            };
            let mut value = |lo, hi| {
                fields
                    .next()
                    .and_then(|s| s.parse::<u32>().ok())
                    .filter(|n| (lo..=hi).contains(n))
                    .ok_or("invalid table grid")
            };
            spec.bars = value(0, (1 << (cols.len() + 1)) - 1)?;
            spec.stroke = value(0, 72000)? as f32 / 1000.;
            spec.scale = value(200000, 4_000_000)? as f32 / 1_000_000.;
            spec.stretch = value(200, 8000)? as f32 / 1000.;
            if fields.next().is_some() {
                return Err("unexpected table option");
            }
            spec.left *= spec.scale;
            spec.gap *= spec.scale;
            spec.right *= spec.scale;
            spec.stroke *= spec.scale;
            for col in &mut cols {
                if let Some(w) = col.width.as_mut() {
                    *w *= spec.scale;
                    if *w < 1. {
                        return Err("scaled column is too narrow");
                    }
                }
            }
        }
        Ok(Self {
            spec,
            cols,
            rows: vec![],
        })
    }

    fn measured(
        start: usize,
        text: &str,
        slide: bool,
        class_pt: Option<f32>,
    ) -> Result<Self, &'static str> {
        let mut fields = text.split_ascii_whitespace();
        let mut length = |low, high| {
            fields
                .next()
                .and_then(|s| s.parse::<f64>().ok())
                .filter(|v| (low..=high).contains(v))
                .ok_or("invalid table dimension")
        };
        let line = length(1., 10000.)?;
        let pt = length(0.05, 10.)?;
        let size = length(5., 48.)? as u8;
        let centered = length(0., 1.)? == 1.;
        let left = length(0., 144.)?;
        let padding = length(0., 72.)?;
        let right = length(0., 144.)?;
        let stroke = length(0., 72.)?;
        let scale = length(0.2, 4.)?;
        let stretch = length(0.2, 8.)?;
        let advance = match fields.next() {
            Some("grid") => true,
            Some("overlap") => false,
            _ => return Err("invalid table grid"),
        };
        let mut bars = 0;
        let mut cols = Vec::new();
        let bp = |n: f64| ((n * 1000.).round() / 1000.) as f32 * scale as f32;
        for value in fields.next().ok_or("missing columns")?.split(',') {
            if cols.len() == 24 {
                return Err("too many columns");
            }
            if value.starts_with('|') {
                bars |= 1 << cols.len();
            }
            if value.ends_with('|') {
                bars |= 1 << (cols.len() + 1);
            }
            let token = value.trim_matches('|');
            let flexible = matches!(token, "X" | "l:X" | "r:X" | "c:X");
            let (align, width) = match token {
                "X" => (Alignment::Justify, None),
                "l:X" if !slide => (Alignment::Left, None),
                "r:X" if !slide => (Alignment::Right, None),
                "c:X" if !slide => (Alignment::Center, None),
                "l" => (Alignment::Left, None),
                "c" => (Alignment::Center, None),
                "r" => (Alignment::Right, None),
                value => {
                    // A paragraph column may carry the alignment
                    // of an array modifier, e.g. r:24mm. It still wraps.
                    let (value, align) = match value.split_once(':') {
                        Some(("r", w)) => (w, Alignment::Right),
                        Some(("c", w)) => (w, Alignment::Center),
                        Some(("l", w)) => (w, Alignment::Left),
                        _ => (value, Alignment::Justify),
                    };
                    let (number, factor) = [
                        ("%", line / 100.),
                        ("mm", 72. / 25.4),
                        ("pt", pt),
                        ("bp", 1.),
                    ]
                    .into_iter()
                    .find_map(|(unit, factor)| value.strip_suffix(unit).map(|s| (s, factor)))
                    .ok_or("missing table width unit")?;
                    let width = number.parse::<f64>().map_err(|_| "invalid table width")? * factor;
                    if !(1.0..=4000.).contains(&width) || bp(width) < 1. {
                        return Err("invalid column width");
                    }
                    (align, Some(bp(width)))
                }
            };
            cols.push(Col {
                align,
                width,
                flexible,
                size: None,
                color: None,
            });
        }
        let (width, spread) = match fields.next() {
            None => (0, 0),
            Some(option) if !slide && scale == 1. && !cols.iter().any(|c| c.flexible) => {
                let (mode, percent) = option.split_once('-').ok_or("invalid table width")?;
                let percent = percent
                    .parse::<u8>()
                    .ok()
                    .filter(|p| (1..=100).contains(p) && fields.next().is_none())
                    .ok_or("invalid table width")?;
                match mode {
                    "width" => (percent, 0),
                    "spread" if cols.len() >= 2 => (0, percent),
                    _ => return Err("invalid table width"),
                }
            }
            Some(_) => return Err("unexpected table option"),
        };
        // jsclasses defines the default tabcolsep and arrayrulewidth
        // in jsc@mpt. In nomag mode an explicit column length such as
        // p{64pt} still uses the unscaled TeX point.
        let defaults = class_pt.map_or(pt, f64::from);
        let pad = |n| bp(n * if n == 6. { defaults } else { pt });
        let spec = Spec {
            start,
            size,
            centered,
            width,
            spread,
            long: None,
            head: 0,
            bars,
            advance,
            left: pad(left),
            gap: 2. * pad(padding),
            right: pad(right),
            stroke: bp(stroke * if stroke == 0.4 { defaults } else { pt }),
            scale: scale as f32,
            stretch: stretch as f32,
        };
        Ok(Self {
            spec,
            cols,
            rows: vec![],
        })
    }
    pub fn column_style(&mut self, text: &str) -> Result<(), &'static str> {
        if !self.rows.is_empty() {
            return Err("table column style must precede the first row");
        }
        Col::set_style(&mut self.cols, text)
    }
    pub fn row(&mut self, index: usize, text: &str) -> Result<(), &'static str> {
        let (before, after) = text.split_once(' ').ok_or("invalid row")?;
        let (after, extra, space_after) = Rule::spacing(after)?;
        self.rows.push(RowSpec {
            start: index,
            before: Rule::read(before)?,
            after,
            extra: extra * self.spec.scale,
            space_after: space_after * self.spec.scale,
            cells: vec![],
        });
        Ok(())
    }
    pub fn cell(&mut self, index: usize, text: &str) -> Result<(), &'static str> {
        let layout = CellLayout::read(text)?;
        if let Some(row) = self.rows.last_mut() {
            row.cells.push((index, layout));
        }
        Ok(())
    }
    pub fn finish(mut self, end: usize, blocks: &mut BTreeMap<usize, BlockStyle>) {
        // An unfinished row during interactive editing reverts to ordinary
        // paragraphs. Never reassign a subsequent cell to a missing one.
        if self.rows.is_empty() || self.rows[0].start != self.spec.start {
            return;
        }
        if end <= self.spec.start
            || blocks
                .range(self.spec.start..end)
                .any(|(_, b)| b.role != Role::Body)
        {
            return;
        }
        // A multiline cell declares its first paragraph explicitly.
        // Legacy rows still have one paragraph per column.
        let mut stop = end;
        for RowSpec { start, cells, .. } in self.rows.iter_mut().rev() {
            if *start >= stop {
                return;
            }
            if cells.is_empty() {
                if stop - *start != self.cols.len() {
                    return;
                }
                cells.extend((*start..stop).map(|i| (i, CellLayout::Column)));
            }
            let count = cells
                .iter()
                .map(|(_, layout)| layout.columns())
                .sum::<usize>();
            cells.push((stop, CellLayout::Column));
            if count != self.cols.len()
                || cells[0].0 != *start
                || cells.windows(2).any(|p| p[0].0 >= p[1].0)
            {
                return;
            }
            stop = *start;
        }
        for (
            row,
            RowSpec {
                before,
                after,
                extra,
                space_after,
                cells,
                ..
            },
        ) in self.rows.into_iter().enumerate()
        {
            let mut column = 0;
            for pair in cells.windows(2) {
                let (start, layout) = pair[0];
                let span = layout.columns();
                let mut col = self.cols[column];
                let stack = match layout {
                    CellLayout::Stack(side) => Some(side),
                    CellLayout::Span(_, side) => {
                        // As in \multicolumn, the replacement l/c/r
                        // template does not inherit a p or X paragraph.
                        col = Col {
                            align: side,
                            width: None,
                            flexible: false,
                            size: None,
                            color: None,
                        };
                        None
                    }
                    CellLayout::Align(side) if col.width.is_some() || col.flexible => {
                        col.align = side;
                        None
                    }
                    _ => None,
                };
                for index in start..pair[1].0 {
                    let b = blocks.entry(index).or_default();
                    b.role = Role::Cell;
                    b.cell = Some(Cell {
                        spec: self.spec,
                        row,
                        column,
                        span,
                        col,
                        strut: 0.,
                        final_strut: index + 1 == pair[1].0
                            && (col.width.is_some() || col.flexible),
                        vertical_ink: matches!(layout, CellLayout::Ink(_))
                            && (col.width.is_some() || col.flexible)
                            && col.color.is_none(),
                        stack,
                        before,
                        after,
                        extra,
                        space_after,
                    });
                }
                column += span;
            }
        }
    }
}

impl Cell {
    pub fn apply(self, p: &mut Paragraph, b: &mut BlockStyle, pitch: impl FnOnce(u8) -> f32) {
        // array.sty builds the strut before it selects a column's
        // smaller face. Wrapped lines use the local baseline skip.
        if self.col.size.is_some() {
            b.cell = Some(Self {
                strut: pitch(self.spec.size) * self.spec.scale,
                ..self
            });
        }
        b.size = self.col.size.unwrap_or(self.spec.size);
        if let Some(ink) = self.col.color {
            // Black is the implicit paragraph paint. Restore the column
            // colour after each local colour or hyperlink ends.
            if !p.colors.first().is_some_and(|&(i, _)| i == 0) {
                p.colors.insert(0, (0, ink));
            }
            for (_, c) in &mut p.colors {
                if *c == [0; 3] {
                    *c = ink;
                }
            }
        }
        b.parskip = 0.;
        p.block.indent = 0;
        p.block.align = if self.col.align == Alignment::Justify {
            Alignment::Justify
        } else {
            Alignment::Left
        };
    }
    pub(super) fn centered(self) -> bool {
        self.spec.centered
    }
    pub(super) fn scale(self) -> f32 {
        self.spec.scale
    }
    pub(super) fn caption_stretch(self) -> Option<f32> {
        self.spec.long.map(|_| self.spec.stretch)
    }
    pub fn width(self) -> Option<f32> {
        self.col.width
    }
    pub(super) fn natural(self) -> bool {
        self.col.width.is_none() && !self.col.flexible
    }
}

#[derive(Clone, Default)]
pub(in super::super) struct Placement {
    pub parallel: Option<super::parallel::Position>,
    pub long: bool,
    pub(super) trailing_depth: u64,
    pub(super) opening_height: u64,
    pub(super) empty_first_line: bool,
    pub repeat: Option<Header>,
    pub continuation: bool,
    pub first: bool,
    pub last: bool,
    pub offset: i64,
    pub turn: Option<(f32, f32, f32)>,
    pub diagram_scale: Option<f32>,
    /// Depth below the tikz-cd baseline, independent of the drawing origin.
    pub(super) matrix_depth: Option<u64>,
    pub label: Option<(u64, u64)>,
    pub paths: Option<std::sync::Arc<[super::super::DiagramPath]>>,
    pub(super) height: u64,
    width: f32,
    left: f32,
    pub rules: [(f32, f32); 2],
    vertical: Option<Vertical>,
}

#[derive(Clone, Copy)]
pub(in super::super) struct Header {
    pub first: usize,
    pub end: usize,
    pub height: u64,
}

#[derive(Clone)]
struct Vertical {
    positions: std::sync::Arc<[f32]>,
    stroke: f32,
    y: f32,
    height: f32,
}

impl Placement {
    pub(super) fn graph(continuation: bool, offset: i64) -> Self {
        Self {
            continuation,
            offset,
            ..Self::default()
        }
    }
    pub fn paint(&self, page: &mut dyn Page, origin: f32, y: f32) -> Result<(), Error> {
        if let Some(paths) = self.paths.as_deref() {
            for path in paths {
                page.diagram_path(krilla::geom::Point::from_xy(origin, y), path)?;
            }
        }
        if let Some(v) = &self.vertical {
            for &x in v.positions.iter() {
                page.rule(origin + x, y + v.y, v.stroke, v.height, [0; 3])?;
            }
        }
        if self.width > 0. {
            for (dy, h) in self.rules {
                if h > 0. {
                    page.rule(origin + self.left, y + dy, self.width, h, [0; 3])?;
                }
            }
        }
        Ok(())
    }
}

// The class has already selected the design faces. Scale their advances,
// the row strut and the frame together, preserving the selected faces.
fn resize(p: &mut Paragraph, factor: f32) {
    let c = p.composition.cell.as_mut().unwrap();
    c.spec.scale *= factor;
    c.spec.left *= factor;
    c.spec.right *= factor;
    c.spec.gap *= factor;
    c.spec.stroke *= factor;
    c.strut *= factor;
    c.extra *= factor;
    c.space_after *= factor;
    if let Some(w) = &mut c.col.width {
        *w *= factor;
    }
    for run in &mut p.runs {
        if let Some(size) = &mut run.size {
            *size *= factor;
        }
    }
    p.composition.quad *= factor;
    if let Some(skip) = &mut p.composition.lua_skip {
        *skip *= factor;
    }
    p.line_pitch = p
        .line_pitch
        .and_then(|v| std::num::NonZeroU32::new((v.get() as f32 * factor).round() as u32));
}

// A TeX tabular is an indivisible box. Keep the natural advances when
// it fits on the sheet, with the same outer clearance as a display.
pub(super) fn margin(policy: Overfull, room: f32) -> f32 {
    if policy == Overfull::Reflow { 0. } else { room }
}

// Ordinary entries fix the minimum width of each column. A spanning
// entry may use the gutters and the strokes it replaces. As in TeX's
// alignment pass, carry any deficit into the last covered column, in
// order of increasing right edge. Keep only one bound per interval.
#[derive(Default)]
struct Spans(BTreeMap<(usize, usize), f32>);

impl Spans {
    fn measure(&mut self, widths: &mut [f32], c: Cell, width: f32) {
        let slot = if c.span == 1 {
            &mut widths[c.column]
        } else {
            self.0.entry((c.column + c.span, c.column)).or_default()
        };
        *slot = slot.max(width);
    }

    fn fit(self, widths: &mut [f32], spec: Spec, flex: u32) {
        for ((end, start), min) in self.0 {
            // X columns have no width yet during the first pass. Apply
            // bounds involving them after the available space is shared.
            if flex & ((1 << end) - (1 << start)) != 0 {
                continue;
            }
            let mut taken = widths[start..end].iter().sum::<f32>() + spec.gaps(start, end);
            if spec.advance {
                taken += (spec.bars & inner_rules(start, end)).count_ones() as f32 * spec.stroke;
            }
            widths[end - 1] += (min - taken).max(0.);
        }
    }
}

// Table preambles contain at most 24 columns. Bit zero is the left edge.
fn inner_rules(start: usize, end: usize) -> u32 {
    (1 << end) - (1 << (start + 1))
}

// Measure each natural column once before wrapping X columns or fitting
// a resized table. A separate shaper keeps probes out of the editor cache.
pub(in super::super) fn fit_columns<'a, 'b: 'a>(
    ps: &[Paragraph],
    data: &[Data],
    geometry: impl Fn(usize) -> &'a Geometry<'b>,
    table_margin: f32,
    mut budget: usize,
) -> Result<Option<Vec<Paragraph>>, Error> {
    if !ps.iter().any(|p| p.composition.cell.is_some()) {
        return Ok(None);
    }
    let mut shapers = data
        .iter()
        .map(|d| Shaper::new(d.as_ref()))
        .collect::<Result<Vec<_>, _>>()?;
    let mut fitted = None;
    let mut rows = Vec::new();
    let mut i = 0;
    while i < ps.len() {
        let Some(first) = ps[i].composition.cell else {
            i += 1;
            continue;
        };
        let start = i;
        let spec = first.spec;
        let mut count = 0;
        let mut flex = 0_u32;
        while let Some(c) = ps
            .get(i)
            .and_then(|p| p.composition.cell)
            .filter(|c| c.spec.start == spec.start)
        {
            count = count.max(c.column + c.span);
            if c.col.flexible {
                flex |= 1 << c.column;
            }
            i += 1;
        }
        // tabular* is set at its natural font size, even when the
        // requested width leaves no space to stretch.
        if spec.spread != 0 {
            continue;
        }
        let g = geometry(start);
        let available = ps[start]
            .composition
            .pane_width()
            .unwrap_or(g.width.get() as f32 * g.scale);
        let mut widths = vec![0_f32; count];
        let mut spans = Spans::default();
        for (n, p) in ps.iter().enumerate().take(i).skip(start) {
            let c = p.composition.cell.unwrap();
            if c.col.flexible {
                continue;
            }
            if let Some(w) = c.col.width {
                spans.measure(&mut widths, c, w);
                continue;
            }
            rows.clear();
            let (shaped, _) = runs::prepare(p, n, &mut shapers, g, None, &mut budget, &mut rows)?;
            for r in &rows {
                let glyphs = &shaped.glyphs;
                let width = glyphs.position(r.glyphs.end) - glyphs.position(r.glyphs.start);
                spans.measure(&mut widths, c, width as f32 * g.scale);
            }
        }
        spans.fit(&mut widths, spec, flex);
        let bars = if spec.advance {
            spec.stroke * spec.bars.count_ones() as f32
        } else {
            0.
        };
        let fixed = widths.iter().sum::<f32>()
            + spec.left
            + spec.right
            + bars
            + (count - 1) as f32 * spec.gap;
        if spec.width != 0 || flex == 0 {
            if spec.width == 0 {
                let room = if ps[start].composition.pane_width().is_some() {
                    0.
                } else {
                    table_margin
                };
                let gaps = (count - 1) as f32 * spec.gap;
                // The placement pass can absorb a small excess by
                // narrowing gaps. Otherwise fit the whole box, including
                // rules and row struts, rather than stacking its cells.
                if fixed <= available + room.max(gaps * 0.5) + 0.01 {
                    continue;
                }
            }
            if fixed > 0. {
                let percent = if spec.width == 0 { 100 } else { spec.width };
                let factor = available * f32::from(percent) / (100. * fixed);
                if (0.05..=16.).contains(&factor) {
                    for p in &mut fitted.get_or_insert_with(|| ps.to_vec())[start..i] {
                        resize(p, factor);
                    }
                }
            }
            continue;
        }
        let share = (available - fixed) / flex.count_ones() as f32;
        if share >= 1. {
            for p in &mut fitted.get_or_insert_with(|| ps.to_vec())[start..i] {
                if let Some(c) = p.composition.cell.as_mut().filter(|c| c.col.flexible) {
                    c.col.width = Some(share);
                }
            }
        }
    }
    Ok(fitted)
}

fn mp(x: f32) -> u64 {
    (x * 1000.).round() as u64
}

pub(in super::super) fn prepare(
    js: &PanelMetrics,
    ps: &[Paragraph],
    rows: &mut [Row],
    shaped: &[Shaped],
    scale: f32,
) {
    let cell = |r: &Row| ps[r.paragraph].composition.cell;
    let length = |r: &Row| {
        let g = &shaped[r.paragraph].glyphs;
        (g.position(r.glyphs.end) - g.position(r.glyphs.start)) as f32 * scale
    };
    let mut a = 0;
    while a < rows.len() {
        let Some(first) = cell(&rows[a]) else {
            a += 1;
            continue;
        };
        let spec = first.spec;
        let mut widths: Vec<f32> = vec![];
        let mut spans = Spans::default();
        let mut b = a;
        while b < rows.len() {
            let Some(c) = cell(&rows[b]).filter(|c| c.spec.start == spec.start) else {
                break;
            };
            if widths.len() < c.column + c.span {
                widths.resize(c.column + c.span, 0.);
            }
            spans.measure(
                &mut widths,
                c,
                c.col.width.unwrap_or_else(|| length(&rows[b])),
            );
            b += 1;
        }
        spans.fit(&mut widths, spec, 0);
        let advance = if spec.advance { spec.stroke } else { 0. };
        let offset = (advance - spec.stroke) / 2.;
        let mut width = spec.left
            + spec.right
            + widths.iter().sum::<f32>()
            + spec.gaps(0, widths.len())
            + advance * spec.bars.count_ones() as f32;
        let p = &ps[rows[a].paragraph];
        let available = p
            .composition
            .pane_width()
            .unwrap_or(if js.columns && !p.full_width {
                (js.width - js.gutter) / 2.
            } else {
                js.width
            });
        // Slight differences in shaped advances can push an otherwise
        // valid table just past the measure. Use at most half of each
        // intercolumn gap, preserving the outer padding and all the ink.
        let room = if p.composition.pane_width().is_some() || spec.width != 0 {
            0.
        } else {
            js.table_margin
        };
        let mut gap = spec.gap;
        let mut extra = 0.;
        if spec.spread != 0 && widths.len() > 1 {
            let target = available * f32::from(spec.spread) / 100.;
            extra = (target - width).max(0.) / (widths.len() - 1) as f32;
            // An overfull alignment still has the specified rule length.
            width = target;
        } else if width > available + room && widths.len() > 1 {
            let cut = (width - available) / (widths.len() - 1) as f32;
            if cut <= gap * 0.5 {
                gap -= cut;
                width = available;
            }
        }
        if width > available + room + 0.1 {
            a = b;
            continue;
        }
        let slack = (available - width).max(0.);
        let left = match spec.long {
            Some('r') => slack,
            Some('c') => slack / 2.,
            None if spec.centered => slack / 2.,
            _ => 0.,
        };
        // \LT@makecaption centers on the table, not the text block.
        if spec.long.is_some() {
            for line in rows[..a]
                .iter_mut()
                .rev()
                .take_while(|line| ps[line.paragraph].composition.role == Role::LongCaption)
            {
                line.inset += (left - slack / 2.) / scale;
            }
        }
        let mut positions = vec![];
        let mut bars = vec![];
        let mut x = left;
        let half_gap = |i: usize| {
            let fixed = if spec.spread != 0 && i == 1 { 0. } else { gap };
            (fixed + extra) / 2.
        };
        for (i, &w) in widths.iter().enumerate() {
            if spec.bars & (1 << i) != 0 {
                bars.push(x + offset);
                x += advance;
            }
            x += if i == 0 { spec.left } else { half_gap(i) };
            positions.push(x);
            x += w + if i + 1 == widths.len() {
                spec.right
            } else {
                half_gap(i + 1)
            };
        }
        if spec.bars & (1 << widths.len()) != 0 {
            bars.push(x + offset);
        }
        let bars: std::sync::Arc<[f32]> = bars.into();
        let mut first_line = a;
        let mut height = 0;
        let mut repeat = None;
        while first_line < b {
            let first = cell(&rows[first_line]).unwrap();
            if !js.columns && spec.head > 0 && first.row == spec.head {
                repeat = Some(Header {
                    first: a,
                    end: first_line,
                    height,
                });
            }
            let mut stop = first_line + 1;
            while stop < b && cell(&rows[stop]).unwrap().row == first.row {
                stop += 1;
            }
            // A LaTeX shortstack uses a vbox, \baselineskip=-1pt and
            // \lineskip=3pt. Measure from the last line upwards, retaining
            // each line's own math extents. The guide and editor want all
            // positions relative to the first physical baseline in the row.
            let mut above = vec![0; stop - first_line];
            for j in (0..above.len() - 1).rev() {
                let pair = &rows[first_line + j..][..2];
                let c = cell(&pair[0]).unwrap();
                if c.stack.is_some() && c.column == cell(&pair[1]).unwrap().column {
                    above[j] = above[j + 1] + pair[0].down + mp(3. * PT * spec.scale) + pair[1].up;
                }
            }
            let mut origin = above[0] as i64;
            let mut up = 0;
            let mut down = 0;
            let mut prev = None;
            let mut offset = 0;
            let mut descent = 0;
            let mut covered = 0;
            for (j, r) in rows[first_line..stop].iter_mut().enumerate() {
                let c = cell(r).unwrap();
                let end = c.column + c.span;
                let w = if c.span == 1 {
                    widths[c.column]
                } else {
                    covered |= inner_rules(c.column, end);
                    positions[end - 1] + widths[end - 1] - positions[c.column]
                };
                let slack = (w - length(r)).max(0.);
                let inset = positions[c.column]
                    + match c.stack.unwrap_or(c.col.align) {
                        Alignment::Right => slack,
                        Alignment::Center => 0.5 * slack,
                        _ => 0.,
                    };
                r.inset = inset / scale;
                let pitch = u64::from(ps[r.paragraph].line_pitch.map_or(1, |v| v.get()));
                let normal = if c.strut > 0. { mp(c.strut) } else { pitch };
                let strut = (normal as f32 * spec.stretch).round() as u64;
                if c.stack.is_some() {
                    up = up.max((r.up + above[j]).max(strut * 7 / 10));
                    down = down.max(
                        (strut * 3 / 10 + mp(c.extra.max(0.))).max(r.down.saturating_sub(above[j])),
                    );
                    offset = 0;
                } else if prev != Some(c.column) {
                    let ascent = r.up.max(strut * 7 / 10);
                    if c.vertical_ink {
                        // The first item in the vtop is a colour special,
                        // so its reference point precedes the first line.
                        // The surrounding row still has its normal strut.
                        up = up.max(strut * 7 / 10);
                        offset = ascent;
                        if j == 0 {
                            origin = -(offset as i64);
                        }
                    } else {
                        up = up.max(ascent);
                        offset = 0;
                    }
                    // A positive \\[length] extends the strut once. It
                    // does not add a skip to a taller multiline cell.
                    down = down.max(strut * 3 / 10 + mp(c.extra.max(0.)));
                } else {
                    let extent = descent + r.up;
                    offset += if extent > pitch {
                        extent + mp(PT)
                    } else {
                        pitch
                    };
                }
                prev = Some(c.column);
                descent = r.down;
                down = down.max(offset + r.down.max(strut * 3 / 10));
                r.table = Some(Box::new(Placement {
                    continuation: j > 0,
                    long: spec.long.is_some(),
                    repeat,
                    first: first_line == a,
                    last: stop == b,
                    offset: offset as i64 + origin - above[j] as i64,
                    label: (j > 0).then_some((r.up, r.down)),
                    ..Placement::default()
                }));
                if j > 0 || (spec.head > 0 && (1..=spec.head).contains(&first.row)) {
                    r.locked = true;
                }
            }
            up = up.saturating_add_signed(-origin);
            down = down.saturating_add_signed(origin);
            let (a1, h1, b1) = first.before.dimensions(js.em * spec.scale, spec.stroke);
            let (a2, h2, b2) = first.after.dimensions(js.em * spec.scale, spec.stroke);
            // \LT@hline puts matching strokes on either side of a legal
            // page break with a negative skip equal to the stroke width.
            // They coincide on one page, and close both halves on a split.
            let split_line = spec.long.is_some()
                && first.after == Rule::None
                && stop < b
                && cell(&rows[stop]).is_some_and(|c| c.before == Rule::Line);
            let placement = rows[first_line].table.as_mut().unwrap();
            if first.before == Rule::Line
                && let Some(header) = &mut placement.repeat
            {
                header.height = header.height.saturating_sub(mp(h1));
            }
            placement.left = left;
            placement.width = width;
            // A center environment starts with list glue. When the
            // indivisible tabular does not fit, TeX can break there and
            // leave an empty line before the box. A float's \centering
            // declaration and a longtable do not start this list.
            placement.empty_first_line = first_line == a
                && spec.centered
                && spec.long.is_none()
                && width > available + 0.1
                && !p.composition.float_start;
            placement.rules = [
                (-(up as f32) * 0.001 - b1 - h1, h1),
                (
                    down as f32 * 0.001 + a2,
                    if split_line { spec.stroke } else { h2 },
                ),
            ];
            if !bars.is_empty() && spec.stroke > 0. {
                // The positions vector is dense even when the table has
                // only some vertical rules. Walk the actual set bits.
                let positions = if spec.bars & covered == 0 {
                    bars.clone()
                } else {
                    (0..=widths.len())
                        .filter(|i| spec.bars & (1 << i) != 0)
                        .zip(bars.iter().copied())
                        .filter_map(|(i, x)| (covered & (1 << i) == 0).then_some(x))
                        .collect()
                };
                placement.vertical = Some(Vertical {
                    positions,
                    stroke: spec.stroke,
                    y: -(up as f32) * 0.001,
                    height: (up + down) as f32 * 0.001,
                });
            }
            let rise = up + mp(a1 + h1 + b1);
            let depth =
                (down + mp(a2 + h2 + b2)).saturating_sub(mp(-first.extra)) + mp(first.space_after);
            for r in &mut rows[first_line..stop] {
                r.up = rise;
                r.down = depth;
                if spec.long.is_some()
                    && !split_line
                    && first.after == Rule::None
                    && first.space_after == 0.
                {
                    // At a row break TeX holds the last depth separately.
                    // A rule or a following vertical skip already consumed it.
                    r.table.as_mut().unwrap().trailing_depth = depth;
                }
            }
            height += rise + depth;
            if spec.long.is_some() && first.row == spec.head {
                rows[a].table.as_mut().unwrap().opening_height = height;
            }
            first_line = stop;
        }
        // A normal tabular is indivisible. Allow a long one to continue
        // only at row boundaries, keeping every column of a row together.
        if spec.long.is_none() && height <= mp(js.height) {
            rows[a].table.as_mut().unwrap().height = height;
            for r in &mut rows[a + 1..b] {
                r.locked = true;
            }
        }
        a = b;
    }
}
