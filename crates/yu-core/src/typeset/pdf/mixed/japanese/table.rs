//! Tabular cells are ordinary paragraphs. Shape fixed-width columns first,
//! measure natural columns from their actual glyphs, then align baselines.
//! No strings or formula outlines are copied into the rule decoration.
use super::super::{Page, runs::Shaped};
use super::{Alignment, BlockStyle, Error, PT, PanelMetrics, Paragraph, Role, Row};
use std::collections::BTreeMap;

#[derive(Clone, Copy, PartialEq)]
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
    /// Parse a bottom rule and optional extra row depth (mm). The
    /// compositor and both TeX exporters use the same unit conversion.
    pub fn after(value: &str) -> Result<(Self, f32), &'static str> {
        let (rule, extra) = value.split_once(':').unwrap_or((value, "0"));
        let gap = extra
            .parse::<f64>()
            .ok()
            .filter(|v| v.abs() <= 51.)
            .ok_or("invalid table row gap")?;
        Ok((Self::read(rule)?, (gap * 72. / 25.4) as f32))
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

#[derive(Clone, Copy, PartialEq)]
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
    pub stretch: f32,
}
#[derive(Clone, Copy, PartialEq)]
pub struct Col {
    pub width: Option<f32>,
    pub align: Alignment,
}

#[derive(Clone, Copy, PartialEq)]
pub(super) struct Cell {
    spec: Spec,
    row: usize,
    column: usize,
    col: Col,
    before: Rule,
    after: Rule,
    extra: f32,
}

struct RowSpec {
    start: usize,
    before: Rule,
    after: Rule,
    extra: f32,
    cells: Vec<usize>,
}

pub(super) struct Builder {
    spec: Spec,
    cols: Vec<Col>,
    rows: Vec<RowSpec>,
}

/// Widths, gaps and strokes are in PDF points after table scaling.
pub fn table(settings: &str) -> Result<(Spec, Vec<Col>), &'static str> {
    let b = Builder::read(0, settings)?;
    Ok((b.spec, b.cols))
}

/// Slide tables can share remaining space between X columns. A justified
/// column with no fixed width is measured after the natural columns.
pub(in super::super) fn slide(line: f32, settings: &str) -> Result<(Spec, Vec<Col>), &'static str> {
    let text = format!("{line} {PT} {settings}");
    let b = Builder::measured(0, &text, true)?;
    Ok((b.spec, b.cols))
}

impl Builder {
    pub fn read(start: usize, src: &str) -> Result<Self, &'static str> {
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
            let mut table = Self::measured(start, text, false)?;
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
            cols.push(Col { align, width });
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

    fn measured(start: usize, text: &str, flexible: bool) -> Result<Self, &'static str> {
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
            let (align, width) = match value.trim_matches('|') {
                "X" if flexible => (Alignment::Justify, None),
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
            cols.push(Col { align, width });
        }
        if fields.next().is_some() {
            return Err("unexpected table option");
        }
        let spec = Spec {
            start,
            size,
            centered,
            long: None,
            head: 0,
            bars,
            advance,
            left: bp(left * pt),
            gap: 2. * bp(padding * pt),
            right: bp(right * pt),
            stroke: bp(stroke * pt),
            scale: scale as f32,
            stretch: stretch as f32,
        };
        Ok(Self {
            spec,
            cols,
            rows: vec![],
        })
    }
    pub fn row(&mut self, index: usize, text: &str) -> Result<(), &'static str> {
        let (before, after) = text.split_once(' ').ok_or("invalid row")?;
        let (after, extra) = Rule::after(after)?;
        self.rows.push(RowSpec {
            start: index,
            before: Rule::read(before)?,
            after,
            extra: extra * self.spec.scale,
            cells: vec![],
        });
        Ok(())
    }
    pub fn cell(&mut self, index: usize) {
        if let Some(row) = self.rows.last_mut() {
            row.cells.push(index);
        }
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
                cells.extend(*start..stop);
            }
            cells.push(stop);
            if cells.len() != self.cols.len() + 1
                || cells[0] != *start
                || cells.windows(2).any(|p| p[0] >= p[1])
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
                cells,
                ..
            },
        ) in self.rows.into_iter().enumerate()
        {
            for (column, &col) in self.cols.iter().enumerate() {
                for index in cells[column]..cells[column + 1] {
                    let b = blocks.entry(index).or_default();
                    b.role = Role::Cell;
                    b.cell = Some(Cell {
                        spec: self.spec,
                        row,
                        column,
                        col,
                        before,
                        after,
                        extra,
                    });
                }
            }
        }
    }
}

impl Cell {
    pub fn apply(self, p: &mut Paragraph, b: &mut BlockStyle) {
        b.size = self.spec.size;
        b.parskip = 0.;
        p.block.indent = 0;
        p.block.align = if self.col.align == Alignment::Justify {
            Alignment::Justify
        } else {
            Alignment::Left
        };
    }
    pub(super) fn scale(self) -> f32 {
        self.spec.scale
    }
    pub fn width(self) -> Option<f32> {
        self.col.width
    }
}

#[derive(Clone, Default)]
pub(in super::super) struct Placement {
    pub parallel: Option<super::parallel::Position>,
    pub long: bool,
    pub repeat: Option<Header>,
    pub continuation: bool,
    pub first: bool,
    pub last: bool,
    pub offset: i64,
    pub turn: Option<(f32, f32, f32)>,
    pub diagram_scale: Option<f32>,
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
        let mut b = a;
        while b < rows.len() {
            let Some(c) = cell(&rows[b]).filter(|c| c.spec.start == spec.start) else {
                break;
            };
            if widths.len() <= c.column {
                widths.resize(c.column + 1, 0.);
            }
            widths[c.column] =
                widths[c.column].max(c.col.width.unwrap_or_else(|| length(&rows[b])));
            b += 1;
        }
        let advance = if spec.advance { spec.stroke } else { 0. };
        let offset = (advance - spec.stroke) / 2.;
        let width = spec.left
            + spec.right
            + widths.iter().sum::<f32>()
            + spec.gap * (widths.len() - 1) as f32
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
        if width > available + 0.1 {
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
        for (i, &w) in widths.iter().enumerate() {
            if spec.bars & (1 << i) != 0 {
                bars.push(x + offset);
                x += advance;
            }
            x += if i == 0 { spec.left } else { spec.gap / 2. };
            positions.push(x);
            x += w + if i + 1 == widths.len() {
                spec.right
            } else {
                spec.gap / 2.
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
            let mut up = 0;
            let mut down = 0;
            let mut prev = None;
            let mut offset = 0;
            let mut descent = 0;
            for (j, r) in rows[first_line..stop].iter_mut().enumerate() {
                let c = cell(r).unwrap();
                let w = widths[c.column];
                let slack = (w - length(r)).max(0.);
                let inset = positions[c.column]
                    + match c.col.align {
                        Alignment::Right => slack,
                        Alignment::Center => 0.5 * slack,
                        _ => 0.,
                    };
                r.inset = inset / scale;
                let pitch = u64::from(ps[r.paragraph].line_pitch.map_or(1, |v| v.get()));
                let strut = (pitch as f32 * spec.stretch).round() as u64;
                if prev != Some(c.column) {
                    up = up.max(r.up.max(strut * 7 / 10));
                    // A positive \\[length] extends the strut once. It
                    // does not add a skip to a taller multiline cell.
                    down = down.max(strut * 3 / 10 + mp(c.extra.max(0.)));
                    offset = 0;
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
                    offset: offset as i64,
                    ..Placement::default()
                }));
                if j > 0 || (spec.head > 0 && (1..=spec.head).contains(&first.row)) {
                    r.locked = true;
                }
            }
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
            placement.rules = [
                (-(up as f32) * 0.001 - b1 - h1, h1),
                (
                    down as f32 * 0.001 + a2,
                    if split_line { spec.stroke } else { h2 },
                ),
            ];
            if !bars.is_empty() && spec.stroke > 0. {
                placement.vertical = Some(Vertical {
                    positions: bars.clone(),
                    stroke: spec.stroke,
                    y: -(up as f32) * 0.001,
                    height: (up + down) as f32 * 0.001,
                });
            }
            let rise = up + mp(a1 + h1 + b1);
            let depth = (down + mp(a2 + h2 + b2)).saturating_sub(mp(-first.extra));
            for r in &mut rows[first_line..stop] {
                r.up = rise;
                r.down = depth;
            }
            height += rise + depth;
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
