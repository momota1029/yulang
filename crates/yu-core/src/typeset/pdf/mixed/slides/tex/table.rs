//! A Beamer tabular is a single vertically centred box. Each cell remains
//! an ordinary, independently shaped paragraph with its own source mapping.
//! Resolve absolute and percentage widths first, then natural l/c/r widths,
//! and finally divide the remaining line measure among tabularx X columns.
use super::super::super::{
    Alignment, Book, Paragraph, SlideCell, SlideLayer, SlideTable,
    japanese::table::{self, Col, Rule, Spec},
};
use super::super::Panel;

#[derive(Clone, PartialEq)]
pub(in super::super::super) struct Cell {
    pub(super) id: usize,
    pub(super) row: usize,
    pub(super) index: usize,
    pub(super) before: Rule,
    pub(super) after: Rule,
    pub(super) gap: i64,
    pub(super) space_after: f32,
    pub(super) spec: Spec,
    columns: Vec<Col>,
    span: usize,
    side: Option<Alignment>,
    pub(super) stack: bool,
    measure: f32,
    margin: i32,
    pub(super) left: f32,
    pub(super) width: f32,
    pub(super) rules: Vec<SlideLayer>,
    table: Option<Box<SlideTable>>,
}

impl Cell {
    pub(super) fn read(text: &str, measure: u32, margin: i32) -> Result<Self, String> {
        let mut parts = text.splitn(6, ' ');
        let mut integer = || {
            parts
                .next()
                .and_then(|s| s.parse::<usize>().ok())
                .ok_or("invalid table cell")
        };
        let id = integer()?;
        let row = integer()?;
        let mut position = parts.next().ok_or("missing column")?.split(':');
        let index = position
            .next()
            .and_then(|s| s.parse::<usize>().ok())
            .ok_or("invalid column")?;
        let span = position
            .next()
            .unwrap_or("1")
            .parse::<usize>()
            .map_err(|_| "invalid column count")?;
        let side = match position.next().unwrap_or("auto") {
            "left" => Some(Alignment::Left),
            "right" => Some(Alignment::Right),
            "center" => Some(Alignment::Center),
            "auto" if span == 1 => None,
            "auto" => Some(Alignment::Center),
            _ => return Err("invalid cell alignment".into()),
        };
        let stack = match position.next() {
            None => false,
            Some("stack") if position.next().is_none() => true,
            _ => return Err("unexpected table cell setting".into()),
        };
        let before = Rule::read(parts.next().ok_or("missing row style")?)?;
        let after = parts.next().ok_or("missing row style")?;
        let (after, gap, space_after) = Rule::spacing(after)?;
        let gap = (gap * 1000.).round() as i64;
        let measure = measure as f32 / 1000.;
        let (spec, cols) = table::slide(measure, parts.next().ok_or("missing columns")?)?;
        if span == 0 || span > cols.len().saturating_sub(index) {
            return Err("too many cells in slide table row".into());
        }
        if row == 0 || id == 0 {
            return Err("a table cell needs a row".into());
        }
        Ok(Self {
            id,
            row,
            index,
            before,
            after,
            gap,
            space_after,
            spec,
            columns: cols,
            span,
            side,
            stack,
            measure,
            margin,
            left: 0.,
            width: 0.,
            rules: vec![],
            table: None,
        })
    }
    pub(super) fn alignment(&self) -> Alignment {
        // l/c/r align the natural width as an unbroken box within the
        // widest cell, not the paragraph within the whole slide.
        if self.natural() {
            Alignment::Left
        } else {
            self.side.unwrap_or(self.columns[self.index].align)
        }
    }
    pub(in super::super::super) fn natural(&self) -> bool {
        let col = self.columns[self.index];
        self.stack || self.span > 1 || (col.width.is_none() && col.align != Alignment::Justify)
    }
}

pub(super) fn record(ps: &mut [Paragraph], em: f32, leading: f32) {
    let cells = ps
        .iter()
        .map(|p| {
            let c = p.slide_cell.as_ref().unwrap();
            SlideCell {
                row: c.row,
                column: c.index,
                span: c.span,
                side: c.side,
                stack: c.stack,
                before: c.before,
                after: c.after,
                grid_strokes: c.rules.len(),
                gap: c.gap as f32 * 0.001,
                space_after: c.space_after,
            }
        })
        .collect();
    // The first baseline is still relative to the top. Frame glue, column
    // alignment and panel placement can move it before final line output.
    let ascent = ps[0].slide_format.unwrap().baseline as f32 * 0.001;
    let c = ps[0].slide_cell.as_mut().unwrap();
    c.table = Some(Box::new(SlideTable {
        x: c.left,
        y: -ascent,
        width: c.width,
        em,
        leading,
        spec: c.spec,
        columns: c.columns.clone(),
        cells,
    }));
}

impl Paragraph {
    pub(in super::super::super) fn slide_table(&self, baseline: f32) -> Option<Box<SlideTable>> {
        let mut table = self.slide_cell.as_ref()?.table.clone()?;
        table.y += baseline;
        Some(table)
    }

    pub(in super::super::super) fn slide_rules(&self) -> &[SlideLayer] {
        self.slide_cell.as_ref().map_or(&[], |c| &c.rules)
    }
}

fn layout(
    ps: &mut [Paragraph],
    book: &Book,
    widths: Option<&[f32]>,
    index: usize,
) -> Result<bool, &'static str> {
    let first = ps[0].slide_cell.as_ref().unwrap();
    let cols = first.columns.len();
    let spec = first.spec;
    let measure = first.measure;
    let mut sizes = [0f32; 24];
    let mut flex = 0;
    for (col, width) in first.columns.iter().zip(&mut sizes) {
        if let Some(w) = col.width {
            *width = w;
        } else if col.align == Alignment::Justify {
            flex += 1;
        }
    }
    // Explicit markers can group several consecutive paragraphs in a
    // single cell. Check each new boundary against the preceding span.
    let mut previous: Option<&Cell> = None;
    for (i, p) in ps.iter().enumerate() {
        let c = p.slide_cell.as_ref().unwrap();
        let valid = match previous {
            None => c.row == 1 && c.index == 0,
            Some(last) if last.row == c.row && last.index == c.index => {
                c.span == last.span && c.side == last.side && c.stack == last.stack
            }
            Some(last) if last.row == c.row => c.index == last.index + last.span,
            Some(last) => {
                last.index + last.span == cols
                    && c.row == last.row.saturating_add(1)
                    && c.index == 0
            }
        };
        if c.columns != first.columns || c.spec != spec || !valid {
            return Err("inconsistent slide table row");
        }
        previous = Some(c);
        let col = c.columns[c.index];
        if c.span == 1
            && col.width.is_none()
            && col.align != Alignment::Justify
            && let Some(w) = widths
        {
            sizes[c.index] = sizes[c.index].max(w[i]);
        }
    }
    if !previous.is_some_and(|last| last.index + last.span == cols) {
        return Err("missing cells in slide table");
    }
    let stroke = if spec.advance { spec.stroke } else { 0. };
    // A spanning cell in an all-natural table can widen the final column.
    // Fixed and X columns already have their own prescribed measure.
    if let Some(widths) = widths {
        for (p, &wanted) in ps.iter().zip(widths) {
            let c = p.slide_cell.as_ref().unwrap();
            let end = c.index + c.span;
            if c.span > 1
                && c.columns[c.index..end]
                    .iter()
                    .all(|col| col.width.is_none() && col.align != Alignment::Justify)
            {
                let current =
                    sizes[c.index..end].iter().sum::<f32>() + (c.span - 1) as f32 * spec.gap;
                sizes[end - 1] += (wanted - current).max(0.);
            }
        }
    }
    let fixed = spec.left
        + spec.right
        + (cols - 1) as f32 * spec.gap
        + spec.bars.count_ones() as f32 * stroke
        + sizes.iter().sum::<f32>();
    let spare = measure - fixed;
    let width = if flex > 0 { measure } else { fixed };
    let base = ps[0]
        .slide
        .as_ref()
        .and_then(|s| s.panel)
        .map_or(book.settings.margin_x as u32, |v| v.x);
    let fraction = first.margin as f32 / 1000.;
    let offset = if spec.centered {
        (measure - width).max(0.) / 2.
    } else {
        0.
    };
    let left = base as f32 + fraction + offset;
    let limit = (book.settings.width as u32).saturating_sub(base);
    if (flex > 0 && spare < flex as f32) || left + width > book.settings.width + 0.01 {
        return Ok(false);
    }
    let mut edges = [0f32; 24];
    let mut x = spec.left;
    for (i, col) in first.columns.iter().enumerate() {
        if col.width.is_none() && col.align == Alignment::Justify {
            sizes[i] = spare / flex as f32;
        }
        if spec.bars & (1 << i) != 0 {
            x += stroke;
        }
        edges[i] = x;
        x += sizes[i] + spec.gap;
    }
    // A shortstack first aligns its own lines to the widest one. The
    // column then aligns the complete box, with no negative inset if
    // that unbreakable box is wider than a paragraph column.
    let mut stacks = std::collections::BTreeMap::<_, f32>::new();
    if let Some(w) = widths {
        for (p, &span) in ps.iter().zip(w) {
            let c = p.slide_cell.as_ref().unwrap();
            if c.stack {
                let width = stacks.entry((c.row, c.index)).or_default();
                *width = width.max(span);
            }
        }
    }
    let mut previous = None;
    for (i, p) in ps.iter_mut().enumerate() {
        let c = p.slide_cell.as_mut().unwrap();
        let start = previous != Some((c.row, c.index));
        previous = Some((c.row, c.index));
        let x = edges[c.index];
        c.rules.clear();
        let mut bar = |at: f32| {
            let offset = if spec.advance { 0. } else { -spec.stroke * 0.5 };
            c.rules.push(SlideLayer {
                x: left + at + offset,
                y: 0.,
                width: spec.stroke,
                height: 0.,
                ink: [0; 3],
                radii: [0.; 2],
                transition: None,
            });
        };
        if start && c.index == 0 && spec.bars & (1 << cols) != 0 {
            bar(width - stroke);
        }
        if start && spec.bars & (1 << c.index) != 0 {
            bar(if c.index == 0 {
                0.
            } else {
                x - stroke - spec.gap * 0.5
            });
        }
        let natural = c.natural();
        let last = c.index + c.span - 1;
        let available = edges[last] + sizes[last] - x;
        let exact = if natural {
            widths.map_or(measure, |w| w[i].max(1.))
        } else {
            available
        };
        let align = |side, free| match side {
            Alignment::Center => free * 0.5,
            Alignment::Right => free,
            _ => 0.,
        };
        let column = c.columns[c.index].align;
        let shift = if let Some(&stack) = stacks.get(&(c.row, c.index)) {
            align(column, (available - stack).max(0.))
                + align(c.side.unwrap_or(Alignment::Center), stack - exact)
        } else {
            align(c.side.unwrap_or(column), available - exact)
        };
        if limit == 0 || !exact.is_finite() || exact < 1. {
            return Ok(false);
        }
        c.left = left;
        c.width = width;
        let format = p.slide_format.as_mut().unwrap();
        format.dx = ((fraction + offset + x + shift) * 1000.).round() as i32;
        // Natural columns stay unbroken when their width is measured again.
        let line = if natural { measure } else { exact };
        format.cell_width = Some((line * 1000.).round() as u32);
        p.slide.as_mut().unwrap().panel = Some(Panel {
            id: usize::MAX - (index + i),
            x: base,
            y: 0,
            width: (line.round() as u32).clamp(1, limit),
            height: book.settings.height as u32,
            wrap: false,
        });
    }
    Ok(true)
}

pub(super) fn arrange(
    ps: &mut [Paragraph],
    book: &Book,
    widths: Option<&[f32]>,
) -> Result<bool, &'static str> {
    let mut pos = 0;
    while pos < ps.len() {
        let Some(c) = ps[pos].slide_cell.as_ref() else {
            pos += 1;
            continue;
        };
        let id = c.id;
        let mut end = pos + 1;
        while end < ps.len() && ps[end].slide_cell.as_ref().is_some_and(|v| v.id == id) {
            end += 1;
        }
        if !layout(&mut ps[pos..end], book, widths.map(|w| &w[pos..end]), pos)? {
            return Ok(false);
        }
        pos = end;
    }
    Ok(true)
}
