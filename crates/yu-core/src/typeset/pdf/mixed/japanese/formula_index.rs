//! A line of a formula index is a centered, unbreakable group. Measure
//! its expression after shaping, so editing math, changing font or resizing
//! the page can move it to the next line without rewriting the source.
use super::super::runs::Shaped;
use super::{PageStyle, Paragraph, Row, parallel::Position, table::Placement};

#[derive(Clone, Copy, PartialEq)]
pub struct Columns {
    pub label: f32,
    pub column: f32,
    pub limit: f32,
}
impl Columns {
    pub fn read(text: &str) -> Result<Self, &'static str> {
        let mut fields = text.split_ascii_whitespace();
        let mut next = || {
            fields
                .next()
                .and_then(|s| s.parse::<f32>().ok())
                .filter(|v| (0.0..=1.0).contains(v))
                .ok_or("invalid formula index width")
        };
        let label = next()?;
        let column = next()?;
        let limit = next()?;
        if column < 0.05
            || label > column
            || (label > 0. && label < 0.05)
            || limit == 0.
            || column + limit > 1.
            || fields.next().is_some()
        {
            return Err("invalid formula index");
        }
        Ok(Self {
            label,
            column,
            limit,
        })
    }
}

#[derive(Clone, Copy, PartialEq)]
pub(super) enum Part {
    Name(Columns),
    Math,
    Locator,
}

fn available(js: &PageStyle, p: &Paragraph) -> f32 {
    p.composition
        .pane_width()
        .unwrap_or(if js.columns && !p.full_width {
            (js.width - js.gutter) / 2.
        } else {
            js.width
        })
}

pub(in super::super) fn prepare(
    js: &PageStyle,
    ps: &[Paragraph],
    rows: &mut [Row],
    shaped: &[Shaped],
    scale: f32,
) {
    let length = |r: &Row| {
        let g = &shaped[r.paragraph].glyphs;
        (g.position(r.glyphs.end) - g.position(r.glyphs.start)) as f32 * scale
    };
    let mut start = 0;
    while start < rows.len() {
        let a = start;
        let n = rows[a].paragraph;
        start += 1;
        let Some(Part::Name(style)) = ps[n].composition.entry else {
            continue;
        };
        while start < rows.len() && rows[start].paragraph == n {
            start += 1;
        }
        let mid = start;
        if rows.get(mid).is_none_or(|r| r.paragraph != n + 1)
            || rows.get(mid + 1).is_none_or(|r| r.paragraph != n + 2)
            || rows.get(mid + 2).is_some_and(|r| r.paragraph == n + 2)
            || ps[n + 1].composition.entry != Some(Part::Math)
            || ps[n + 2].composition.entry != Some(Part::Locator)
            || rows[a..mid + 2].iter().any(|r| r.table.is_some())
        {
            // Missing or incomplete fields in the editor remain ordinary lines.
            continue;
        }
        start += 2;
        let width = available(js, &ps[n]);
        let em = js.em * super::relative_size(ps[n].composition.size).0;
        let pitch = i64::from(ps[n].line_pitch.map_or(1, |v| v.get()));
        let step = |depth: u64, height: u64| {
            let extent = (depth + height) as i64;
            if extent > pitch { extent + 996 } else { pitch }
        };
        let name = &rows[a..mid];
        let label = name.iter().map(length).fold(0., f32::max);
        let formula = length(&rows[mid]);
        let last = width - length(&rows[mid + 1]);
        let column = style.column * width;
        let wide = formula > style.limit * width
            || column + formula > last + 0.01
            || label > column + 0.01;
        if label > last + 0.01 {
            continue;
        }
        // A parbox is centered on the math axis. A plain makebox
        // shares the baseline of its neighbors.
        let mut offsets = vec![0_i64; start - a];
        for i in 1..name.len() {
            offsets[i] = offsets[i - 1] + step(name[i - 1].down, name[i].up);
        }
        let bottom = offsets[name.len() - 1] + name.last().unwrap().down as i64;
        let mut y = if !wide && style.label > 0. {
            (bottom - name[0].up as i64) / 2 + (250. * em).round() as i64
        } else {
            offsets[name.len() - 1]
        };
        offsets[mid + 1 - a] = y;
        if wide {
            y += step(
                name.last().unwrap().down.max(rows[mid + 1].down),
                rows[mid].up,
            );
        }
        offsets[mid - a] = y;
        let mut top = 0;
        let mut bottom = 0;
        for (r, &offset) in rows[a..start].iter().zip(&offsets) {
            top = top.min(offset - r.up as i64);
            bottom = bottom.max(offset + r.down as i64);
        }
        let axis = (250. * em).round() as i64;
        let height = bottom - top;
        if height > (js.height * 1000.) as i64 {
            continue;
        }
        let rise = (height / 2 + axis).min(height);
        let origin = top + rise;
        let math_x = if wide {
            em.min((width - formula).max(0.))
        } else {
            column
        };
        rows[mid].inset = math_x / scale;
        rows[mid + 1].inset = last / scale;
        for (i, (r, offset)) in rows[a..start].iter_mut().zip(offsets).enumerate() {
            let mut place = Placement::graph(i > 0, 0);
            place.parallel = Some(Position {
                dx: 0.,
                dy: offset - origin,
                relative: offset,
                up: r.up,
                down: r.down,
                centered: false,
                rules: Vec::new(),
            });
            r.table = Some(Box::new(place));
            r.locked |= i > 0;
            r.up = rise as u64;
            r.down = (height - rise) as u64;
        }
    }
}
