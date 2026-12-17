//! A single unbreakable display. Shape each cell once, then compute shared
//! column starts in font units. The object's baseline is the first row.
use super::{Error, Font, KrillaGlyph, Point, Shaper, Surface};

pub(super) struct Grid {
    cells: Vec<(String, Vec<KrillaGlyph>)>,
    starts: Vec<u64>,
    step: u64,
    scale: f32,
    pub width: u64,
    pub extra_height: u64,
}

impl Grid {
    pub fn shape(rows: &[Vec<String>], face: &Shaper<'_, '_>, size: f32) -> Result<Self, Error> {
        let n = rows.first().map_or(0, Vec::len);
        if n == 0 || rows.iter().any(|row| row.len() != n) {
            return Err(Error::Furniture("expected rectangular table".into()));
        }
        let em = face.face.units_per_em() as u64;
        let step = em.max(
            (i32::from(face.face.ascender()) - i32::from(face.face.descender())).max(0) as u64,
        ) + em / 2;
        let mut starts = vec![0; n];
        let mut cells = vec![];
        for row in rows {
            for (i, text) in row.iter().enumerate() {
                let (items, width) = if text.is_empty() {
                    (Vec::new(), 0)
                } else {
                    face.label(text)?
                };
                starts[i] = starts[i].max(width);
                cells.push((text.clone(), items));
            }
        }
        let mut width = 0u64;
        for (i, start) in starts.iter_mut().enumerate() {
            if i > 0 {
                width = width.checked_add(2 * em).ok_or(Error::Overflow)?;
            }
            let w = std::mem::replace(start, width);
            width = width.checked_add(w).ok_or(Error::Overflow)?;
        }
        if width == 0 {
            return Err(Error::Furniture("empty table".into()));
        }
        Ok(Self {
            cells,
            starts,
            step,
            scale: size / em as f32,
            width,
            extra_height: step * (rows.len() as u64 - 1),
        })
    }

    pub fn paint(&self, surface: &mut Surface<'_>, font: &Font, x: f32, y: f32, size: f32) {
        let n = self.starts.len();
        for (i, (text, items)) in self.cells.iter().enumerate() {
            if items.is_empty() {
                continue;
            }
            let left = x + self.starts[i % n] as f32 * self.scale;
            let top = y + (i / n) as f32 * self.step as f32 * self.scale;
            surface.draw_glyphs(
                Point::from_xy(left, top),
                items,
                font.clone(),
                text,
                size,
                false,
            );
        }
    }
}
