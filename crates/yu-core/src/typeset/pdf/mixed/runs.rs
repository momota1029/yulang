//! Resolve font-local advances into the common coordinates of the first
//! body font. Keep the original cluster ranges and the font used to shape
//! each run so painting never needs to consult the manuscript again.
use super::{
    Error, Geometry, GlyphId, Glyphs, KrillaGlyph, NonZeroU32, Object, Paragraph, QuarterEm, Row,
    Shaper, spacing, typeset,
};

#[derive(Clone, Copy)]
pub(super) struct Run {
    pub start: usize,
    pub face: usize,
    pub size: Option<f32>,
    pub object: Option<Object>,
}

pub(super) struct Shaped {
    pub glyphs: Glyphs,
    pub owners: Vec<usize>,
}

impl Shaped {
    fn append<'a>(
        &mut self,
        run: Run,
        shaper: &mut Shaper<'_, 'a>,
        index: usize,
        bytes: std::ops::Range<usize>,
        text: &'a str,
        em: f64,
    ) -> Result<(), Error> {
        let g = &mut self.glyphs;
        let first = g.items.len();
        let base = g.position(first);
        if let Some(obj) = run.object {
            let advance = (f64::from(obj.width) * em / 1000.).ceil() as u64;
            // The text shaper rejects glyph 0. This placeholder is always
            // painted via the object callback, never as PDF text.
            g.items.push(KrillaGlyph::new(
                GlyphId::new(0),
                0.,
                0.,
                0.,
                0.,
                bytes,
                None,
            ));
            g.ends
                .push(base.checked_add(advance).ok_or(Error::Overflow)?);
        } else {
            shaper.append(g, index, bytes.start, &text[bytes])?;
            let scale = em / f64::from(shaper.face.units_per_em());
            if scale != 1. {
                for end in &mut g.ends[first..] {
                    let local = ((*end - base) as f64 * scale).round() as u64;
                    *end = base.checked_add(local).ok_or(Error::Overflow)?;
                }
            }
        }
        Ok(())
    }
}

pub(super) fn prepare<'a>(
    p: &'a Paragraph,
    index: usize,
    shapers: &mut [Shaper<'_, 'a>],
    geo: &Geometry<'_>,
    budget: &mut usize,
    rows: &mut Vec<Row>,
) -> Result<(Shaped, NonZeroU32), Error> {
    let base = f64::from(shapers[0].face.units_per_em());
    let mut dims = Vec::with_capacity(p.runs.len());
    for run in &p.runs {
        let size = run.size.unwrap_or(geo.settings.size);
        let em = base * f64::from(size) / f64::from(geo.settings.size);
        if !em.is_finite() || em <= 0. || em > u32::MAX as f64 {
            return Err(Error::Geometry);
        }
        let (up, down) = if let Some(obj) = run.object {
            (
                f64::from(obj.up) * f64::from(size),
                f64::from(obj.down) * f64::from(size),
            )
        } else {
            let face = &shapers.get(run.face).ok_or(Error::Font)?.face;
            let factor = 1000. * f64::from(size) / f64::from(face.units_per_em());
            (
                factor * f64::from(face.ascender()),
                -factor * f64::from(face.descender()),
            )
        };
        dims.push((em, up.ceil() as u64, down.ceil() as u64));
    }
    let mut shaped = Shaped {
        glyphs: Glyphs::default(),
        owners: vec![],
    };
    let mut k = 0;
    let pieces = typeset::measure(
        &p.text,
        index,
        geo.width.get(),
        *budget,
        &mut |i, start, text| {
            let first = shaped.glyphs.items.len();
            let mut at = start;
            let end = start + text.len();
            while at < end {
                while p.runs.get(k + 1).is_some_and(|next| next.start <= at) {
                    k += 1;
                }
                let stop = p.runs.get(k + 1).map_or(end, |r| r.start.min(end));
                let run = p.runs[k];
                shaped.append(run, &mut shapers[run.face], i, at..stop, &p.text, dims[k].0)?;
                shaped.owners.resize(shaped.glyphs.items.len(), k);
                at = stop;
            }
            let g = &mut shaped.glyphs;
            let width = usize::try_from(g.position(g.items.len()) - g.position(first))
                .map_err(|_| Error::Overflow)?;
            Ok::<_, Error>(spacing::measure(g, &p.text, first, width, |a, b, math| {
                let left = dims[shaped.owners[a]].0;
                let right = dims[shaped.owners[b]].0;
                if math {
                    match p.spacing.quarter {
                        QuarterEm::Body => left,
                        QuarterEm::Math => right,
                        QuarterEm::Base => base,
                    }
                } else if left != right && p.spacing.separate_sizes {
                    0.
                } else {
                    left.min(right)
                }
                .round() as u32
            }))
        },
    )?;
    *budget -= pieces.len();
    let para = typeset::wrap(&pieces, geo.width.get())?;
    let g = &mut shaped.glyphs;
    spacing::align(g, &p.text, &para, geo.width.get(), |i| {
        dims[shaped.owners[i]].0
    })?;
    for line in &para.lines {
        let a = g.boundary(line.source.start).ok_or(Error::Geometry)?;
        let b = g.boundary(line.visible_end).ok_or(Error::Geometry)?;
        let mut up = (geo.ascent * 1000.).ceil() as u64;
        let mut down = (geo.descent * 1000.).ceil() as u64;
        for &owner in &shaped.owners[a..b] {
            up = up.max(dims[owner].1);
            down = down.max(dims[owner].2);
        }
        rows.push(Row {
            paragraph: index,
            glyphs: a..b,
            up,
            down,
            baseline: 0,
        });
    }
    let count = u32::try_from(para.lines.len())
        .ok()
        .and_then(NonZeroU32::new)
        .ok_or(Error::Overflow)?;
    Ok((shaped, count))
}
