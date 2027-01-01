//! Horizontal placement of Japanese and Computer Modern text in a pTeX article.
use super::super::{KrillaGlyph, Paragraph, latin};

const SP: f64 = 72. / 72.27 / 65536.;

// TeX's cur_mu is one eighteenth of the symbol font quad, truncated
// to scaled points *before* multiplying by the glue's mu count.
pub(super) fn math_unit(em: f64, pt: f64) -> f64 {
    // fontdimen 6 from cmsy5 through cmsy10 in TFM fix_word units.
    const QUADS: [u32; 6] = [1543757, 1339840, 1227506, 1114128, 1077696, 1048579];
    let design = [5.5, 6.5, 7.5, 8.5, 9.5].partition_point(|&limit| em >= limit * pt);
    let sp = pt / 65536.;
    let quad = (em / sp).round() * f64::from(QUADS[design]) / 1_048_576.;
    (quad / 18.).floor() * sp
}

// NFSS scales the selected design in scaled points using a 16-bit
// factor. Truncating the product matters even in an ordinary 11pt line.
pub(super) fn font_size(em: f32, zw: f32, ratio: f32) -> f32 {
    let factor = (f64::from(zw) * 65536. / f64::from(em)).round();
    let size = (f64::from(em) * f64::from(ratio) / SP).round();
    ((size * factor / 65536.).floor() * SP) as f32
}

// dvipdfmx writes a text origin at 0.001 bp precision. At each subsequent
// glyph it truncates the correction to thousandths of an em and keeps the
// remaining error in the pen, in TeX scaled points (pdf_dev_set_string).
pub(in super::super) fn position(
    scratch: &mut Vec<KrillaGlyph>,
    glyphs: &[KrillaGlyph],
    paragraph: &Paragraph,
    face: usize,
    size: f32,
    x: impl Fn(usize) -> f32,
) -> Option<(f32, f32)> {
    let latin = if face <= 1 {
        None
    } else if paragraph.lmodern {
        return None;
    } else {
        Some(latin::metric_face(paragraph, face)?)
    };
    let em = (f64::from(size) / SP).round();
    if !em.is_finite() || em < 1. {
        return None;
    }
    let origin = |i: usize| f64::from(x(i)) + f64::from(glyphs[i].x_offset) * f64::from(size);
    // A space in the selectable text is glue in the DVI. Start the
    // typesetter's pen at the first printed glyph, retaining the space.
    let space = |i: usize| {
        matches!(
            paragraph.text.get(glyphs[i].text_range.clone()),
            Some(" " | "\u{a0}")
        )
    };
    let first = (0..glyphs.len()).find(|&i| !space(i))?;
    let anchor = (origin(first) * 1000.).round() / 1000.;
    let start = anchor - (origin(first) - origin(0));
    let mut pen = ((anchor - 72.) / SP).round();
    scratch.clear();
    scratch.extend_from_slice(glyphs);
    for (i, item) in scratch.iter_mut().enumerate() {
        let cluster = paragraph.text.get(item.text_range.clone())?;
        if item.y_offset != 0. {
            return None;
        }
        item.x_offset = 0.;
        if i < first {
            item.x_advance = ((origin(i + 1) - origin(i)) / f64::from(size)) as f32;
            continue;
        }
        let width = if space(i) {
            0.
        } else if let Some(id) = latin {
            latin::natural_width(paragraph, id, cluster)?
        } else if cluster == "§" && !paragraph.script_mark_at(item.text_range.start)
            || cluster == "–" && paragraph.script_mark_at(item.text_range.start)
            || super::horizontal::ideographic(cluster)
                && !matches!(cluster.chars().next(), Some('\u{ff61}'..='\u{ff9f}'))
        {
            1.
        } else {
            return None;
        };
        if i + 1 == glyphs.len() {
            break;
        }
        pen += (width * em).floor();
        let kern = if space(i + 1) {
            0.
        } else {
            ((pen - ((origin(i + 1) - 72.) / SP).round()) * 1000. / em).trunc()
        };
        // A Type 1 PDF width is truncated to whole thousandths, even
        // though the DVI pen above uses the unrounded TFM advance.
        item.x_advance = (((width * 1000.).floor() - kern) / 1000.) as f32;
        pen -= (kern * em / 1000.).trunc();
    }
    Some((start as f32, ((em * SP * 10000.).round() / 10000.) as f32))
}

#[cfg(test)]
mod tests {
    use super::*;
    use krilla::text::GlyphId;

    #[test]
    fn glue_uses_the_truncated_symbol_quad() {
        assert_eq!(math_unit(10., 1.) * 65536., 36408.);
        assert_eq!(math_unit(8., 1.) * 65536., 30948.);
    }

    #[test]
    fn eleven_point_mincho_uses_nfss_scale() {
        let em = 10.95 * 72. / 72.27;
        let size = font_size(em, em * 0.962216, 1.);
        assert_eq!((f64::from(size) / SP).round(), 690506.);
    }

    #[test]
    fn kern_rounding_carries_between_glyphs() {
        let mut p = Paragraph::default();
        p.text("あいうえおか");
        let glyphs: Vec<_> = (0..6)
            .map(|i| KrillaGlyph::new(GlyphId::new(1), 1., 0., 0., 0., i * 3..i * 3 + 3, None))
            .collect();
        let mut run = Vec::new();
        let x = |i: usize| 72. + i as f32 * 9.917;
        let (start, size) = position(&mut run, &glyphs, &p, 0, 10., x).unwrap();
        assert_eq!((start, size), (72., 10.));
        let corrections: Vec<_> = run[..5]
            .iter()
            .map(|g| ((1. - g.x_advance) * 1000.).round() as i32)
            .collect();
        assert_eq!(corrections, [8, 8, 8, 9, 8]);
        assert_eq!(run[3].text_range, 9..12);
        assert_eq!(glyphs[3].x_advance, 1.);
        let mut half = Paragraph::default();
        half.text("あいうえおｶ");
        assert!(position(&mut run, &glyphs, &half, 0, 10., x).is_none());
    }
}
