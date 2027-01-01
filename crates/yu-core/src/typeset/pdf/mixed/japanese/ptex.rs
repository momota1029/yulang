//! Horizontal placement of Japanese and Computer Modern text in a pTeX article.
use super::super::{GlyphId, KrillaGlyph, Paragraph, Shaper, latin};

const SP: f64 = 72. / 72.27 / 65536.;

// TeX reads the fraction of each millimetre to 16 binary places,
// then truncates the converted length in sp. Rounding the difference
// instead can change every intercharacter skip in a justified line.
pub(super) fn measure(mm: &str) -> Option<f64> {
    let mut dims = mm.split(',').map(|s| {
        let n = s.parse::<f64>().ok()?;
        (0. ..=5100.)
            .contains(&n)
            .then(|| ((n * 65536.).round() * 7227. / 2540.).floor())
    });
    let width = dims.next()?? - dims.next()?? - dims.next()??;
    (dims.next().is_none() && width > 0.).then_some(width * SP)
}

// OT1 occupies the first 128 slots of each design in Fuzukue Symbols.
// Use the face chosen by LaTeX's size rules, not the rounded PDF size.
pub(in super::super) struct Roman {
    face: usize,
    ids: [std::cell::OnceCell<[u16; 128]>; 7],
}

impl Roman {
    pub(in super::super) fn read(style: &super::PageStyle) -> Option<Self> {
        Some(Self {
            face: style.roman_symbols?,
            ids: Default::default(),
        })
    }

    pub(in super::super) fn design(
        &self,
        shapers: &[Shaper<'_, '_>],
        p: &Paragraph,
        face: usize,
    ) -> Option<(usize, &[u16; 128])> {
        let metric = latin::metric_face(p, face)?;
        let index = [5, 6, 7, 8, 9, 10, 12]
            .iter()
            .position(|&n| latin::roman_design(n) == Some(metric))?;
        let font = &shapers.get(self.face)?.face;
        let ids = self.ids[index].get_or_init(|| {
            std::array::from_fn(|slot| {
                let c = char::from_u32(0xf0000 + 512 * index as u32 + slot as u32).unwrap();
                font.glyph_index(c).map_or(0, |g| g.0)
            })
        });
        (ids[b'A' as usize] != 0).then_some((self.face, ids))
    }
}

// Only change ink after shaping and positioning. OT1 slot 32 is visible.
// Keep spaces and unavailable characters on the original face. Pass only
// the bytes for each span to the preview, which retains its own copy.
pub(in super::super) fn paint(
    run: &mut [KrillaGlyph],
    text: &str,
    face: usize,
    design: Option<(usize, &[u16; 128])>,
    mut draw: impl FnMut(f32, &[KrillaGlyph], usize, &str),
) {
    let Some((companion, ids)) = design else {
        draw(0., run, face, text);
        return;
    };
    if run
        .windows(2)
        .any(|p| p[0].text_range.end > p[1].text_range.start)
    {
        draw(0., run, face, text);
        return;
    }
    let mut start = 0;
    let mut offset = 0.;
    while start < run.len() {
        let mut end = start;
        let mut selected = face;
        let mut advance = 0.;
        let first = run[start].text_range.start;
        let mut last = first;
        while let Some(g) = run.get_mut(end) {
            let id = latin::roman_code(&text[g.text_range.clone()])
                .map_or(0, |slot| ids[usize::from(slot)]);
            let next = if id == 0 { face } else { companion };
            if end > start && next != selected {
                break;
            }
            selected = next;
            if id != 0 {
                g.glyph_id = GlyphId::new(id.into());
            }
            last = g.text_range.end;
            g.text_range = g.text_range.start - first..last - first;
            advance += g.x_advance;
            end += 1;
        }
        draw(offset, &run[start..end], selected, &text[first..last]);
        offset += advance;
        start = end;
    }
}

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

// A DVI line starts with a fresh horizontal register. TeX truncates TFM
// widths in scaled points, while dvipdfmx's sqxfw rounds them. Keep the
// difference across changes of font, separate from PDF text positioning.
#[derive(Default, Clone, Copy)]
pub(in super::super) struct Pen {
    drift: f64,
    reference: f64,
    pdf: f64,
}

impl Pen {
    pub(in super::super) fn after_math(&mut self, math: &super::MathAdvance) {
        if math.carry {
            self.drift += 1.;
        }
    }
}

// dvipdfmx writes a text origin at 0.001 bp precision. At each subsequent
// glyph it truncates the correction to thousandths of an em and keeps the
// remaining error in the pen, in TeX scaled points (pdf_dev_set_string).
pub(in super::super) fn position(
    state: &mut Pen,
    scratch: &mut Vec<KrillaGlyph>,
    glyphs: &[KrillaGlyph],
    paragraph: &Paragraph,
    face: usize,
    size: f32,
    x: impl Fn(usize) -> f64,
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
    let origin = |i: usize| x(i) + f64::from(glyphs[i].x_offset) * f64::from(size);
    // A space in the selectable text is glue in the DVI. Start the
    // typesetter's pen at the first printed glyph, retaining the space.
    let space = |i: usize| {
        matches!(
            paragraph.text.get(glyphs[i].text_range.clone()),
            Some(" " | "\u{a0}")
        )
    };
    let first = (0..glyphs.len()).find(|&i| !space(i))?;
    let mut next = *state;
    let dvi = |i| ((origin(i) - 72.) / SP).round();
    if paragraph.lmodern {
        next.pdf = (origin(first) * 1000.).round() / 1000. - 72.;
        next.reference = (next.pdf / SP).round();
    } else {
        let delta = ((dvi(first) + next.drift - next.reference) * SP * 1000.).round() / 1000.;
        next.reference += (delta / SP).round();
        next.pdf += delta;
    }
    let anchor = 72. + next.pdf;
    let start = anchor - (origin(first) - origin(0));
    let mut pen = next.reference;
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
            || matches!(cluster, "–" | "¼" | "½" | "¾")
                && paragraph.script_mark_at(item.text_range.start)
            || super::horizontal::ideographic(cluster)
                && !matches!(cluster.chars().next(), Some('\u{ff61}'..='\u{ff9f}'))
        {
            1.
        } else {
            return None;
        };
        let advance = width * em;
        next.drift += advance.round() - advance.floor();
        if i + 1 == glyphs.len() {
            break;
        }
        pen += advance.round();
        let kern = if space(i + 1) {
            0.
        } else {
            ((pen - dvi(i + 1) - next.drift) * 1000. / em).trunc()
        };
        // A Type 1 PDF width is truncated to whole thousandths, even
        // though the DVI pen above uses the unrounded TFM advance.
        item.x_advance = (((width * 1000.).floor() - kern) / 1000.) as f32;
        pen -= (kern * em / 1000.).trunc();
    }
    *state = next;
    Some((start as f32, ((em * SP * 10000.).round() / 10000.) as f32))
}

#[cfg(test)]
mod tests {
    use super::*;
    use krilla::text::GlyphId;

    #[test]
    fn the_sheet_and_margins_are_scanned_separately() {
        assert_eq!((measure("210,25,25").unwrap() / SP).round(), 29_834_878.);
        assert_eq!((measure("160,0,0").unwrap() / SP).round(), 29_834_876.);
        // Two truncated 5 mm margins are one sp shorter than 10 mm.
        assert_eq!(measure("10,5,5"), Some(SP));
        for invalid in ["210,25", "210,25,25,0", "210,NaN,25", "10,5,6"] {
            assert!(measure(invalid).is_none(), "{invalid}");
        }
    }

    #[test]
    fn roman_ink_keeps_spaces_missing_slots_and_ligature_text() {
        let mut ids = [0; 128];
        ids[14] = 44;
        ids[b' ' as usize] = 77;
        ids[b'A' as usize] = 33;
        let mut run = [2..3, 3..6, 6..7, 7..9, 9..10, 10..11]
            .map(|range| KrillaGlyph::new(GlyphId::new(1), 0.5, 0., 0., 0., range, None));
        let mut spans = Vec::new();
        paint(
            &mut run,
            "xx ffi éBA",
            2,
            Some((8, &ids)),
            |dx, glyphs, face, text| {
                for g in glyphs {
                    let cluster = &text[g.text_range.clone()];
                    let expected = match cluster {
                        "ffi" => 44,
                        "A" => 33,
                        _ => 1,
                    };
                    assert_eq!(g.glyph_id, GlyphId::new(expected));
                }
                spans.push((dx, face, text.to_owned()));
            },
        );
        assert_eq!(
            spans,
            [
                (0., 2, " ".into()),
                (0.5, 8, "ffi".into()),
                (1., 2, " éB".into()),
                (2.5, 8, "A".into())
            ]
        );
    }

    #[test]
    fn overlapping_clusters_stay_on_the_original_face() {
        let mut run =
            [0..1, 0..1].map(|r| KrillaGlyph::new(GlyphId::new(1), 0.5, 0., 0., 0., r, None));
        let mut count = 0;
        paint(
            &mut run,
            "A",
            2,
            Some((8, &[5; 128])),
            |dx, g, face, text| {
                count += 1;
                assert_eq!((dx, g.len(), face, text), (0., 2, 2, "A"));
            },
        );
        assert_eq!(count, 1);
    }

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
        let x = |i: usize| 72. + i as f64 * 9.917;
        let (start, size) =
            position(&mut Pen::default(), &mut run, &glyphs, &p, 0, 10., x).unwrap();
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
        assert!(position(&mut Pen::default(), &mut run, &glyphs, &half, 0, 10., x).is_none());
    }
}
