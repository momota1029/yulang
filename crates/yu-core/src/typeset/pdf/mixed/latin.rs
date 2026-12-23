//! TeX text metrics for the Latin Modern optical faces used by jsclasses,
//! Beamer and AMS articles. Shaping still owns clusters, ligatures, fallback and IDs.
//! A glyph's ink often extends a little below its TeX baseline. Using its
//! bounding box as the line depth moves a vertically centred frame.
use super::{Error, Glyphs, Paragraph};
mod widths;
const EM: f64 = 1_048_576.;

fn code(text: &str) -> Option<u8> {
    match text.as_bytes() {
        // A nonbreaking word space has the same natural width as an
        // ordinary space. Its UTF-8 range and line-break class stay intact.
        [0xc2, 0xa0] => Some(b' '),
        b"ff" => Some(11),
        b"fi" => Some(12),
        b"fl" => Some(13),
        b"ffi" => Some(14),
        b"ffl" => Some(15),
        // OT1 and Unicode differ at these positions.
        [
            b'"' | b'\'' | b'<' | b'>' | b'\\' | b'^' | b'_' | b'\x60' | b'{' | b'|' | b'}' | b'~',
        ] => None,
        [n @ 32..=126] => Some(*n),
        _ => None,
    }
}
fn column(n: u8) -> usize {
    usize::from(if n < 16 { n - 11 } else { n - 32 + 5 })
}

fn metric(face: usize, n: u8) -> Option<[i32; 3]> {
    let row = widths::LATIN.get(face.checked_sub(2)?)?;
    let entry = row[column(n)];
    (entry[0] > 0).then_some(entry)
}

// Optional font families may be omitted independently. Translate only known
// slots so IPA, Beamer and symbol fonts never pick up a cmti metric.
fn metric_face(p: &Paragraph, slot: usize) -> Option<usize> {
    let last = if p.article_ink { 6 } else { 16 };
    if (2..=last).contains(&slot) || matches!(slot, 10 | 12 | 13 | 15) {
        return Some(slot);
    }
    let index = slot.checked_sub(p.composition.italic?)?;
    (index < 5).then_some(17 + index)
}

// LaTeX's nonfrenchspacing sfcode values. Closing punctuation retains
// the previous factor and an initial capital suppresses a sentence space.
pub(super) fn space_factor(before: &str) -> f64 {
    let mut chars = before.trim_end_matches([')', ']', '\'']).chars().rev();
    match chars.next() {
        Some('A'..='Z') => 0.999,
        Some(c @ ('.' | '?' | '!' | ':' | ';' | ',')) => {
            if matches!(
                chars.find(|ch| !matches!(ch, ')' | ']' | '\'')),
                Some('A'..='Z')
            ) {
                return 1.;
            }
            match c {
                ',' => 1.25,
                ';' => 1.5,
                ':' => 2.,
                _ => 3.,
            }
        }
        _ => 1.,
    }
}

pub(super) fn space(p: &Paragraph, slot: usize, before: &str) -> Option<[f64; 3]> {
    if p.composition.xe
        || p.slide_format
            .is_some_and(|style| !style.themed() || style.liberation)
    {
        return None;
    }
    let face = metric_face(p, slot)?;
    let [stretch, shrink, extra] = widths::SPACE[face - 2].map(|n| f64::from(n) / EM);
    let factor = space_factor(before);
    Some([
        stretch * factor,
        shrink / factor,
        if factor >= 2. { extra } else { 0. },
    ])
}

pub(super) fn dimensions(p: &Paragraph, slot: usize, size: f32, text: &str) -> Option<(u64, u64)> {
    let face = metric_face(p, slot)?;
    let [_, up, down] = metric(face, code(text)?)?;
    let scale = |n: i32| (f64::from(n) * f64::from(size) * 1000. / EM).round() as u64;
    Some((scale(up), scale(down)))
}

pub(super) fn advances(
    p: &Paragraph,
    g: &mut Glyphs,
    first: usize,
    run: &super::Run,
    em: f64,
) -> Result<(), Error> {
    let slot = run.face;
    let face = metric_face(p, slot);
    let marker = p
        .slide_format
        .filter(|f| f.symbol && p.text[run.start..].starts_with('▶'));
    if face.is_none() && marker.is_none() {
        return Ok(());
    }
    let origin = g.position(first);
    let mut total = 0.;
    for i in first..g.items.len() {
        let range = g.items[i].text_range.clone();
        let text = &p.text[range.clone()];
        let adjacent = i + 1 < g.items.len() && g.items[i + 1].text_range == range
            || i > first && g.items[i - 1].text_range == range;
        let mut advance = f64::from(g.items[i].x_advance);
        if let Some(style) = marker
            && text == "▶"
            && p.text[..range.start].trim().is_empty()
        {
            // beamerinnerthemedefault raises the AMS marker by 1.25pt,
            // and by 1.5pt for subitems.
            if let Some(size) = run.size {
                g.items[i].y_offset += style.marker_raise() * (72. / 72.27) / size;
            }
            advance = 7. / 9.;
        } else if !adjacent
            && let Some(face) = face
            && let Some(c) = code(text)
            && let Some([width, ..]) = metric(face, c)
        {
            let kern = g
                .items
                .get(i + 1)
                .and_then(|next| code(&p.text[next.text_range.clone()]))
                .map_or(0, |right| widths::kern(face, c, right));
            // LaTeX inserts \/ at the end of an italic span unless
            // immediately followed by a period or a comma.
            let italic = if face >= 17
                && p.composition.italic_ends.binary_search(&range.end).is_ok()
                && !p.text[range.end..].starts_with(['.', ','])
            {
                widths::CORRECTION[face - 17][column(c)]
            } else {
                0
            };
            advance = f64::from(width + kern + italic) / EM;
            if c == b' ' && p.article_title {
                // amsart's \@upprep sets \spaceskip to 1.3\fontdimen2.
                advance *= 1.3;
            } else if text == " "
                && let Some([_, _, extra]) = space(p, slot, &p.text[..range.start])
            {
                advance += extra;
            }
        }
        g.items[i].x_advance = advance as f32;
        total += advance * em;
        g.ends[i] = origin
            .checked_add(total.round() as u64)
            .ok_or(Error::Overflow)?;
    }
    Ok(())
}
