//! A TeX discretionary can fall inside an OT1 ligature. Expose only
//! dictionary-approved cuts to the paragraph solver. The two advances
//! still add up to the original ligature unless the cut is selected.
use super::super::{
    Content, KrillaGlyph, Paragraph, Shaper, book::HyphenPatterns, runs::Shaped, spacing::Gap,
};
use super::{EM, Letter, metric_face};

pub(in super::super) struct Opened {
    pub(in super::super) right: usize,
    pub(in super::super) adjustment: f64,
    original: KrillaGlyph,
}

struct Split {
    at: usize,
    left: KrillaGlyph,
    right: KrillaGlyph,
    adjustment: f64,
    boundary: u64,
}

fn split(
    p: &Paragraph,
    shaped: &Shaped,
    shapers: &[Shaper<'_, '_>],
    at: usize,
    byte: usize,
    em: f64,
) -> Option<Split> {
    let run = p.runs[shaped.owners[at]];
    if run.content != Content::Text || run.typewriter() {
        return None;
    }
    let face = metric_face(p, run.face)?;
    let g = &shaped.glyphs;
    let item = &g.items[at];
    let range = &item.text_range;
    let word = &p.text[range.clone()];
    if !matches!(word, "ff" | "fi" | "fl" | "ffi" | "ffl")
        || at > 0 && g.items[at - 1].text_range == *range
        || g.items
            .get(at + 1)
            .is_some_and(|other| other.text_range == *range)
    {
        return None;
    }
    let metric = |text| Letter::read(face, p.lmodern, text);
    let width = |letter: Letter| Some(f64::from(letter.metrics(face, p.lmodern)?[0]) / EM);
    let fragment = |span: std::ops::Range<usize>| {
        let (glyphs, _) = shapers[run.face].label(&p.text[span.clone()]).ok()?;
        let [mut glyph]: [_; 1] = glyphs.try_into().ok()?;
        glyph.text_range = span;
        glyph.y_offset += item.y_offset;
        Some(glyph)
    };
    let mut left = fragment(range.start..byte)?;
    let mut right = fragment(byte..range.end)?;
    let start = metric(&p.text[left.text_range.clone()])?;
    // Give the suffix its natural width and the original following
    // kern. Charge the prefix its true width only before a printed dash.
    let prefix = width(metric(word)?)? - width(metric(&p.text[right.text_range.clone()])?)?;
    left.x_advance = prefix as f32;
    right.x_advance = item.x_advance - left.x_advance;
    if left.x_advance <= 0. || right.x_advance <= 0. {
        return None;
    }
    let dash = f64::from(start.kern(face, p.lmodern, Letter::Plain(b'-'))) / EM;
    Some(Split {
        at,
        left,
        right,
        adjustment: em * (width(start)? + dash - prefix),
        boundary: (g.position(at) + (prefix * em).round() as u64).min(g.ends[at]),
    })
}

fn reindex(shaped: &mut Shaped, map: impl Fn(usize) -> usize) {
    for link in &mut shaped.links {
        link.glyphs = map(link.glyphs.start)..map(link.glyphs.end);
    }
    for (i, _) in &mut shaped.colors {
        *i = map(*i);
    }
    for (i, _) in &mut shaped.hyphens {
        *i = map(*i);
    }
}

pub(in super::super) fn open(
    p: &Paragraph,
    shaped: &mut Shaped,
    shapers: &[Shaper<'_, '_>],
    patterns: HyphenPatterns,
    em: impl Fn(usize) -> f64,
) -> Vec<Opened> {
    let Some(lang) = p.english.as_ref().and_then(|e| e.hyphenation.as_ref()) else {
        return vec![];
    };
    let g = &shaped.glyphs;
    if g.items.len() > 100_000
        || !p.text.contains('f')
        || !g.items.iter().any(|item| {
            item.text_range.len() > 1 && p.text[item.text_range.clone()].starts_with('f')
        })
    {
        return vec![];
    }
    let mut splits = Vec::new();
    lang.for_layout(true, true, patterns)
        .points(&p.text, |byte| {
            let end = g.items.partition_point(|item| item.text_range.start < byte);
            if end > 0
                && byte < g.items[end - 1].text_range.end
                && splits.last().is_none_or(|cut: &Split| cut.at != end - 1)
                && let Some(parts) = split(
                    p,
                    shaped,
                    shapers,
                    end - 1,
                    byte,
                    em(shaped.owners[end - 1]),
                )
            {
                splits.push(parts);
            }
        });
    if splits.is_empty() || g.items.len() + splits.len() > 100_000 {
        return vec![];
    }
    reindex(shaped, |i| i + splits.partition_point(|cut| cut.at < i));
    let mut opened = Vec::with_capacity(splits.len());
    let mut cuts = splits.into_iter().peekable();
    let g = &mut shaped.glyphs;
    let old = std::mem::take(&mut g.items);
    let owners = std::mem::take(&mut shaped.owners);
    let gaps = std::mem::take(&mut g.gaps);
    let ends = std::mem::take(&mut g.ends);
    let count = old.len() + cuts.len();
    g.items.reserve(count);
    g.gaps.reserve(count);
    g.ends.reserve(count);
    shaped.owners.reserve(count);
    for (i, glyph) in old.into_iter().enumerate() {
        g.gaps.push(gaps[i]);
        if let Some(parts) = cuts.next_if(|cut| cut.at == i) {
            g.items.push(parts.left);
            g.ends.push(parts.boundary);
            shaped.owners.push(owners[i]);
            opened.push(Opened {
                right: g.items.len(),
                adjustment: parts.adjustment,
                original: glyph,
            });
            g.gaps.push(Gap::Fixed);
            g.items.push(parts.right);
        } else {
            g.items.push(glyph);
        }
        g.ends.push(ends[i]);
        shaped.owners.push(owners[i]);
    }
    opened
}

pub(in super::super) fn close(shaped: &mut Shaped, opened: Vec<Opened>, applied: bool) {
    if opened.is_empty() {
        return;
    }
    let g = &mut shaped.glyphs;
    let mut remove = vec![];
    for Opened {
        right,
        mut original,
        ..
    } in opened
    {
        if shaped.hyphens.binary_search_by_key(&right, |h| h.0).is_ok() {
            continue;
        }
        if applied {
            original.x_advance = g.items[right - 1].x_advance + g.items[right].x_advance;
        }
        g.items[right - 1] = original;
        g.ends[right - 1] = g.ends[right];
        remove.push(right);
    }
    if remove.is_empty() {
        return;
    }
    fn collapse<T>(items: &mut Vec<T>, remove: &[usize]) {
        let mut indices = remove.iter().copied().peekable();
        let mut i = 0;
        items.retain(|_| {
            let keep = indices.next_if_eq(&i).is_none();
            i += 1;
            keep
        });
    }
    collapse(&mut g.items, &remove);
    collapse(&mut g.ends, &remove);
    collapse(&mut g.gaps, &remove);
    collapse(&mut shaped.owners, &remove);
    reindex(shaped, |i| i - remove.partition_point(|&r| r < i));
}
