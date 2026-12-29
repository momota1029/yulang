//! Optional measurements from the author's already typeset PDF.
//!
//! A guide contains a layout digest, ranges of existing clusters and
//! millipoint distances. It cannot add text, drawings or links. We check
//! every row before changing the line list. All non-space clusters must
//! occur exactly once, in native page order. Only repeating table headers may
//! reuse a range. Stale measurements fall back to reflow.
use super::super::{Geometry, ReservationKind, Shaper, book::PageStyle, runs::Shaped};
use super::{Book, Content, Folios, Paragraph, Row};
use sha2::{Digest, Sha256};
use std::{collections::BTreeMap, fmt::Write};

pub(in super::super) fn signature(
    book: &Book,
    ps: &[Paragraph],
    shaped: &[Shaped],
    rows: &[Row],
    counts: &[u32],
) -> String {
    let mut sha = Sha256::new();
    sha.update(b"js-layout-v1");
    let s = &book.settings;
    for v in [
        s.width,
        s.height,
        s.margin_x,
        s.margin_y,
        s.size,
        s.leading,
        book.width() as f32,
        book.height() as f32,
    ] {
        sha.update(v.to_bits().to_be_bytes());
    }
    for n in counts {
        sha.update(n.to_be_bytes());
    }
    for row in rows {
        for v in [
            row.baseline,
            row.up,
            row.down,
            row.glyphs.start as u64,
            row.glyphs.end as u64,
            row.paragraph as u64,
        ] {
            sha.update(v.to_be_bytes());
        }
        sha.update(row.inset.to_bits().to_be_bytes());
        if let Some((x, w)) = row.area {
            sha.update(x.to_bits().to_be_bytes());
            sha.update(w.to_be_bytes());
        }
    }
    for (p, runs) in ps.iter().zip(shaped) {
        let g = &runs.glyphs;
        if p.slide.is_some() {
            sha.update(p.slide_info().to_string().as_bytes());
        }
        sha.update((p.text.len() as u64).to_be_bytes());
        sha.update(p.text.as_bytes());
        sha.update(p.composition.name().as_bytes());
        sha.update(p.end_label.as_deref().unwrap_or("").as_bytes());
        sha.update((g.items.len() as u64).to_be_bytes());
        for (i, item) in g.items.iter().enumerate() {
            let run = p.runs[runs.owners[i]];
            sha.update(item.glyph_id.to_u32().to_be_bytes());
            sha.update((run.face as u64).to_be_bytes());
            sha.update(run.size.unwrap_or(s.size).to_bits().to_be_bytes());
            sha.update((g.position(i + 1) - g.position(i)).to_be_bytes());
            if let Content::Object(obj) = run.content {
                for v in [obj.width, obj.up, obj.down] {
                    sha.update(v.to_be_bytes());
                }
            }
        }
    }
    let mut key = String::from("g1.");
    for b in &sha.finalize()[..16] {
        write!(key, "{b:02x}").unwrap();
    }
    key
}

// AMS credits all belong to the start of the title. We can change the
// breaks below it if its credits stay put and every new folio still
// fits its reservation. Other footnotes and computed boxes stay local.
pub(in super::super) fn movable(book: &Book, ps: &[Paragraph]) -> bool {
    let stable_folios = book.style == PageStyle::AmsArticle
        || book.composition.is_some() && ps.iter().all(|p| p.composition.matter.is_none());
    ps.iter().all(|p| {
        (p.slots.is_empty()
            || stable_folios
                && p.slots
                    .iter()
                    .all(|slot| matches!(slot.kind, ReservationKind::Page { .. })))
            && (p.bottom_at.is_none()
                || p.article_note.is_some() && matches!(p.bottom_at, Some((_, 0))))
    })
}

struct Plan {
    layers: BTreeMap<usize, [u32; 4]>,
    rows: Vec<Row>,
    pages: Vec<u32>,
    widths: Vec<Vec<u32>>,
}

impl Plan {
    // Validate before changing any glyphs. A reference to a later heading
    // can cross a power of ten even if the total page count stays fixed.
    fn fit_folios(
        &mut self,
        ps: &[Paragraph],
        shaped: &[Shaped],
        shapers: &[Shaper<'_, '_>],
        folios: &Folios<'_>,
        geo: &Geometry<'_>,
    ) -> Option<Vec<(usize, usize, u64)>> {
        if ps.iter().all(|p| p.slots.is_empty()) {
            return Some(vec![]);
        }
        let mut first = vec![None; ps.len()];
        let mut start = 0;
        for (page, &count) in self.pages.iter().enumerate() {
            let end = start + count as usize;
            for row in &self.rows[start..end] {
                first[row.paragraph].get_or_insert(page);
            }
            start = end;
        }
        let mut widened = vec![];
        for row in &self.rows {
            let idx = row.paragraph;
            let p = &ps[idx];
            if p.slots.is_empty() {
                continue;
            }
            let runs = &shaped[idx];
            for i in row.glyphs.clone() {
                let run = p.runs[runs.owners[i]];
                let Content::Page(k) = run.content else {
                    continue;
                };
                let ReservationKind::Page {
                    target,
                    trailing,
                    automatic,
                } = p.slots[k].kind
                else {
                    return None;
                };
                let number = folios.label((*first.get(target)?)?);
                let face = &shapers[run.face];
                let used = face.label(&number).ok()?.1;
                if used <= runs.reserved[k].width {
                    continue;
                }
                // A contents line has a separate right-aligned field. Even
                // numbers with the same digit count can kern differently.
                // Grow into the free gap, never into the heading itself.
                if !automatic
                    || !trailing
                    || i + 1 != row.glyphs.end
                    || row.table.is_some()
                    || row.area.is_some()
                {
                    return None;
                }
                let size = run.size.unwrap_or(geo.settings.size);
                let advance = (used as f64 * f64::from(size) * 1000.
                    / f64::from(face.face.units_per_em()))
                .ceil() as u32;
                let widths = self.widths.get_mut(idx)?;
                let left: u64 = widths[row.glyphs.start..i]
                    .iter()
                    .map(|&w| u64::from(w))
                    .sum();
                let frame = p
                    .composition
                    .pane_width()
                    .unwrap_or(geo.width.get() as f32 * geo.scale);
                let available = f64::from(frame - row.inset * geo.scale) * 1000.;
                let required = (left + u64::from(advance)) as f64;
                if required > available {
                    // A long title can fill the frame up to the explicit
                    // full-width space before the folio. Keep at least
                    // half an em of separation even on that line.
                    if i == row.glyphs.start
                        || p.text[runs.glyphs.items[i - 1].text_range.clone()] != *"　"
                    {
                        return None;
                    }
                    let spare = widths[i - 1].checked_sub((required - available).ceil() as u32)?;
                    if spare < (size * 500.).ceil() as u32 {
                        return None;
                    }
                    widths[i - 1] = spare;
                }
                widths[i] = advance;
                widened.push((idx, k, used));
            }
        }
        Some(widened)
    }
}

fn integer(value: &str) -> Option<u32> {
    if value.is_empty() || value.len() > 9 || !value.bytes().all(|b| b.is_ascii_digit()) {
        return None;
    }
    value.parse().ok()
}

// Same bound as Fuzukue's reference matcher. Longer movable articles
// may accumulate more than a single page of line-breaking differences.
fn compatible_pages(natural: usize, reference: usize, movable: bool) -> bool {
    natural == reference
        || movable && natural.abs_diff(reference) <= (natural.min(reference) / 20).clamp(1, 4)
}

#[test]
fn bound_movable_page_counts() {
    assert!(compatible_pages(2, 2, false));
    assert!(!compatible_pages(3, 2, false));
    assert!(compatible_pages(3, 2, true));
    assert!(!compatible_pages(39, 41, true));
    assert!(compatible_pages(54, 56, true));
    assert!(compatible_pages(64, 62, true));
    assert!(!compatible_pages(127, 122, true));
}

// A deferred figure can put the end of a paragraph on the other
// side of a table. Paragraph numbers are source identities, not an
// ordering. Follow the actual body rows, keeping a separate glyph
// cursor for each paragraph. Rewrapping may join rows of one run but
// must never jump over the intervening object.
#[derive(Clone, Copy)]
struct Span {
    row: usize,
    paragraph: usize,
    end: usize,
}

fn follow(
    native: &mut std::iter::Peekable<impl Iterator<Item = Span>>,
    at: &mut [usize],
    index: usize,
    range: std::ops::Range<usize>,
    space: impl Fn(usize, usize, usize) -> bool,
) -> Option<(usize, bool)> {
    let sample = loop {
        let &Span {
            row,
            paragraph,
            end,
        } = native.peek()?;
        if paragraph == index && range.start < end {
            break row;
        }
        // A row already covered in full is a possible repeated
        // header. It cannot be skipped as if it were empty space.
        if end <= at[paragraph] || !space(paragraph, at[paragraph], end) {
            return None;
        }
        at[paragraph] = end;
        native.next();
    };
    if range.start < at[index] {
        native.next();
        return (range.end <= at[index]).then_some((sample, true));
    }
    if !space(index, at[index], range.start) {
        return None;
    }
    loop {
        let &Span { paragraph, end, .. } = native.peek()?;
        if paragraph != index {
            return None;
        }
        if range.end < end {
            break;
        }
        native.next();
        if range.end == end {
            break;
        }
    }
    at[index] = range.end;
    Some((sample, false))
}

#[test]
fn a_paragraph_may_resume_after_a_deferred_float_in_native_reading_order() {
    let rows = [(1, 3), (1, 5), (0, 1), (1, 9)];
    let source = || {
        rows.into_iter()
            .enumerate()
            .map(|(row, (paragraph, end))| Span {
                row,
                paragraph,
                end,
            })
            .peekable()
    };
    let space = |p, a, b| a == b || (p, a, b) == (1, 5, 6);
    let mut native = source();
    let mut at = [0; 2];
    // Reflow the first two lines together, then split the last one.
    for (index, range, sample) in [(1, 0..5, 0), (0, 0..1, 2), (1, 6..8, 3), (1, 8..9, 3)] {
        assert_eq!(
            follow(&mut native, &mut at, index, range, space),
            Some((sample, false))
        );
    }
    assert!(native.next().is_none());
    assert_eq!(at, [1, 9]);

    // Neither putting the float first nor jumping over it is a reflow.
    assert!(follow(&mut source(), &mut [0; 2], 0, 0..1, space).is_none());
    assert!(follow(&mut source(), &mut [0; 2], 1, 0..9, space).is_none());
    let mut native = source();
    let mut at = [0; 2];
    assert!(follow(&mut native, &mut at, 1, 0..4, space).is_some());
    assert!(follow(&mut native, &mut at, 0, 0..1, space).is_none());
}

fn decode(
    src: &str,
    book: &Book,
    ps: &[Paragraph],
    shaped: &[Shaped],
    original: &[Row],
    counts: &[u32],
    scale: f32,
) -> Option<Plan> {
    let (version, src) = src.split_once('|')?;
    if version != signature(book, ps, shaped, original, counts)
        || original.is_empty()
        || ps.is_empty()
    {
        return None;
    }
    let slide = ps[0].slide.is_some();
    if original
        .iter()
        .any(|r| r.right || r.area.is_some() != slide)
    {
        return None;
    }
    let body = ps.partition_point(|p| p.bottom_at.is_none());
    let can_move = !slide && movable(book, ps);
    let mut layers = BTreeMap::new();
    let mut page_start = 0;
    let mut rows = Vec::new();
    let mut pages = Vec::new();
    let mut widths: Vec<Vec<u32>> = shaped[..body]
        .iter()
        .map(|s| vec![0; s.glyphs.items.len()])
        .collect();
    let mut at = vec![0usize; body];
    let mut native = original
        .iter()
        .enumerate()
        .filter(|(_, r)| r.paragraph < body && !r.glyphs.is_empty())
        .map(|(row, r)| Span {
            row,
            paragraph: r.paragraph,
            end: r.glyphs.end,
        })
        .peekable();
    // Continued tables reuse the header's shaped glyphs. A guide may
    // place each such occurrence once, on its own sheet, in native order.
    let mut seen = std::collections::BTreeSet::new();
    let mut headers = Vec::new();
    for (i, row) in original.iter().enumerate() {
        if row.table.is_some()
            && !row.glyphs.is_empty()
            && !seen.insert((row.paragraph, row.glyphs.start, row.glyphs.end))
        {
            headers.push(i);
        }
    }
    let mut headers = headers.into_iter();
    let space = |p: usize, a: usize, b: usize| {
        shaped[p].glyphs.items[a..b].iter().all(|g| {
            ps[p].text[g.text_range.clone()]
                .trim_matches(' ')
                .is_empty()
        })
    };
    let max_x = (book.settings.width * 1000.).ceil() as u32;
    let max_y = (book.settings.height * 1000.).ceil() as u32;
    let proposed = src.split('|').count();
    if proposed > 4096 || !compatible_pages(counts.len(), proposed, can_move) {
        return None;
    }
    for (page, encoded) in src.split('|').enumerate() {
        let page_end = page_start + counts.get(page).copied().unwrap_or(0) as usize;
        let first = rows.len();
        let mut prev_y = 0;
        let mut cell_y: Option<u32> = None;
        if !encoded.is_empty() {
            for line in encoded.split(',') {
                let mut parts = line.split('.');
                let mut head = parts.next()?.split('~');
                let index = integer(head.next()?)? as usize;
                if let Some(x) = head.next() {
                    if !slide || !ps.get(index)?.has_slide_layer() {
                        return None;
                    }
                    let layer = [
                        integer(x)?,
                        integer(head.next()?)?,
                        integer(head.next()?)?,
                        integer(head.next()?)?,
                    ];
                    let [x, y, w, h] = layer;
                    if head.next().is_some()
                        || w == 0
                        || h == 0
                        || x.checked_add(w)? > max_x
                        || y.checked_add(h)? > max_y
                        || layers.insert(index, layer).is_some()
                    {
                        return None;
                    }
                }
                let a = integer(parts.next()?)? as usize;
                let b = integer(parts.next()?)? as usize;
                let y = integer(parts.next()?)?;
                let x = integer(parts.next()?)?;
                if index >= body
                    || b <= a
                    || b > widths[index].len()
                    || x > max_x
                    || y > max_y
                    || !slide && (y as f32) < book.settings.margin_y * 1000. - 1.
                {
                    return None;
                }
                let (sample, repeated) = follow(&mut native, &mut at, index, a..b, space)?;
                if repeated {
                    let next = headers.next()?;
                    let header = &original[next];
                    if next != sample
                        || !(page_start..page_end).contains(&next)
                        || header.paragraph != index
                        || header.glyphs != (a..b)
                    {
                        return None;
                    }
                }
                let mut right = x;
                let mut k = a;
                for field in parts {
                    let (advance, reps) = match field.split_once('~') {
                        Some((v, n)) => (integer(v)?, integer(n)? as usize),
                        None => (integer(field)?, 1),
                    };
                    if reps == 0 || reps > b - k {
                        return None;
                    }
                    right = right.checked_add(advance.checked_mul(reps as u32)?)?;
                    if right > max_x + 1000 {
                        return None;
                    }
                    let span = &mut widths[index][k..k + reps];
                    if repeated && span.iter().any(|&v| v != advance) {
                        return None;
                    }
                    span.fill(advance);
                    k += reps;
                }
                if k != b {
                    return None;
                }
                let mut row = original.get(sample)?.clone();
                if row.paragraph != index || !can_move && !(page_start..page_end).contains(&sample)
                {
                    return None;
                }
                if slide {
                    // Non-wrapping panels may overlap in Y, while rows of
                    // one paragraph must still advance on the same slide.
                    if ps[index].slide.as_ref()?.page != page {
                        return None;
                    }
                    if rows
                        .last()
                        .is_some_and(|r: &Row| r.paragraph == index && r.baseline >= u64::from(y))
                    {
                        return None;
                    }
                } else if let Some(t) = row.table.as_deref() {
                    if row.glyphs != (a..b) {
                        return None;
                    }
                    if t.continuation {
                        if cell_y?.checked_add_signed(i32::try_from(t.offset).ok()?)? != y {
                            return None;
                        }
                    } else {
                        if y < prev_y {
                            return None;
                        }
                        cell_y = Some(y);
                    }
                    prev_y = prev_y.max(y);
                } else {
                    if y < prev_y {
                        return None;
                    }
                    prev_y = y;
                    cell_y = None;
                }
                row.glyphs = a..b;
                row.baseline = if slide {
                    u64::from(y)
                } else {
                    (y as f64 - f64::from(book.settings.margin_y) * 1000.).round() as u64
                };
                row.up = row.up.min(row.baseline);
                if let Some((left, _)) = &mut row.area {
                    *left = x as f32 * 0.001;
                    row.inset = 0.;
                } else {
                    row.inset =
                        (x as f32 * 0.001 - book.left(page) - ps[index].composition.pane_left())
                            / scale;
                }
                row.extra = 0;
                rows.push(row);
            }
        }
        // Footnotes are composed after the body, then attached to the
        // page of their anchor. Reuse its line boxes and native links.
        let mut credit_owner = None;
        for note in &original[page_start..page_end] {
            if note.paragraph >= body {
                if can_move {
                    let (owner, _) = ps[note.paragraph].bottom_at?;
                    if credit_owner.is_none()
                        && rows[first..]
                            .iter()
                            .any(|r| r.paragraph == owner && r.glyphs.start == 0)
                    {
                        credit_owner = Some(owner);
                    }
                    if credit_owner != Some(owner) {
                        return None;
                    }
                }
                rows.push(note.clone());
            }
        }
        pages.push(u32::try_from(rows.len() - first).ok()?);
        page_start = page_end;
    }
    if headers.next().is_some() || original[page_start..].iter().any(|r| r.paragraph >= body) {
        return None;
    }
    for (cursor, end) in at.into_iter().enumerate() {
        if !space(cursor, end, widths[cursor].len()) {
            return None;
        }
    }
    Some(Plan {
        rows,
        pages,
        widths,
        layers,
    })
}

#[allow(clippy::too_many_arguments)]
pub(in super::super) fn apply(
    src: &str,
    book: &Book,
    ps: &[Paragraph],
    shaped: &mut [Shaped],
    rows: &mut Vec<Row>,
    pages: &mut Vec<u32>,
    geo: &Geometry<'_>,
    layers: &mut BTreeMap<usize, [u32; 4]>,
    shapers: &[Shaper<'_, '_>],
    folios: &Folios<'_>,
) -> bool {
    let Some(mut plan) = decode(src, book, ps, shaped, rows, pages, geo.scale) else {
        return false;
    };
    if (book.style == PageStyle::AmsArticle || book.composition.is_some()) && movable(book, ps) {
        let Some(widened) = plan.fit_folios(ps, shaped, shapers, folios, geo) else {
            return false;
        };
        for (idx, slot, width) in widened {
            shaped[idx].reserved[slot].width = width;
        }
    }
    for ((widths, runs), p) in plan.widths.into_iter().zip(shaped).zip(ps) {
        let mut sum = 0u64;
        let g = &mut runs.glyphs;
        runs.hyphens.clear();
        for (i, advance) in widths.into_iter().enumerate() {
            sum += u64::from(advance);
            g.ends[i] = (sum as f64 / (1000. * f64::from(geo.scale))).round() as u64;
            let size = p.runs[runs.owners[i]].size.unwrap_or(book.settings.size);
            g.items[i].x_advance = advance as f32 * 0.001 / size;
        }
    }
    *layers = plan.layers;
    *pages = plan.pages;
    *rows = plan.rows;
    true
}
