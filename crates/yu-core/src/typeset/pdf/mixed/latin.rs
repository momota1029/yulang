//! TeX text metrics for the Latin Modern optical faces used by jsclasses,
//! Beamer and AMS articles. Shaping still owns clusters, ligatures, fallback and IDs.
//! A glyph's ink often extends a little below its TeX baseline. Using its
//! bounding box as the line depth moves a vertically centred frame.
use super::{Error, Glyphs, Paragraph};
use extended::Letter;
mod extended;
pub(super) mod ligatures;
mod lmodern;
mod protrusion;
mod widths;
const EM: f64 = 1_048_576.;

const MONO: usize = 22;
const SMALL_ROMAN: usize = MONO + 4;
const SMALL_BOLD: usize = SMALL_ROMAN + 2;

/// Index in the TS1 fraction block (slots 188 through 190).
pub(super) fn fraction(text: &str) -> Option<usize> {
    match text {
        "¼" => Some(0),
        "½" => Some(1),
        "¾" => Some(2),
        _ => None,
    }
}

/// The Computer Modern text companion stacks two small digits. A diagonal
/// OpenType fraction would overprint its neighbours in this box. Preserve
/// the single source cluster for selection and text extraction.
pub(super) struct StackedFraction<'a> {
    text: &'a str,
    digits: &'static str,
    slot: usize,
    width: f32,
    height: f32,
    depth: f32,
}

impl<'a> StackedFraction<'a> {
    pub(super) fn read(p: &Paragraph, slot: usize, text: &'a str) -> Option<Self> {
        let digits = ["14", "12", "34"][fraction(text)?];
        let face = metric_face(p, slot)?;
        let [w, h, d, _] = letter(p, face, text)?.metrics(face, false)?;
        // The 5pt optical design has the wider, heavier strokes of
        // the reduced figures. Keep the original face for styled text.
        let small = p.article_designs[0].or(p.composition.tiny_roman);
        let slot = if matches!(face, 2 | 4 | 6 | 12 | 13 | 16) {
            small.unwrap_or(slot)
        } else {
            slot
        };
        let [width, height, depth] = [w, h, d].map(|v| v as f32 / EM as f32);
        Some(Self {
            text,
            digits,
            slot,
            width,
            height,
            depth,
        })
    }

    pub(super) fn paint(
        &self,
        canvas: &mut dyn super::Page,
        shapers: &[super::Shaper<'_, '_>],
        at: super::Point,
        em: f32,
        ink: [u8; 3],
    ) -> Result<(), Error> {
        let (mut glyphs, _) = shapers[self.slot].label(self.digits)?;
        // txrfract.mf puts the rule midway between the TFM top and
        // bottom. Use the nominal advance, never adjacent xkanjiskip.
        let width = self.width * em;
        let axis = (self.height - self.depth) * 0.5;
        let rule = 0.04;
        let top = axis + 1.5 * rule;
        let size = em * (self.height - top) / 0.644;
        let [num, den] = glyphs.as_mut_slice() else {
            return Err(Error::Geometry);
        };
        for (glyph, shift) in [(num, top), (&mut *den, -self.depth)] {
            glyph.text_range = 0..self.text.len();
            glyph.x_offset = (width / size - glyph.x_advance) * 0.5;
            glyph.y_offset = shift * em / size;
            glyph.x_advance = 0.;
        }
        den.x_advance = width / size;
        canvas.text(at, &glyphs, self.slot, self.text, size, ink);
        canvas.rule(at.x, at.y - em * (axis + 0.5 * rule), width, em * rule, ink)
    }
}

// OT1 stores opening/closing quotation marks and dashes at the
// ligature slots of corresponding TeX inputs. Japanese punctuation
// keeps the JFM treatment when it encloses Japanese text.
fn mark(c: char) -> Option<u8> {
    Some(match c {
        '“' => 92,
        '”' => 34,
        '‘' => 96,
        '’' => 39,
        '–' => 123,
        '—' => 124,
        _ => return None,
    })
}

pub(super) fn western_mark(text: &str, pos: usize, c: char) -> bool {
    if mark(c).is_none() {
        return false;
    }
    let latin = |ch: char| ch.is_ascii_graphic() || super::spacing::western(ch);
    let before = || text[..pos].chars().next_back().is_some_and(latin);
    let after = || text[pos + c.len_utf8()..].chars().next().is_some_and(latin);
    match c {
        '“' | '‘' => after(),
        '”' | '’' => before(),
        _ => before() || after(),
    }
}

pub(super) fn is_mark(text: &str) -> bool {
    text.len() == 3 && text.chars().next().and_then(mark).is_some()
}

// TeX tests the last input character for a hyphen *before* packing a
// ligature (the wrapup macro in tex.web). With -- and --- this leaves
// one discretionary after the dash, never before it.
fn adjacent(c: char) -> bool {
    c.is_ascii_graphic() || super::spacing::western(c) || c == '\u{fffc}'
}

pub(super) fn before_dash(p: &Paragraph, end: usize) -> bool {
    let (left, right) = p.text.split_at(end);
    right.starts_with(['–', '—']) && left.ends_with(adjacent) && !p.script_mark_at(end)
}

pub(super) fn after_dash(p: &Paragraph, end: usize) -> bool {
    let (left, right) = p.text.split_at(end);
    left.strip_suffix(['–', '—'])
        .is_some_and(|s| s.ends_with(adjacent) && !p.script_mark_at(s.len()))
        && right.starts_with(adjacent)
}

#[test]
fn unspaced_western_ligatures_only_allow_a_break_after_the_dash() {
    for (a, mid, b) in [
        ("South", "–", "North"),
        ("2025", "–", "26"),
        ("café", "—", "a"),
        ("a", "—", "\u{fffc}"),
    ] {
        let mut p = Paragraph {
            text: format!("{a}{mid}{b}"),
            ..Paragraph::default()
        };
        assert!(before_dash(&p, a.len()));
        assert!(!after_dash(&p, a.len()));
        assert!(!before_dash(&p, a.len() + mid.len()));
        assert!(after_dash(&p, a.len() + mid.len()));
        if mid == "–" {
            p.script_signs.push(a.len());
            assert!(!before_dash(&p, a.len()));
            assert!(!after_dash(&p, a.len() + mid.len()));
        }
    }
    for (a, b) in [
        ("North-", "South"),
        ("East‐", "West"),
        ("x ", "—y"),
        ("a–", " b"),
        ("語", "—字"),
        ("a—", ""),
    ] {
        let p = Paragraph {
            text: format!("{a}{b}"),
            ..Paragraph::default()
        };
        assert!(!before_dash(&p, a.len()));
        assert!(!after_dash(&p, a.len()));
    }
}

pub(super) fn roman_code(text: &str) -> Option<u8> {
    code(2, text).filter(|&slot| slot != b' ')
}

fn code(face: usize, text: &str) -> Option<u8> {
    // OT1 typewriter deliberately has literal punctuation in place of
    // the roman ligatures and accents. Preserve a whole shaped cluster.
    if (MONO..SMALL_ROMAN).contains(&face) {
        return match text.as_bytes() {
            [n @ 32..=126] => Some(*n),
            [0xc2, 0xa0] => Some(b' '),
            _ => None,
        };
    }
    match text.as_bytes() {
        // A nonbreaking word space has the same natural width as an
        // ordinary space. Its UTF-8 range and line-break class stay intact.
        [0xc2, 0xa0] => Some(b' '),
        b"ff" => Some(11),
        b"fi" => Some(12),
        b"fl" => Some(13),
        b"ffi" => Some(14),
        b"ffl" => Some(15),
        [0xe2, 0x80, _] => mark(text.chars().next()?),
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

fn metric(lm: bool, face: usize, n: u8) -> Option<[i32; 3]> {
    let table = if lm { lmodern::LATIN } else { widths::LATIN };
    let row = table.get(face.checked_sub(2)?)?;
    let entry = row[column(n)];
    (entry[0] > 0).then_some(entry)
}

fn kern(lm: bool, face: usize, left: u8, right: u8) -> i32 {
    if lm {
        lmodern::kern(face, left, right)
    } else {
        widths::kern(face, left, right)
    }
}

/// amsart measures the list indent once, at the start of the document.
/// All markers used for that measurement consist of upright ASCII.
pub(super) fn marker_width(face: usize, text: &str, lm: bool) -> Option<f32> {
    let mut total = 0.;
    for c in text.bytes().filter(u8::is_ascii_graphic) {
        total += f64::from(metric(lm, face, c)?[0]) / EM;
    }
    Some(total as f32)
}

/// Width of the label box measured by \settowidth in jsclasses.
/// Include brackets, the Roman font's ligatures and its pair kerns. The
/// label is boxed, so its spaces take their natural width throughout.
pub(super) fn bibliography_width(face: usize, text: &str, lm: bool, em: f32, zw: f32) -> f32 {
    let mut total = 0.;
    let mut previous: Option<Letter> = None;
    let mut rest = text;
    let mut add = |cluster: &str| {
        let current = Letter::read(face, lm, cluster);
        if let Some(c) = current
            && let Some([width, ..]) = c.metrics(face, lm)
        {
            let kern = previous.map_or(0, |l| l.kern(face, lm, c));
            total += f64::from(width + kern) / EM * f64::from(em);
        } else {
            total += f64::from(zw);
        }
        previous = current;
    };
    add("[");
    while let Some(first) = rest.chars().next() {
        let n = if rest.starts_with("ffi") || rest.starts_with("ffl") {
            3
        } else if first == 'f' && rest[1..].starts_with(['f', 'i', 'l']) {
            2
        } else {
            first.len_utf8()
        };
        add(&rest[..n]);
        rest = &rest[n..];
    }
    add("]");
    total as f32
}

// Optional font families may be omitted independently. Translate only known
// slots so IPA, Beamer and symbol fonts never pick up a cmti metric.
pub(super) fn metric_face(p: &Paragraph, slot: usize) -> Option<usize> {
    if p.article_ink {
        let [five, six, bold, script] = p.article_designs;
        if Some(slot) == five {
            return Some(SMALL_ROMAN);
        }
        if Some(slot) == six {
            return Some(SMALL_ROMAN + 1);
        }
        if let Some(index @ 0..2) = bold.and_then(|first| slot.checked_sub(first)) {
            return Some(SMALL_BOLD + index);
        }
        if Some(slot) == script {
            return Some(SMALL_BOLD + 2);
        }
    }
    if let Some(family) = p.composition.mono
        && let Some(index @ 0..4) = slot.checked_sub(family.0)
    {
        return Some(MONO + index);
    }
    let last = if p.article_ink { 6 } else { 16 };
    if (2..=last).contains(&slot) || matches!(slot, 8..=15) {
        return Some(slot);
    }
    let index = slot.checked_sub(p.composition.italic?)?;
    (index < 5).then_some(17 + index)
}

pub(super) fn expandable(face: usize) -> bool {
    !(MONO..SMALL_ROMAN).contains(&face)
}

/// In 1/10000 em. Keep the right margin for a discretionary hyphen
/// separate from the original glyph at the same position.
pub(super) fn protrusion(face: usize, text: &str, em_bp: f64) -> [i16; 3] {
    let index = if (em_bp - 10.95 * 72. / 72.27).abs() < 0.002 {
        match face {
            2 => 31,
            3 => 32,
            5 => 33,
            20 => 34,
            24 => 35,
            10 => 36,
            _ => face,
        }
    } else {
        face
    };
    let margins = &protrusion::MARGINS[index - 2];
    let [left, right] = code(face, text).map_or([0, 0], |c| margins[column(c)]);
    [left, right, margins[column(b'-')][1]]
}

pub(super) fn math_margins(c: char, em_bp: f64) -> [i16; 2] {
    let pt = em_bp * 72.27 / 72.;
    let index = if (pt - 10.95).abs() < 0.002 {
        6
    } else if pt >= 11.5 {
        7
    } else {
        [5.5, 6.5, 7.5, 8.5, 9.5].partition_point(|&limit| pt >= limit)
    };
    if !c.is_ascii_graphic() {
        return "ΓΔΘΛΞΠΣΥΦΨΩ"
            .chars()
            .position(|letter| letter == c)
            .map_or([0; 2], |slot| protrusion::GREEK[index][slot]);
    }
    let face = [SMALL_ROMAN, SMALL_ROMAN + 1, 6, 4, 13, 2, 31, 12][index];
    protrusion::MARGINS[face - 2][column(c as u8)]
}

#[test]
fn protrusion_uses_the_requested_size_of_a_shared_design() {
    let pt = 72. / 72.27;
    assert_eq!(protrusion(2, "A", 10. * pt)[1], 380);
    assert_eq!(protrusion(2, "A", 10.95 * pt)[1], 370);
    assert_eq!(math_margins('1', 10. * pt), [500, 1000]);
    assert_eq!(math_margins('Γ', 10. * pt), [0, 940]);
    assert_eq!(math_margins('𝐴', 10. * pt), [0, 0]);
}

/// The folio and running title are shaped as labels, outside a paragraph.
/// Use the same TFM widths and pairs for positioning and centering. If
/// any cluster lacks a metric, retain the complete OpenType run.
pub(super) fn running(
    glyphs: &mut [super::KrillaGlyph],
    text: &str,
    slot: usize,
    design: u8,
    title: bool,
    lm: bool,
) -> Option<f32> {
    let face = match (slot, design) {
        (6, _) | (4, _) | (13, _) => slot,
        (_, 5) => SMALL_ROMAN,
        (_, 6) => SMALL_ROMAN + 1,
        (2 | 12, _) => slot,
        _ => return None,
    };
    fixed(glyphs, text, face, title, lm).map(|(width, _, _)| width)
}

// A running head and an \hbox in math both keep their natural width.
// For the latter we also need the TFM height and depth, particularly
// when the text sits inside \substack or under an operator.
fn fixed(
    glyphs: &mut [super::KrillaGlyph],
    text: &str,
    face: usize,
    title: bool,
    lm: bool,
) -> Option<(f32, i32, i32)> {
    let code_at = |g: &super::KrillaGlyph| Letter::read(face, lm, text.get(g.text_range.clone())?);
    let (mut up, mut down) = (0, 0);
    for g in glyphs.iter() {
        let [_, h, d, _] = code_at(g)?.metrics(face, lm)?;
        up = up.max(h);
        down = down.max(d);
    }
    let mut total = 0.;
    for i in 0..glyphs.len() {
        let c = code_at(&glyphs[i])?;
        let kern = glyphs
            .get(i + 1)
            .and_then(code_at)
            .map_or(0, |r| c.kern(face, lm, r));
        let mut width = f64::from(c.metrics(face, lm)?[0] + kern) / EM;
        // amsart applies \uppercasenonmath (and hence \@upprep) to
        // \shorttitle. Author surnames use ordinary uppercase spaces.
        if title && matches!(c, Letter::Plain(b' ')) {
            width *= 1.3;
        }
        glyphs[i].x_advance = width as f32;
        total += width;
    }
    Some((total as f32, up, down))
}

pub(super) fn roman_design(design: u8) -> Option<usize> {
    Some(match design {
        5 => SMALL_ROMAN,
        6 => SMALL_ROMAN + 1,
        7 => 6,
        8 => 4,
        9 => 13,
        10 | 11 => 2,
        12 => 12,
        _ => return None,
    })
}

// An ink bounding box overestimates the height of the 6pt digits.
// Use the same TFM advances and height as a script in a math label.
pub(super) fn script_height(
    glyphs: &mut [super::KrillaGlyph],
    text: &str,
    design: u8,
) -> Option<f32> {
    let (_, up, _) = fixed(glyphs, text, roman_design(design)?, false, false)?;
    Some((f64::from(up) / EM) as f32)
}

impl super::super::FormulaShaper<'_> {
    /// Shape text for an AMS math literal in the matching Latin Modern
    /// design. Unknown clusters retain the OpenType metrics of the whole run.
    pub fn measure_ams(
        &mut self,
        text: &str,
        design: u8,
        italic: bool,
    ) -> Result<super::super::FormulaText, Error> {
        let run = self.measure(text)?;
        Ok(run.ams_metrics(text, design, italic, false).unwrap_or(run))
    }
}

impl super::super::FormulaText {
    /// Reuse the shaped glyphs when switching between the OT1 and T1
    /// designs. The article can select its text family at evaluation time.
    pub fn ams_metrics(&self, text: &str, design: u8, italic: bool, modern: bool) -> Option<Self> {
        let face = match (italic, design) {
            (true, 5..=7) => 17,
            (true, 8) => 18,
            (true, 9) => 19,
            (true, 10 | 11) => 20,
            (true, 12) => 21,
            (false, d) => roman_design(d)?,
            _ => return None,
        };
        let mut glyphs = self.glyphs.clone();
        let (width, up, down) = fixed(&mut glyphs, text, face, false, modern)?;
        Some(Self {
            glyphs,
            width: (width * 1000.).round() as u64,
            up: (f64::from(up) * 1000. / EM).round() as u64,
            down: (f64::from(down) * 1000. / EM).round() as u64,
        })
    }
}

// LaTeX's nonfrenchspacing sfcode values. Closing punctuation retains
// the previous factor and an initial capital suppresses a sentence space.
pub(super) fn space_factor(before: &str) -> f64 {
    let mut chars = before
        .trim_end_matches([')', ']', '\'', '’', '”'])
        .chars()
        .rev();
    match chars.next() {
        Some('A'..='Z') => 0.999,
        Some(c @ ('.' | '?' | '!' | ':' | ';' | ',')) => {
            if matches!(
                chars.find(|ch| !matches!(ch, ')' | ']' | '\'' | '’' | '”')),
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

pub(super) fn paragraph_factor(p: &Paragraph, before: &str) -> f64 {
    // LaTeX boxes an unresolved number. Its question marks cannot
    // change the enclosing space factor, even inside \eqref parentheses.
    let last = before.trim_end_matches([')', ']', '\'', '’', '”']);
    // thebibliography resets the period's sfcode to 1000. Author
    // initials and an explicit control space suppress sentence spacing.
    if p.article_control_space == Some(before.len())
        || p.composition.hanging && last.ends_with('.')
        || last
            .strip_suffix("??")
            .is_some_and(|s| p.script_mark_at(s.len()))
    {
        1.
    } else {
        space_factor(before)
    }
}

pub(super) fn space(p: &Paragraph, slot: usize, before: &str) -> Option<[f64; 3]> {
    if p.composition.xe || p.slide_format.is_some_and(|style| !style.tex_spaces()) {
        return None;
    }
    let face = metric_face(p, slot)?;
    let spaces = if p.lmodern {
        lmodern::SPACE
    } else {
        widths::SPACE
    };
    let [stretch, shrink, extra] = spaces[face - 2].map(|n| f64::from(n) / EM);
    let factor = paragraph_factor(p, before);
    Some([
        stretch * factor,
        shrink / factor,
        if factor >= 2. { extra } else { 0. },
    ])
}

fn letter(p: &Paragraph, face: usize, text: &str) -> Option<Letter> {
    if text == "§" && !p.lmodern && p.script_signs.iter().any(|&i| p.text[i..].starts_with('§')) {
        return Letter::section(face, p.composition.large_section());
    }
    Letter::read(face, p.lmodern, text)
}

pub(super) fn natural_width(p: &Paragraph, face: usize, text: &str) -> Option<f64> {
    let symbol = letter(p, face, text)?;
    Some(f64::from(symbol.metrics(face, p.lmodern)?[0]) / EM)
}

pub(super) fn dimensions(p: &Paragraph, slot: usize, size: f32, text: &str) -> Option<(u64, u64)> {
    let face = metric_face(p, slot)?;
    let [_, up, down, _] = letter(p, face, text)?.metrics(face, p.lmodern)?;
    let scale = |n: i32| (f64::from(n) * f64::from(size) * 1000. / EM).round() as u64;
    Some((scale(up), scale(down)))
}

// LaTeX inserts \/ at the end of an italic span unless immediately
// followed by a period or a comma.
fn corrected(p: &Paragraph, face: usize, end: usize) -> bool {
    p.article_corrections.binary_search(&end).is_ok()
        || (17..MONO).contains(&face)
            && p.composition.italic_ends.binary_search(&end).is_ok()
            && !p.text[end..].starts_with(['.', ','])
}

/// An explicit italic correction immediately before pTeX's inter-script
/// glue is discarded when TeX breaks at that kern.
pub(super) fn trailing_correction(
    p: &Paragraph,
    slot: usize,
    range: std::ops::Range<usize>,
) -> f64 {
    if let Some(face) = metric_face(p, slot)
        && corrected(p, face, range.end)
        && let Some(c) = letter(p, face, &p.text[range])
        && let Some([_, _, _, correction]) = c.metrics(face, p.lmodern)
    {
        f64::from(correction) / EM
    } else {
        0.
    }
}

/// A discretionary replaces the next letter by a printed dash. The
/// original pair adjustment is part of the preceding glyph's advance.
pub(super) fn split_kern(p: &Paragraph, slot: usize, before: &str, after: &str) -> f64 {
    if let Some(face) = metric_face(p, slot)
        && let Some(left) = Letter::read(face, p.lmodern, before)
        && let Some(right) = Letter::read(face, p.lmodern, after)
    {
        let pair = |r| left.kern(face, p.lmodern, r);
        f64::from(pair(Letter::Plain(b'-')) - pair(right)) / EM
    } else {
        0.
    }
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
    let marker = p.slide_format.and_then(|f| {
        let width = f.symbol_advance?;
        p.text[run.start..]
            .starts_with(['▶', '•'])
            .then_some((f, width))
    });
    if face.is_none() && marker.is_none() && p.marks.is_none() {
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
        if let Some(width) = p.marks.as_ref().and_then(|m| m.advance(&range, run.size?)) {
            advance = width;
            if let Some((_, offset)) = p.marks.as_ref().and_then(|m| m.title_symbol(range.start)) {
                g.items[i].x_offset += offset;
            }
        } else if let Some((style, width)) = marker
            && matches!(text, "▶" | "•")
            && p.text[..range.start].trim().is_empty()
        {
            // beamerinnerthemedefault raises the AMS marker by 1.25pt,
            // and by 1.5pt for subitems.
            if text == "▶"
                && let Some(size) = run.size
            {
                g.items[i].y_offset += style.marker_raise() * (72. / 72.27) / size;
            }
            advance = width;
        } else if !adjacent
            && let Some(face) = face
            && let Some(c) = letter(p, face, text)
            && let Some([width, _, _, correction]) = c.metrics(face, p.lmodern)
        {
            let kern = g
                .items
                .get(i + 1)
                .and_then(|next| Letter::read(face, p.lmodern, &p.text[next.text_range.clone()]))
                .map_or(0, |right| c.kern(face, p.lmodern, right));
            let italic = if corrected(p, face, range.end) {
                correction
            } else {
                0
            };
            advance = f64::from(width + kern + italic) / EM;
            if matches!(c, Letter::Plain(b' ')) && p.article_title {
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

#[test]
fn text_fractions_use_the_companion_of_the_selected_family() {
    let mut p = Paragraph::default();
    for text in ["¼", "½", "¾"] {
        p.lmodern = false;
        assert_eq!(natural_width(&p, 2, text), Some(465920. / EM));
        assert_eq!(
            Letter::read(2, false, text).unwrap().metrics(2, false),
            Some([465920, 786240, 203840, 0])
        );
        p.lmodern = true;
        assert_eq!(natural_width(&p, 2, text), Some(865075. / EM));
    }
    assert_eq!(fraction("1/2"), None);
    assert_eq!(fraction("½a"), None);
}

#[test]
fn ams_optical_metrics_follow_optional_slots() {
    let mut p = Paragraph::default();
    p.article_fonts(
        super::SlideFonts {
            tiny_roman: Some(31),
            footnote_roman: Some(32),
            small_bold: Some(52),
            script_bold: Some(61),
            italic: Some(33),
            ..Default::default()
        },
        false,
    );
    for (slot, face) in [
        (31, 26),
        (32, 27),
        (33, 17),
        (52, 28),
        (53, 29),
        (61, 30),
        (14, 14),
        (9, 9),
        (8, 8),
        (11, 11),
    ] {
        assert_eq!(metric_face(&p, slot), Some(face));
        assert!(metric(false, face, b'A').is_some());
        assert!(metric(true, face, b'A').is_some());
    }
    assert_eq!(metric_face(&p, 54), None);
    assert_ne!(metric(false, 30, b'A'), metric(false, 3, b'A'));
    assert_ne!(
        protrusion(30, "A", 7. * 72. / 72.27),
        protrusion(2, "A", 10.95 * 72. / 72.27)
    );
    assert_ne!(metric(false, 14, b'W'), metric(false, 10, b'W'));
    assert!(code(26, "fi").is_some());
    assert_ne!(metric(false, 26, b'A'), metric(false, 6, b'A'));
}

#[test]
fn the_tw_pair_depends_on_the_text_metrics_but_spaces_never_kern() {
    assert_eq!(kern(false, 2, b'T', b'w'), 0);
    assert_eq!(kern(true, 2, b'T', b'w'), -87381);
    for lm in [false, true] {
        for c in [b'L', b'l'] {
            assert_eq!(kern(lm, 2, b' ', c), 0);
            assert_eq!(kern(lm, 2, c, b' '), 0);
        }
    }
    assert_eq!(metric(true, 2, 32).unwrap()[0], 349525);
}

#[test]
fn roman_quotes_take_the_font_metrics_only_in_western_text() {
    assert!(western_mark("“Word", 0, '“'));
    assert!(western_mark("p.”", 2, '”'));
    assert!(!western_mark("“引用”", 0, '“'));
    assert!(western_mark("2–5", 1, '–'));
    assert_eq!(space_factor("“Word.”"), 3.);
    assert_eq!(space_factor("“A.”"), 1.);
    for (text, n) in [
        ("“", 92),
        ("”", 34),
        ("‘", 96),
        ("’", 39),
        ("–", 123),
        ("—", 124),
    ] {
        assert_eq!(code(2, text), Some(n));
        assert_eq!(code(MONO, text), None);
        assert!(metric(false, 2, n).is_some());
    }
}

#[test]
fn optional_typewriter_faces_use_their_own_punctuation_and_depths() {
    let mut p = Paragraph::default();
    assert_eq!(dimensions(&p, 35, 12., "p"), None);
    p.composition.mono = Some(super::Typewriter(32));
    // cmtt12 has 2/9 em of depth on a descender, 1/12 em on a slash.
    assert_eq!(dimensions(&p, 35, 12., "p").unwrap().1, 2667);
    assert_eq!(dimensions(&p, 35, 12., "/").unwrap().1, 1000);
    assert!(dimensions(&p, 32, 8., "_").is_some());
    assert!(dimensions(&p, 32, 8., "ff").is_none());
    assert!(dimensions(&p, 36, 8., "p").is_none());
    assert!(dimensions(&p, 2, 10., "ff").is_some());
}

#[test]
fn a_shared_tfms_kerning_program_takes_its_first_match() {
    // CMR10 contains more than one entry for these pairs. The log for
    // "ka va" shows -0.55556 pt in both places at 10 pt.
    for c in [b'k', b'v'] {
        assert_eq!(widths::kern(2, c, b'a'), -58254);
    }
}

#[test]
fn unresolved_numbers_do_not_end_a_sentence() {
    let mut p = Paragraph::default();
    assert_eq!(paragraph_factor(&p, "Why??"), 3.);
    p.script_signs.push(1);
    assert_eq!(paragraph_factor(&p, "(??)"), 1.);
    assert_eq!(paragraph_factor(&p, "(??)."), 3.);
    assert_eq!(paragraph_factor(&p, "X??"), 1.);
    assert_eq!(paragraph_factor(&p, "X?? why??"), 3.);
}

#[test]
fn bibliography_periods_keep_a_normal_word_space() {
    let mut p = Paragraph::default();
    let normal = space(&p, 2, "the").unwrap();
    assert!(space(&p, 2, "ed.").unwrap()[2] > 0.);
    p.composition.hanging = true;
    assert_eq!(space(&p, 2, "ed.").unwrap(), normal);
    assert_eq!(space(&p, 2, "(ed.)").unwrap(), normal);
    assert!(space(&p, 2, "why?").unwrap()[2] > 0.);
}
