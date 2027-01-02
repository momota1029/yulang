//! TeX paragraph composition for AMS, mixed Japanese and Latin paragraphs.
//!
//! upjisr-h/uprml-h use half-width punctuation with inter-character
//! glue, not the font's optional proportional kerning. In particular
//! type 2 (comma) can shrink before a letter; type 4 (full stop) cannot.
//! Keep the shared shaper's clusters and legal break points.
mod identifiers;
mod mincho;
mod optical;
pub(super) mod optimum;

use super::super::book::{LineSettings, Overfull};
use super::super::{Glyphs, Hyphenation, KrillaGlyph, glue::english, spacing::western, typeset};
use super::{Alignment, Content, Paragraph};
use std::ops::{Add, Sub};
use typeset::{Line, Piece};

#[derive(Copy, Clone, Debug, PartialEq)]
enum Kind {
    Ja,
    Open,
    Close,
    Dot,
    Terminal,
    Mid,
    Dash,
    Half,
    Latin,
    NoteMark,
    Space,
    Object,
    Other,
}
use Kind::*;

// jsclasses keeps pTeX's directional xspcode for punctuation. For
// example, (付録A) gets inter-script glue before A, not after '('.
pub(super) fn xspace(c: char, before: bool) -> bool {
    match c {
        '(' | '[' | '`' => before,
        ')' | ']' | '\'' | ',' | '.' | ':' | ';' => !before,
        '+' | '%' | '§' => true,
        _ => western(c),
    }
}

pub(in super::super) fn js_prose(p: &Paragraph) -> bool {
    p.composition.js_text
        && p.slide.is_none()
        && matches!(
            p.composition.role,
            super::Role::Body
                | super::Role::Statement
                | super::Role::Summary
                | super::Role::SummaryColumn
        )
        && p.composition.cell.is_none()
        && p.composition.listing_line.is_none()
}

pub(in super::super) fn ideographic(text: &str) -> bool {
    kind(text).japanese()
}

// Unicode suppresses the break between HY and NU. In roman TeX
// prose the hyphen in AB-123 still inserts an empty discretionary.
// Do not split a signed number, a boxed label, code, or a URL.
fn numeric_suffix(p: &Paragraph, at: usize, run: &super::super::runs::Run) -> bool {
    !run.typewriter()
        && !run.boxed_reference()
        && p.text[..at].ends_with(|c: char| c.is_ascii_alphanumeric())
        && super::super::latin::metric_face(p, run.face)
            .is_some_and(super::super::latin::expandable)
        && !p
            .references
            .get(p.references.partition_point(|(range, _)| range.end <= at))
            .is_some_and(|(range, _)| range.contains(&at))
}

#[test]
fn digit_suffix_excludes_signed_values_and_link_or_code_spans() {
    use crate::typeset::pdf::mixed::Hyperlink;
    let mut p = Paragraph::default();
    p.styled_text("AB-123", 2, None);
    assert!(numeric_suffix(&p, 2, &p.runs[0]));
    assert!(p.link_from(0, Hyperlink::Web("https://example.org/AB-123".into())));
    assert!(!numeric_suffix(&p, 2, &p.runs[0]));
    let mut code = Paragraph::default();
    code.styled_text("AB-123", 2, None);
    code.typewriter_from(0);
    assert!(!numeric_suffix(&code, 2, &code.runs[0]));
    let mut signed = Paragraph::default();
    signed.styled_text("-123, -456, (-7)", 2, None);
    for (at, _) in signed.text.match_indices('-') {
        assert!(!numeric_suffix(&signed, at, &signed.runs[0]));
    }
}

fn kind(s: &str) -> Kind {
    let Some(c) = s.chars().next() else {
        return Other;
    };
    if "«‘“〈〈《「『【〔〖〘〚〝（［｛｟".contains(c) {
        Open
    } else if "»’”〉、〉》」』】〕〗〙〛〞〟），］｝｠".contains(c) {
        Close
    } else if "·・：；".contains(c) {
        Mid
    } else if "。．".contains(c) {
        Dot
    } else if "—―‥…".contains(c) {
        Dash
    } else if ('\u{ff61}'..='\u{ff9f}').contains(&c) {
        Half
    } else if matches!(c,'\u{3000}'..='\u{30ff}'|'\u{3400}'..='\u{9fff}'|'\u{f900}'..='\u{faff}'|'\u{ff01}'..='\u{ff60}'|'\u{20000}'..='\u{323af}')
    {
        Ja
    } else if western(c) || matches!(c, '+' | '%' | '(' | ')') {
        Latin
    } else if matches!(c, ' ' | '\u{a0}') {
        Space
    } else {
        Other
    }
}

#[derive(Clone, Copy, Default, Debug)]
struct SpaceBox {
    width: f64,
    stretch: f64,
    shrink: f64,
}
impl Add for SpaceBox {
    type Output = Self;
    fn add(self, b: Self) -> Self {
        Self {
            width: self.width + b.width,
            stretch: self.stretch + b.stretch,
            shrink: self.shrink + b.shrink,
        }
    }
}
impl Sub for SpaceBox {
    type Output = Self;
    fn sub(self, b: Self) -> Self {
        Self {
            width: self.width - b.width,
            stretch: self.stretch - b.stretch,
            shrink: self.shrink - b.shrink,
        }
    }
}
impl SpaceBox {
    fn at(self, ratio: f64) -> f64 {
        self.width
            + ratio
                * if ratio < 0. {
                    self.shrink
                } else {
                    self.stretch
                }
    }
}

impl Kind {
    fn japanese(self) -> bool {
        matches!(self, Ja | Open | Close | Dot | Terminal | Mid | Dash | Half)
    }
    fn offset(self) -> f32 {
        match self {
            Open => -0.5,
            Mid => -0.25,
            _ => 0.,
        }
    }
    // LuaTeX-ja's default inter-character skips in a Beamer frame
    // are fixed TeX points. Punctuation adds its own half-em bearings.
    fn luatexja(self, left: Self, zw: f64, pt: f64) -> SpaceBox {
        match (left, self) {
            (Ja | Half | Dash, Latin | Object) | (Latin | Object, Ja | Half | Dash) => SpaceBox {
                width: zw * 0.25,
                stretch: pt,
                shrink: pt,
            },
            (Dot, Ja | Open | Dash | Half | Space | Object | Latin) => SpaceBox {
                width: zw * 0.5,
                stretch: 0.4 * pt,
                shrink: zw * 0.5,
            },
            (Dash, Dash) => SpaceBox::default(),
            _ => {
                let mut glue = self.before(left, zw, zw);
                if glue.width == 0. && left.japanese() && self.japanese() {
                    glue.stretch = pt * 0.4;
                    glue.shrink = pt * 0.5;
                }
                glue
            }
        }
    }
    fn before(self, left: Self, zw: f64, quad: f64) -> SpaceBox {
        let jfm = |width, shrink| SpaceBox {
            width: zw * width,
            shrink: zw * shrink,
            stretch: 0.,
        };
        match (left, self) {
            (Ja | Half | Dash, Latin | Object) | (Latin | Object, Ja | Half | Dash) => SpaceBox {
                width: quad * 0.25,
                stretch: quad * 0.15,
                shrink: quad * 0.06,
            },
            (Ja | Half | Dash, Open) | (Close, Ja | Open | Dash | Half) => jfm(0.5, 0.5),
            (Mid, Mid) => jfm(0.5, 0.25),
            (Dot, Mid) => jfm(0.75, 0.25),
            (Mid, _) if self.japanese() => jfm(0.25, 0.25),
            (_, Mid) if left.japanese() => jfm(0.25, 0.25),
            (Dot, Space | Object | Latin) => jfm(0.5, 0.),
            (Close, Space | Object | Latin) => jfm(0.5, 0.5),
            (Dot, Ja | Open | Dash | Half) => jfm(0.5, 0.),
            (Dash, Dash) => SpaceBox::default(),
            _ if left.japanese() && self.japanese() => SpaceBox {
                width: 0.,
                stretch: 0.1 * zw,
                shrink: 0.01 * zw,
            },
            _ => SpaceBox::default(),
        }
    }
}

// A punctuation bearing at a Latin boundary is part of the JFM.
// In upTeX an explicit skip also leaves the adjacent bearings intact.
// LuaTeX-ja keeps the skip alone. At a paragraph edge there is no
// preceding character or skip, so an opening bracket stays half width.
fn boundary(
    left: Kind,
    right: Kind,
    zw: f64,
    quad: f64,
    lua: bool,
    before_skip: bool,
    after_skip: bool,
) -> Option<SpaceBox> {
    let jfm = |width: f64| SpaceBox {
        width: zw * width,
        shrink: zw * width,
        stretch: 0.,
    };
    Some(match (left, right) {
        (Latin | Object, Open) if !lua => jfm(0.5),
        (Latin | Object, Mid) | (Mid, Latin | Object) => jfm(0.25),
        (_, Open) if after_skip && !lua => jfm(0.5),
        (_, Mid) if after_skip && !lua => jfm(0.25),
        (Close | Dot, _) if before_skip => {
            let mut glue = jfm(if lua { 0. } else { 0.5 });
            if left == Dot {
                glue.shrink = 0.;
            }
            glue
        }
        (Mid, _) if before_skip && !lua => jfm(0.25),
        (Terminal, Ja | Half | Latin | Object) if lua => jfm(0.5),
        (Terminal, Terminal) | (Latin | Object, Terminal) => SpaceBox::default(),
        (Terminal, _) => right.before(Ja, zw, quad),
        (_, Terminal) => Ja.before(left, zw, quad),
        _ => return None,
    })
}

struct Metric {
    penalty: f64,
    class: Kind,
    offset: f32,
    before: SpaceBox,
    after: SpaceBox,
    sum: SpaceBox,
}

// amsart.cls defines ~ as \unskip\nobreak\ \ignorespaces. An
// ordinary blank on either side (including a folded source newline)
// therefore neither adds glue nor offers a line break. Keep the byte
// ranges for links and selection. The last tie supplies the one glue.
struct Tie {
    start: usize,
    keep: usize,
    end: usize,
}

fn joined_ties(p: &Paragraph) -> Vec<Tie> {
    let mut ties = Vec::new();
    if !p.article_ink {
        return ties;
    }
    let mut tail = p.text.as_str();
    while let Some(i) = tail.find('\u{a0}') {
        // \space is protected against trimming at paragraph edges,
        // but each occurrence contributes its own glue, unlike ~.
        let byte = p.text.len() - tail.len() + i;
        if p.script_mark_at(byte) {
            tail = &tail[i + '\u{a0}'.len_utf8()..];
            continue;
        }
        let start = p.text.len() - tail.len() + tail[..i].trim_end_matches(' ').len();
        let run = &tail[i..];
        tail = run
            .char_indices()
            .find_map(|(j, c)| {
                (c != ' ' && (c != '\u{a0}' || p.script_mark_at(byte + j))).then(|| &run[j..])
            })
            .unwrap_or("");
        let end = p.text.len() - tail.len();
        if end - start > '\u{a0}'.len_utf8() {
            let keep = start + p.text[start..end].trim_end_matches(' ').len() - '\u{a0}'.len_utf8();
            ties.push(Tie { start, keep, end });
        }
    }
    ties
}

#[test]
fn explicit_word_spaces_do_not_collapse_into_ams_ties() {
    let mut p = Paragraph {
        article_ink: true,
        ..Paragraph::default()
    };
    p.text("A\u{a0}");
    for _ in 0..2 {
        p.mark_script_sign();
        p.text("\u{a0}");
    }
    p.text("\u{a0}B");
    assert!(joined_ties(&p).is_empty());
}

#[test]
fn only_ams_joins_blanks_adjacent_to_a_tie() {
    let mut p = Paragraph {
        text: "α\u{a0}1 B \u{a0}2 C\u{a0} \u{a0} 3 D\u{a0}\nE".into(),
        ..Paragraph::default()
    };
    assert!(joined_ties(&p).is_empty());
    p.article_ink = true;
    let ties = joined_ties(&p);
    assert_eq!(ties.len(), 2);
    assert_eq!(&p.text[ties[0].start..ties[0].end], " \u{a0}");
    assert_eq!(&p.text[ties[1].start..ties[1].end], "\u{a0} \u{a0} ");
    assert_eq!(&p.text[ties[1].keep..ties[1].end], "\u{a0} ");
}

// The three U+3000 separators are editable fallbacks. Use them as tab
// stops only on marked makebox rows. Do not draw over a wide formula:
// if the cells cannot fit, use ordinary paragraph breaking.
fn set_index_columns(
    metrics: &mut [Metric],
    stops: [usize; 3],
    tabs: [u16; 3],
    width: u32,
    quad: f64,
) {
    let width = f64::from(width);
    let [a, b, c] = stops;
    let [page, math, tail] = tabs.map(|v| f64::from(v) / 1000.);
    let length = |start, end| {
        metrics[start..end]
            .iter()
            .map(|m| m.before.width + m.after.width)
            .sum::<f64>()
    };
    let first = length(0, a);
    let second = length(a + 1, b);
    let third = length(b + 1, c);
    let last = length(c + 1, metrics.len());
    let gaps = if page > 0. {
        let left = (width * page).max(first);
        let middle = (width * (page + math)).max(left + second);
        [
            left - first,
            middle - left - second,
            width - middle - third - last,
        ]
    } else {
        let middle = (width * math).max(first);
        let pad = quad + (tail * quad - last).max(0.);
        [
            middle - first,
            width - middle - second - third - last - pad,
            pad,
        ]
    };
    if gaps.iter().any(|&n| n < 0.) {
        return;
    }
    for (idx, width) in stops.into_iter().zip(gaps) {
        metrics[idx].after = SpaceBox {
            width,
            ..SpaceBox::default()
        };
    }
    accumulate(metrics);
}

fn accumulate(metrics: &mut [Metric]) {
    let mut sum = SpaceBox::default();
    for m in metrics {
        sum = sum + m.before + m.after;
        m.sum = sum;
    }
}

#[derive(Default)]
struct Boundary {
    math_margin: Option<u32>,
    trim: f64,
    visible: usize,
    end: usize,
    byte: usize,
    visible_byte: usize,
    hard: bool,
    hyphenated: bool,
    dash: Option<english::Dash>,
}

// Merge the dictionary's ordered byte offsets with the line ends
// already supplied by the text and math shapers. A discretionary
// hyphen has no source bytes. It is painted only at a selected cut.
fn add_discretionaries(
    points: &mut Vec<Boundary>,
    cuts: Vec<(usize, usize, english::Dash)>,
    split_kern: impl Fn(usize) -> f64,
) {
    if cuts.is_empty() {
        return;
    }
    let mut out = Vec::with_capacity(points.len() + cuts.len());
    let mut cuts = cuts.into_iter().peekable();
    let mut start = 0;
    for point in points.drain(..) {
        while let Some((byte, at, dash)) = cuts.next_if(|&(byte, _, _)| byte < point.byte) {
            if byte > start && byte < point.visible_byte {
                out.push(Boundary {
                    math_margin: None,
                    end: at,
                    visible: at,
                    trim: -f64::from(dash.width) - split_kern(at),
                    byte,
                    visible_byte: byte,
                    hard: false,
                    hyphenated: true,
                    dash: Some(dash),
                });
            }
        }
        start = point.byte;
        out.push(point);
    }
    *points = out;
}

#[derive(Clone, Copy)]
struct Choice {
    cost: f64,
    next: usize,
    ratio: f64,
    columns: u32,
}

#[derive(Clone, Copy)]
struct Pass {
    final_extra: u32,
    tolerance: f64,
    extra: f64,
    overhang: f64,
    add_hyphens: bool,
}

// TeX subtracts the square of a negative penalty. A forbidden cut
// must never win by trading against a still larger demerit elsewhere.
fn break_cost(penalty: i32) -> f64 {
    if penalty >= 10_000 {
        f64::INFINITY
    } else {
        f64::from(penalty) * f64::from(penalty.abs())
    }
}

#[allow(clippy::too_many_arguments)]
fn choose(
    points: &[Boundary],
    metrics: &[Metric],
    optics: &optical::Optics,
    first: u32,
    width: u32,
    correction: [f64; 2],
    p: &Paragraph,
    pass: Pass,
    settings: LineSettings,
    division_limit: u32,
    checks: &mut usize,
) -> Option<Vec<Choice>> {
    let justify = p.block.align == Alignment::Justify;
    // Paragraph columns with explicit left, right or center alignment
    // use infinite margin stretch too. A short line costs less than
    // splitting an inline formula at a relation to fill that margin.
    // jsclasses sets parts, chapters and sections with raggedright
    // (centering for a book part or a document title). Subsections keep the normal skips.
    let ragged_heading = p.composition.enabled
        && !p.composition.xe
        && matches!(
            p.composition.role,
            super::Role::Title | super::Role::Part | super::Role::Chapter | super::Role::Section
        );
    let ragged = (ragged_heading
        || p.slide_format.is_some()
        || p.composition.cell.is_some()
        || p.composition.hanging
        || p.article_ink)
        && !justify;
    let n = points.len() - 1;
    let mut choices = vec![
        Choice {
            cost: f64::INFINITY,
            next: n,
            ratio: 0.,
            columns: 0
        };
        n + 1
    ];
    choices[n].cost = 0.;
    // For ragged text a single suffix cost per breakpoint is enough.
    // Justification needs the prefix cost of each feasible line fitness.
    let mut paths = justify.then(|| optimum::Paths::new(n + 1));
    let mut reachable = 0;
    for index in 0..n {
        let i = if justify { index } else { n - index - 1 };
        let parents = paths.as_ref().map(|p| p.parents(i, settings.adjacent));
        if parents.is_some_and(|p| !p[0].0.is_finite()) {
            continue;
        }
        let divided = paths
            .as_ref()
            .and_then(|paths| paths.divided_parents(i, settings.adjacent, division_limit));
        let a = points[i].end;
        let room = f64::from(if i == 0 { first } else { width });
        let available = (room + correction[usize::from(i != 0)]).max(1.);
        let left = metrics.get(a)?;
        let start = left.sum - left.after;
        for j in i + 1..=n {
            *checks = checks.checked_sub(1)?;
            let b = points[j].visible;
            if a >= b {
                continue;
            }
            let split = points[j].dash.is_some()
                || points[j].hyphenated
                    && (super::super::runs::continues_word(&p.text, points[j].byte)
                        || super::super::latin::after_dash(p, points[j].byte));
            let prior = if split { divided.or(parents) } else { parents };
            if prior.is_some_and(|p| !p[0].0.is_finite()) {
                continue;
            }
            // TeX does not even try an infinite penalty. In particular
            // it cannot be selected as the last active break below.
            if !points[j].hard
                && j < n
                && !points[j].hyphenated
                && metrics
                    .get(points[j].end)
                    .is_some_and(|m| m.penalty.is_infinite())
            {
                continue;
            }
            let mut total = metrics[b - 1].sum - start;
            total.width -= points[j].trim;
            let extra = if j == n { pass.final_extra } else { 0 };
            let slack = available + f64::from(extra) - total.width;
            let slack = optics
                .line(a, &points[j])
                .map_or(slack, |m| m.shortfall(slack, j == n));
            let overflow = -slack - total.shrink;
            if overflow > 0.001 {
                // WEB "Prepare to deactivate node r". The last possible
                // start is lost if its first overfull end is discarded.
                // Do not charge *any* additional cost (including fitness).
                // Only the last bounded pass can borrow paper, and
                // only after a complete inline formula. A dash and a
                // math-internal cut never receive this allowance.
                let overhang = if pass.overhang > 0. {
                    points[j].math_margin.map_or(pass.overhang, f64::from)
                } else {
                    0.
                };
                if justify
                    && i == reachable
                    && overflow <= overhang
                    && (points[j].dash.is_none()
                        || p.composition.enabled
                        || pass.overhang.is_infinite())
                {
                    let (cost, previous) = paths.as_ref()?.eligible(
                        i,
                        0,
                        if split { division_limit } else { u32::MAX },
                    )[0];
                    if cost.is_finite() {
                        paths.as_mut()?.extend(
                            i,
                            0,
                            previous,
                            split,
                            Choice {
                                cost,
                                next: j,
                                ratio: -1.,
                                columns: room as u32,
                            },
                        );
                        reachable = j;
                        break;
                    }
                }
                // When a word continues, the hyphen is absent. The
                // following opportunity might still fit without it.
                if points[j].dash.is_some() {
                    continue;
                }
                break;
            }
            let hard = points[j].hard;
            let ratio = if slack < -0.001 {
                slack / total.shrink
            } else if hard || j == n || !justify {
                0.
            } else if total.stretch > 0.001 {
                slack / total.stretch
            } else {
                0.
            };
            if !ratio.is_finite() || ratio < -1.0001 {
                continue;
            }
            let badness = if hard && slack >= 0. {
                0.
            } else if ragged {
                // A ragged margin can absorb all positive slack.
                // Short lines have no badness. Squeezing punctuation into
                // the margin still incurs TeX's ordinary shrink demerits.
                optimum::badness((-ratio).max(0.))
            } else if !justify {
                1000. * (slack / available).max(0.)
            } else if pass.extra > 0. && slack > 0.001 && j < n {
                // Only the search gets extra stretch. The output uses
                // the selected line's real interword glue.
                optimum::badness(slack / (total.stretch + pass.extra))
            } else if slack > 0.001 && total.stretch <= 0.001 {
                10_000.
            } else {
                optimum::badness(ratio)
            };
            if badness > pass.tolerance {
                if hard {
                    break;
                }
                continue;
            }
            // TeX packs a justified line with all the available stretch,
            // even a very loose line selected with \sloppy. The single
            // glyph check below still rejects spurious breaks.
            let ratio = if justify && (p.article_ink || p.composition.ptex_article) {
                ratio
            } else {
                ratio.min(2.5)
            };
            let fit = optimum::fitness(ratio, badness);
            let (prior, previous) = prior.map_or((choices[j].cost, 0), |p| p[fit]);
            // WEB section "Compute the demerits". Saturate the base
            // square before adding break and consecutive-line costs.
            let mut cost = (f64::from(settings.line) + badness).powi(2).min(1e8) + prior;
            if points[j].hyphenated {
                cost += break_cost(if points[j].dash.is_some() {
                    settings.hyphen
                } else {
                    settings.explicit_hyphen
                });
                if points[i].hyphenated {
                    cost += f64::from(settings.double_hyphen);
                }
            } else if !hard && let Some(next) = metrics.get(points[j].end) {
                cost += next.penalty;
            }
            // LaTeX zeroes finalhyphendemerits in centering and both
            // ragged declarations. Title and author are centered lists.
            if j == n && points[i].hyphenated && !ragged {
                cost += f64::from(settings.final_hyphen);
            }
            if !hard && b == a + 1 && slack > 0.5 * available {
                cost += 1e8;
            }
            if i > 0
                && j == n
                && !(ragged && p.composition.xe)
                // array.sty's final strut ends the p-column paragraph
                // with a rule. pTeX no longer sees a lone final ideograph.
                && !p.composition.cell.is_some_and(|c| c.final_strut)
                && matches!(left.class, Ja | Half)
                && (b == a + 1 || b == a + 2 && matches!(metrics[b - 1].class, Dot | Close))
            {
                // pTeX's jcharwidowpenalty discourages a final line
                // with just one ideograph and a closing punctuation mark.
                // pTeX inserts that penalty before \mathoff or the
                // italic correction at the end of \texttt. The break
                // at the following xkanjiskip still costs zero.
                // An ordinary space following $...$ is discarded at a
                // cut. Look back from the last visible byte, otherwise
                // the space hides the same unpenalized mathoff break.
                let byte = points[i].visible_byte;
                let previous = p.runs.partition_point(|run| run.start < byte);
                let free_break =
                    !p.composition.xe && p.composition.lua_skip.is_none() && previous > 0 && {
                        let run = &p.runs[previous - 1];
                        p.composition.enabled && matches!(run.content, Content::Object(_))
                            || byte == points[i].byte
                                && run.typewriter()
                                && p.text
                                    .as_bytes()
                                    .get(byte.saturating_sub(1))
                                    .is_some_and(u8::is_ascii_alphabetic)
                    };
                if !free_break {
                    cost += 500. * 500.;
                }
            }
            if !hard && matches!(metrics[b - 1].class, Open) {
                cost += 1e8;
            }
            if !hard
                && matches!(
                    metrics.get(points[j].end).map(|m| m.class),
                    Some(Dot | Close | Mid)
                )
            {
                cost += 1e8;
            }
            let line = || Choice {
                cost,
                next: j,
                ratio,
                columns: total.at(ratio).round().clamp(0., room + f64::from(extra)) as u32,
            };
            if let Some(paths) = &mut paths {
                paths.extend(i, fit, previous, split, line());
                if cost.is_finite() {
                    reachable = reachable.max(j);
                }
            } else if cost.is_finite()
                && (cost < choices[i].cost || ragged && cost == choices[i].cost)
            {
                choices[i] = line();
            }
            if hard {
                break;
            }
        }
    }
    if let Some(paths) = paths {
        paths.finish(&mut choices)?;
    }
    choices[0].cost.is_finite().then_some(choices)
}

#[test]
fn ptex_article_packs_loose_references_and_penalizes_dash_breaks() {
    use crate::typeset::pdf::mixed::English;
    use krilla::text::GlyphId;
    let first_line = |text: &str, room: u32| {
        let mut p = Paragraph::default();
        p.block.align = Alignment::Justify;
        p.composition.enabled = true;
        p.composition.ptex_article = true;
        p.composition.bib_label = Some(("1".into(), 1));
        p.english = Some(English { hyphenation: None }.into());
        p.styled_text(text, 2, None);
        let mut g = Glyphs::default();
        let mut pieces = typeset::measure(text, 0, 10000, 50, true, &mut |_, start, s| {
            for (i, c) in s.char_indices() {
                g.items.push(KrillaGlyph::new(
                    GlyphId::new(1),
                    0.2,
                    0.,
                    0.,
                    0.,
                    start + i..start + i + c.len_utf8(),
                    None,
                ));
                g.ends.push(20 * g.items.len() as u64);
            }
            Ok::<_, typeset::Error>(typeset::Advance::plain(s.chars().count() * 20))
        })
        .unwrap();
        super::super::glue::join(&mut pieces, |end| super::super::latin::before_dash(&p, end));
        let owners = vec![0; g.items.len()];
        let rows = layout(
            &p,
            &[],
            &mut g,
            &owners,
            &mut [],
            &mut vec![],
            &[],
            |_| 100.,
            &pieces,
            room,
            room,
            [0.; 2],
            0,
            None,
            1.,
            1.,
            0.,
            Default::default(),
            Default::default(),
            u32::MAX,
            &mut vec![],
        )
        .unwrap();
        let end = rows.lines[0].visible_end;
        (end, g.ends[text[..end].chars().count() - 1])
    };
    // One interword space stretches to fill 60 units of slack in \sloppy.
    assert_eq!(first_line("A B CCCCC", 120), (3, 120));
    // The ligature fits at the right edge, but breaking there costs more
    // than stretching the five preceding spaces.
    assert_eq!(first_line("A A A A A A B–CCCC DDDD", 280).0, 11);
}

/// Return None before changing any glyph if a paragraph needs another
/// stretch order, a grid or a break that cannot be represented here.
#[allow(clippy::too_many_arguments)]
pub(in super::super) fn layout(
    p: &Paragraph,
    shapers: &[Shaper<'_, '_>],
    g: &mut Glyphs,
    owners: &[usize],
    links: &mut [super::super::runs::Link],
    hyphens: &mut Vec<(usize, std::sync::Arc<KrillaGlyph>)>,
    ligatures: &[super::super::latin::ligatures::Opened],
    em: impl Fn(usize) -> f64,
    pieces: &[Piece],
    first: u32,
    width: u32,
    correction: [f64; 2],
    caption_margin: u32,
    inline_margin: Option<u32>,
    scale: f32,
    precise_scale: f64,
    emergency_stretch: f32,
    settings: LineSettings,
    microtype: super::super::book::Microtype,
    division_limit: u32,
    adjustments: &mut Vec<(f32, i8)>,
) -> Option<typeset::Paragraph> {
    // The caller also selects this search for a plain article with
    // TeX line breaks. Keep its own body font and paragraph style.
    let tex_paragraph = p.article_ink || (!p.composition.enabled && p.slide.is_none());
    // jsclasses can interleave English and Japanese without whitespace.
    // A standard article can also have entire paragraphs in English.
    // Keep xeCJK's spacing and break search for mixed paragraphs.
    // Keep the same search even for a purely English paragraph with an
    // explicit zero value of \emergencystretch. The first paragraph of
    // a proof or theorem has a heading but still hyphenates as prose.
    // An abstract uses a different measure and often a smaller font,
    // but its text still needs the paragraph-wide hyphenation pass.
    // Tables, listings and presentation frames keep their own rules.
    let article_prose = p.composition.enabled
        && p.slide.is_none()
        && (p.article_heading()
            // An item can contain Japanese prose and Latin words just
            // like a body paragraph. Its label stays outside the search.
            || p.composition.js_text && p.composition.role == super::Role::Entry
            || matches!(
                p.composition.role,
                super::Role::Body
                    | super::Role::Statement
                    | super::Role::Summary
                    | super::Role::SummaryColumn
            ))
        && p.composition.cell.is_none()
        && p.composition.listing_line.is_none()
        && (!p.composition.xe
            || !p
                .text
                .char_indices()
                .any(|(i, c)| !c.is_ascii() && ideographic(&p.text[i..])));
    // Ragged section headings and p columns still have shrinkable
    // word spaces even when the entire text is Latin. Keep the same
    // paragraph search as for mixed text before trying a word break.
    let ragged_latin = p.composition.enabled
        && !p.composition.xe
        && p.slide.is_none()
        && (p.composition.paragraph_column() || p.composition.role == super::Role::Section)
        && p.block.align != Alignment::Justify;
    if pieces.is_empty()
        || first == 0
        || g.items.len() > 100_000
        || g.items.len() != owners.len()
        || !tex_paragraph && !article_prose && !ragged_latin && p.text.is_ascii()
    {
        return None;
    }
    let ptex_cm = p.composition.ptex_article && !p.lmodern;
    let pt = 72.
        / 72.27
        / if ptex_cm {
            precise_scale
        } else {
            f64::from(scale)
        };
    let ptex_slide = p.slide_format.is_some_and(|s| s.ptex);
    let ptex_cell = ptex_slide && p.slide_cell.as_ref().is_some_and(|c| c.natural());
    let format_skip = p.article_japanese.is_some() || ptex_slide;
    // The format fixes \xkanjiskip at the initial 10pt size. Standard
    // article retains this glue, even for 11pt and 12pt. Its other em
    // lengths (such as author columns) still follow the actual size.
    let sp = pt / 65536.;
    let format_quad = if ptex_cm { 630600. * sp } else { 9.6222 * pt };
    let quad = if format_skip {
        format_quad
    } else {
        f64::from(p.composition.quad / scale)
    };
    let article = (!p.composition.xe || article_prose) && p.slide_format.is_none();
    // The same blank also marks structural separations (a reference
    // label, heading, table column or title). Only body text has an
    // ideographic space that should receive ordinary JFM bearings.
    let body_space = article
        && p.composition.role == super::Role::Body
        && !p.composition.runin
        && p.composition.item.is_none();
    let luaja = !p.composition.xe && p.slide_format.is_some_and(|s| s.themed());
    // pTeX's inhibitxspcode and LuaTeX-ja's jaxspmode suppress both
    // inter-script skips in e.g. 0〜7. Keep the full JFM advance and
    // the usual Japanese neighbors of each mark.
    let inhibit_xspace = |i: usize| {
        matches!(
            &p.text[g.items[i].text_range.clone()],
            "〜" | "～" | "…" | "―" | "—"
        )
    };
    // xeCJK's quanjiao style can reduce the outside margin of a mark
    // down to its opposite bearing. Both values belong to the mark's
    // own font, even at the boundary of a size or weight change.
    let shrink_punct = |i: usize, opening: bool| {
        let Some(shaper) = shapers.get(p.runs[owners[i]].face) else {
            return 0.;
        };
        let face = &shaper.face;
        let id = rustybuzz::ttf_parser::GlyphId(g.items[i].glyph_id.to_u32() as u16);
        face.glyph_bounding_box(id).map_or(0., |b| {
            let edges = f64::from(b.x_min) + f64::from(b.x_max);
            let excess = 1. - edges / f64::from(face.units_per_em());
            em(i) * (if opening { -excess } else { excess }).clamp(0., 1.)
        })
    };
    let ties = joined_ties(p);
    let mut metrics = Vec::with_capacity(g.items.len());
    let mut prev = Other;
    let mincho = p.article_japanese == Some(super::super::book::ArticleJapanese::Ptex);
    let mut prev_cell = None;
    let mut sum = SpaceBox::default();
    // A Latin-only bibliography item still has a hanging label. In a
    // ragged list, a full word can move to the next line without paying
    // justification or discretionary hyphenation costs.
    let mut contains_japanese = false;
    let mut any = ragged_latin
        || p.composition.term_end.is_some()
        || p.composition.bib_label.is_some()
        || p.composition.hanging && p.block.align != Alignment::Justify;
    let mut fills = vec![];
    // The label box on a theorem's first list item also encloses
    // the heading when the author supplies a custom label.
    let mut label_end = p.composition.inline_label_end.max(p.article_label_end);
    // A description term is a single label box, including its
    // interword and Japanese/Latin glue.
    if let Some((end, _)) = p.composition.term_end {
        label_end = label_end.max(end);
    }
    if p.composition.role == super::Role::Statement
        && let Some((end, _)) = p.composition.item_label
    {
        label_end = label_end.max(end);
    }
    let item_start = p
        .slide_format
        .filter(|s| s.hang > 0.)
        .and_then(|_| p.text.find('\u{fffc}').map(|i| i + '\u{fffc}'.len_utf8()));
    for (i, item) in g.items.iter().enumerate() {
        let unit = em(i);
        let run = &p.runs[owners[i]];
        let mut after = SpaceBox::default();
        let class = match run.content {
            Content::Text => {
                let text = &p.text[item.text_range.clone()];
                let k = if let Some(mark) = p.marks.as_ref()
                    && mark.japanese(item.text_range.start).is_some()
                {
                    // jsclasses wraps the title superscript in \rlap.
                    // That box takes xkanjiskip after a Japanese glyph.
                    if mark.body.is_none() && mark.title_symbol(item.text_range.start).is_some() {
                        Object
                    } else {
                        NoteMark
                    }
                } else if p.composition.xe && matches!(text, "：" | "；" | "！" | "？") {
                    // xeCJK quanjiao keeps the left bearing and only
                    // releases positive excess on the right. A centred
                    // colon thus cannot help fit one more glyph.
                    Close
                } else if matches!(text, "–" | "¼" | "½" | "¾")
                    && p.script_mark_at(item.text_range.start)
                    || p.composition.js_text
                        && text.starts_with(super::super::spacing::is_japanese_arrow)
                {
                    // A literal jsclasses arrow, like a Japanese en dash,
                    // occupies one zw. In (a)⇒(b) both sides get xkanjiskip.
                    Ja
                } else if text == "§"
                    && (p.composition.xe
                        || p.composition.lua_skip.is_some()
                        || p.script_mark_at(item.text_range.start))
                    || article && run.face >= 2 && super::super::latin::is_mark(text)
                {
                    Latin
                } else if text == "§" && article {
                    // A literal Japanese section mark uses the full JFM
                    // advance and xkanjiskip before an adjacent digit.
                    Ja
                } else if article && matches!(text, "！" | "？" | "‼" | "⁇" | "⁈" | "⁉") {
                    Terminal
                } else if p.composition.separator(run.start) || text == "　" && !body_space {
                    Other
                } else {
                    kind(text)
                };
                if p.article_ink && p.article_japanese.is_none() && k.japanese() {
                    // AMS uses the original glyph bearings. Japanese
                    // intercharacter spacing needs a configured JFM.
                    return None;
                }
                contains_japanese |= k.japanese();
                any |= k.japanese();
                after.width = unit
                    * match k {
                        Open | Close | Dot | Mid | Half => 0.5,
                        Ja | Dash | Terminal => 1.,
                        _ => f64::from(item.x_advance),
                    };
                if ptex_cm && k.japanese() {
                    after.width = (after.width / sp).round() * sp;
                } else if ptex_cm
                    && let Some(face) = super::super::latin::metric_face(p, run.face)
                    && super::super::latin::natural_width(p, face, text).is_some()
                {
                    after.width = (f64::from(item.x_advance) * (unit / sp).round()).floor() * sp;
                }
                if p.composition.separator(run.start)
                    && let Some(line) = p.composition.contents
                {
                    // \numberline is a fixed box, not a space after
                    // the digits. The title starts at the same tab stop.
                    after.width = if line.part {
                        // A part entry has a literal \hspace{1zw} after
                        // its label, not a fixed-width \numberline.
                        f64::from(line.width / scale)
                    } else {
                        (f64::from(line.width / scale) - sum.width).max(0.)
                    };
                    any = true;
                }
                // A single endline immediately following a display may
                // arrive as ASCII whitespace. TeX ignores it in vertical mode.
                // A TeX ~ inserts a penalty and ordinary interword glue.
                // No break is allowed there, but justification still
                // stretches or shrinks it. Like an explicit control space
                // it does not take on the preceding sentence factor.
                let at = item.text_range.start;
                let tied = (tex_paragraph || article_prose || ragged_latin) && text == "\u{a0}"
                    || p.article_ink && text == " " && p.citation_gap(at);
                if k == Space
                    && !ties.is_empty()
                    && ties
                        .get(ties.partition_point(|t| t.end <= at))
                        .is_some_and(|t| t.start <= at && at != t.keep)
                {
                    after = SpaceBox::default();
                } else if k == Space && (text == " " || tied) && !p.article_title {
                    if p.article_head_space == Some(at) {
                        // amsthm's headsep is 5pt plus 1pt minus 1pt,
                        // independent of the body size and sentence factor.
                        let pt = (72. / 72.27) / f64::from(scale);
                        after.width = 5. * pt;
                        // The proof label uses a fixed \labelsep.
                        if p.article_skip != super::super::ArticleSkip::Proof {
                            after.stretch = pt;
                            after.shrink = pt;
                        }
                    } else if i == 0 && !tied {
                        after.width = 0.;
                    } else if p.composition.xe && !tied {
                        // XeTeX takes the natural space from the OpenType
                        // face. Its font dimensions 3, 4 and 7 are half,
                        // one third and one third of that space. Apply
                        // the same sfcode as for TeX's TFM-based fonts.
                        let factor = super::super::latin::paragraph_factor(
                            p,
                            &p.text[..item.text_range.start],
                        );
                        after.stretch = after.width * 0.5 * factor;
                        after.shrink = after.width / (3. * factor);
                        if factor >= 2. {
                            after.width += after.width / 3.;
                        }
                    } else if let Some([stretch, shrink, _]) = super::super::latin::space(
                        p,
                        run.face,
                        if tied {
                            ""
                        } else {
                            &p.text[..item.text_range.start]
                        },
                    ) {
                        let length = |ratio: f64| {
                            if ptex_cm {
                                ((unit / sp).round() * ratio).floor() * sp
                            } else {
                                unit * ratio
                            }
                        };
                        after.stretch = length(stretch);
                        after.shrink = length(shrink);
                    } else {
                        after.stretch = after.width * 0.5;
                        after.shrink = after.width / 3.;
                    }
                }
                k
            }
            Content::Glue(k) => {
                let glue = p.glues[k];
                if p.bibliography_spaces
                    .binary_search(&item.text_range.start)
                    .is_ok()
                {
                    after.stretch = f64::from(glue.stretch.limit?) * unit * 0.001;
                    after.shrink = f64::from(glue.shrink.limit?) * unit * 0.001;
                } else if glue.stretch.limit.is_none() && glue.shrink.limit == Some(0) {
                    fills.push(i);
                } else if glue.stretch.limit != Some(0) || glue.shrink.limit != Some(0) {
                    return None;
                }
                after.width = f64::from(glue.width) * unit * 0.001;
                if p.article_head_space == Some(item.text_range.start) {
                    // The class has already scaled amsthm's 5pt by the
                    // document magnification. Both flexible parts are 1pt.
                    after.stretch = after.width / 5.;
                    after.shrink = after.width / 5.;
                }
                if let Some((start, excess)) = p.composition.label_overhang
                    && start == k
                {
                    after.width -= excess;
                }
                // An explicit item marker, like an abstract heading, is
                // boxed before the body. microtype's list patch protrudes
                // the first word into the gap without moving the box.
                let label_gap = p
                    .composition
                    .item_label
                    .is_some_and(|(end, _)| end == item.text_range.end);
                if microtype.protrusion
                    && (label_gap
                        || p.article_skip == super::super::ArticleSkip::Abstract && k == 0)
                    && let Some(next) = g.items.get(i + 1)
                    && let Some(run) = p.runs.get(owners[i + 1])
                    && run.content == Content::Text
                    && let Some(face) = super::super::latin::metric_face(p, run.face)
                {
                    let em = em(i + 1);
                    let text = &p.text[next.text_range.clone()];
                    let [left, ..] =
                        super::super::latin::protrusion(face, text, em * f64::from(scale));
                    after.width = (after.width - em * f64::from(left) / 10_000.).max(0.);
                }
                if let Some((end, sep)) = p.composition.term_end
                    && end == item.text_range.start
                    && let Some(item) = &p.composition.item
                {
                    // jsclasses uses a left-aligned label box. Its natural
                    // width wins when it is wider than the hanging margin.
                    after.width =
                        (f64::from(item.left / scale) - sum.width).max(f64::from(sep / scale));
                }
                if matches!(p.composition.bib_label, Some((_, 0)))
                    && item.text_range.end == p.composition.inline_label_end
                    && let Some(left) = p.composition.side
                {
                    // \@lbibitem appends \hfill within the label box.
                    // The natural \labelsep survives an oversized label.
                    after.width = (f64::from(left / scale) - sum.width).max(after.width);
                }
                Other
            }
            Content::Object(obj) => {
                // Shaping reserves whole units per box. Justification
                // must round the accumulated width only once, even when
                // an inline formula is split at several operators.
                let width = p
                    .inline_advances
                    .as_ref()
                    .and_then(|widths| widths.get(&obj.id))
                    .map_or(f64::from(obj.width), |w| f64::from(w.units));
                after.width = width * unit / 1000.;
                Object
            }
            Content::Page(_) => {
                after.width = (g.position(i + 1) - g.position(i)) as f64;
                Object
            }
            Content::Grid => return None,
        };
        let mut offset = class.offset();
        if ptex_slide {
            // The indentation box of a paragraph counts as a neighbor
            // even with zero indent. A natural tabular cell has no such
            // box. A color special at its edge restores that boundary.
            if i == 0 && (!ptex_cell || p.colors.first().is_some_and(|c| c.0 == 0)) {
                after.width -= f64::from(offset) * unit;
                offset = 0.;
            }
            if ptex_cell
                && item.text_range.end == p.text.len()
                && p.colors.last().is_some_and(|c| c.1 != [0; 3])
            {
                // The source-level separator follows the color pop.
                // The mark's outer bearing stays in the box.
                after.width += unit
                    * match class {
                        Dot | Close => 0.5,
                        Mid => 0.25,
                        _ => 0.,
                    };
            }
        }
        let cell = if mincho && class.japanese() {
            let ch = p.text[item.text_range.clone()].chars().next()?;
            let cell = mincho::Cell::new(ch);
            offset = cell.offset(ch);
            after.width = unit * cell.advance();
            Some(cell)
        } else {
            None
        };
        let cut = if class == Object {
            p.inline_cuts
                .binary_search_by_key(&run.start, |space| space.byte)
                .ok()
                .map(|i| p.inline_cuts[i].gap)
        } else {
            None
        };
        // The break before amsthm's end-of-proof box has penalty 9999.
        // Its stretch and the following rule box are a single suffix.
        // Cutting between them would put a detached square at the left.
        // A jsclasses rule is another glue node. The AMS square
        // is text, and U+FFFC admits a break on that side too.
        let keep = matches!(run.content, Content::Glue(k) if p.glues[k].keep);
        let mut penalty = if i > 0
            && let Content::Glue(n) = p.runs[owners[i - 1]].content
            && p.glues[n].keep
            && p.glues[n].stretch.limit.is_none()
            && (keep || (p.article_ink && p.glues[n].width > 0 && run.content == Content::Text))
        {
            f64::INFINITY
        } else if keep {
            9_999. * 9_999.
        } else if p.article_ink
            && run.boxed_reference()
            && item.text_range.start > 0
            && p.citation_gap(item.text_range.start - 1)
        {
            // LaTeX separates \cite keys with ,\penalty\@m\ :
            // discourage breaking there, but keep a last resort.
            break_cost(1000)
        } else {
            0.
        };
        let after_label = class == Open && item_start == Some(item.text_range.start);
        let mut before = if prev == Ja
            && class == Ja
            && p.composition.js_text
            && !p.composition.lua
            && p.composition
                .italic_ends
                .binary_search(&item.text_range.start)
                .is_ok()
        {
            // LaTeX's \check@icr inserts \/ at the end of \emph or
            // \textit. Even a zero kern blocks pTeX's implicit
            // kanjiskip and the line break between two ideographs.
            penalty = f64::INFINITY;
            SpaceBox::default()
        } else if after_label && p.composition.xe {
            // xeCJK removes the opening mark's actual left bearing at a
            // paragraph boundary. IPAex's corner and round brackets have
            // different bearings, even though both are full-width.
            let face = &shapers.get(run.face)?.face;
            let bearing = face
                .glyph_bounding_box(rustybuzz::ttf_parser::GlyphId(item.glyph_id.to_u32() as u16))
                .map(|b| f32::from(b.x_min) / face.units_per_em() as f32)
                .unwrap_or(0.5)
                .clamp(0., 1.);
            after.width = unit * (1. - f64::from(bearing));
            offset = -bearing;
            SpaceBox::default()
        } else if after_label && luaja {
            // The label is a box before the first Japanese character.
            // The opening mark's left half is shrinkable JFM glue.
            SpaceBox {
                width: unit * 0.5,
                shrink: unit * 0.5,
                stretch: 0.,
            }
        } else if after_label {
            // LuaTeX-ja treats the box containing the list label as the
            // left boundary of a full-width opening punctuation mark.
            after.width = unit;
            offset = 0.;
            SpaceBox::default()
        } else if let Some(cut) = cut {
            use super::super::MathBreak::*;
            let w = if p.inline_advances.is_some() {
                let skip = |n: f64| {
                    if ptex_cm {
                        n * super::ptex::math_unit(unit, pt)
                    } else {
                        unit * n / 18.
                    }
                };
                match cut {
                    Relation(278) | Modulo(278) => skip(5.),
                    Relation(556) => skip(10.),
                    Mapping(333) => skip(6.),
                    Binary(222) => skip(4.),
                    _ => f64::from(cut.space()) * unit / 1000.,
                }
            } else {
                f64::from(cut.space()) * unit / 1000.
            };
            let (stretch, shrink, cost) = match cut {
                Relation(_) => (w, 0., settings.relation),
                Binary(_) => (w * 0.5, w, settings.binary),
                Modulo(_) => (0., 0., 900),
                Mapping(_) => (unit / 18., 0., 10000),
                // Only the word space stretches, not a thin skip
                // contributed by preceding math punctuation.
                Word { italic, .. } => {
                    let stretch = unit * if italic { 0.153333 } else { 1. / 6. };
                    (stretch, stretch * 2. / 3., 10000)
                }
                Wide(_) => (0., 0., 0),
            };
            penalty = break_cost(cost);
            SpaceBox {
                width: w,
                stretch,
                shrink,
            }
        } else if p.composition.js_text
            && prev == Latin
            && matches!(class, Ja | Dash)
            && i > 0
            && p.runs[owners[i - 1]].form == super::super::runs::TextForm::ClaimReference
        {
            // \autoref ends in \null, which stops pTeX from adding
            // inter-script glue after the last digit of the number.
            SpaceBox::default()
        } else if p.composition.js_text
            && !p.composition.lua
            && prev == Ja
            && matches!(class, Latin | Object)
            && i > 0
            && &p.text[g.items[i - 1].text_range.clone()] == "〒"
        {
            // jsclasses sets inhibitxspcode 2 on the postal mark.
            // Suppress only the space after it, e.g. before a postcode.
            SpaceBox::default()
        } else if p.slide_format.is_some()
            && !p.composition.xe
            && i > 0
            && match (prev, class) {
                (Latin | Object, Ja | Dash) => inhibit_xspace(i),
                (Ja | Dash, Latin | Object) => inhibit_xspace(i - 1),
                _ => false,
            }
        {
            SpaceBox::default()
        } else if p.slide_format.is_some()
            && ((prev == Mid && !class.japanese()) || (class == Mid && !prev.japanese()))
        {
            // The LuaTeX-ja middle punctuation class retains both quarter
            // bearings at a run boundary, also next to Latin and math runs.
            let zw = if prev == Mid { em(i - 1) } else { unit };
            SpaceBox {
                width: zw * 0.25,
                shrink: zw * 0.25,
                stretch: 0.,
            }
        } else if p.composition.xe
            && ((class.japanese() && i > 0 && &p.text[g.items[i - 1].text_range.clone()] == "(")
                || (prev.japanese() && &p.text[item.text_range.clone()] == ")"))
        {
            // xeCJK's HalfLeft and HalfRight omit the Latin space on
            // the inner side of an ASCII parenthesis.
            SpaceBox::default()
        } else if p.composition.xe && class == Open && !matches!(prev, Close | Dot | Mid | Open) {
            // xeCJK defaults to quanjiao. An opening delimiter following
            // Latin text retains its full advance and left side bearing.
            after.width = unit;
            offset = 0.;
            SpaceBox {
                width: 0.,
                shrink: shrink_punct(i, true),
                stretch: 0.,
            }
        } else if p.composition.xe
            && matches!(
                (prev, class),
                (Latin | Object, Ja | Dash | Half) | (Ja | Dash | Half, Latin | Object)
            )
        {
            // xeCJK's CJKecglue is a normal space in the Latin font.
            let w = unit
                * if p.slide_format.is_some_and(|s| s.liberation) {
                    569. / 2048.
                } else if p.slide_format.is_some_and(|s| s.heros()) {
                    0.278
                } else if unit * f64::from(scale) >= 11.5 {
                    0.326
                } else {
                    0.333
                };
            SpaceBox {
                width: w,
                stretch: w * 0.5,
                shrink: w / 3.,
            }
        } else {
            // The second half of a full stop or closing bracket
            // belongs to its own font, even across a size declaration.
            let zw = if prev.japanese() && (!class.japanese() || matches!(prev, Dot | Close)) {
                em(i - 1)
            } else {
                unit
            };
            let zw = if ptex_cm { (zw / sp).round() * sp } else { zw };
            let ptex = article || ptex_slide;
            let ascii_text = |k: usize| {
                matches!(p.runs[owners[k]].content, Content::Text)
                    && p.text[g.items[k].text_range.clone()]
                        .ends_with(|c: char| c.is_ascii_graphic())
            };
            let (left, right) = if p.slide_format.is_some()
                && class == Open
                && i > 0
                && (matches!(prev, Latin | Object) || prev == Other && ascii_text(i - 1))
            {
                // In the slide JFM an opening bracket after Latin text,
                // a reference or inline math has the same half-zw glue
                // as after a Japanese letter. Keep it before the bracket
                // so that a break discards it and the preceding link
                // doesn't claim the bearing. Spaces are separate nodes.
                (Ja, class)
            } else if ptex
                && matches!(class, Ja | Half | Dash)
                && matches!(prev, Latin | Other)
                && i > 0
                && matches!(p.runs[owners[i - 1]].content, Content::Text)
            {
                let t = &p.text[g.items[i - 1].text_range.clone()];
                let glue = t.chars().next_back().is_some_and(|c| xspace(c, false));
                (if glue { Latin } else { Other }, class)
            } else if ptex
                && matches!(prev, Ja | Half | Dash)
                && matches!(class, Latin | Other)
                && matches!(run.content, Content::Text)
            {
                let t = &p.text[item.text_range.clone()];
                let glue = t.chars().next().is_some_and(|c| xspace(c, true));
                (prev, if glue { Latin } else { Other })
            } else if ptex && !p.composition.lua && i > 0 {
                // pTeX gives Japanese punctuation its JFM bearing next
                // to ASCII punctuation, even when xspcode suppresses
                // inter-script glue. In ，[1] the comma keeps half a zw.
                match (prev, class) {
                    (Close | Dot | Mid, Other) if ascii_text(i) => (prev, Latin),
                    (Other, Open | Mid) if ascii_text(i - 1) => (Latin, class),
                    _ => (prev, class),
                }
            } else {
                (prev, class)
            };
            let runin_gap = p.composition.runin_end > 0
                && item.text_range.start == p.composition.runin_end
                && &p.text[item.text_range.clone()] == "　";
            // amsthm inserts an empty box before its nonbreaking fill.
            // The preceding punctuation is at the end of that text run,
            // with no extra JFM half-space before the fill.
            let before_skip = match run.content {
                Content::Glue(k) if p.glues[k].keep && p.glues[k].stretch.limit.is_none() => {
                    // When a colour group ends here, pTeX inserts JFM
                    // glue *before* the colour special. A break at that
                    // glue precedes amsthm's penalty and drops the bearing.
                    let bearing = p.composition.js_text
                        && !p.composition.lua
                        && matches!(left, Dot | Close | Mid)
                        && p.colors
                            .binary_search_by_key(&item.text_range.start, |c| c.0)
                            .is_ok();
                    if bearing {
                        penalty = 0.;
                    }
                    bearing
                }
                Content::Glue(_) => true,
                _ => right == Space || runin_gap,
            };
            let after_skip = i > 0
                && (matches!(p.runs[owners[i - 1]].content, Content::Glue(_)) || left == Space);
            // In jsclasses a numbered heading has a \write before the
            // 1zw skip. A starred heading ends directly at the skip, so
            // no extra JFM bearing follows its final punctuation.
            if runin_gap && p.composition.starred && matches!(left, Dot | Close | Mid) {
                SpaceBox::default()
            } else if mincho
                && let Some(glue) =
                    mincho::glue(prev_cell, cell, left, right, before_skip, after_skip, zw)
            {
                glue
            } else if ptex
                && let Some(boundary) = boundary(
                    left,
                    right,
                    zw,
                    quad,
                    p.composition.lua_skip.is_some(),
                    before_skip,
                    after_skip,
                )
            {
                boundary
            } else if format_skip || p.composition.ptex_article {
                match (left, right) {
                    (Ja | Half | Dash, Latin | Object) | (Latin | Object, Ja | Half | Dash) => {
                        SpaceBox {
                            width: format_quad * 0.25,
                            stretch: pt,
                            shrink: pt,
                        }
                    }
                    _ if left.japanese() && right.japanese() => {
                        let jfm = right.before(left, zw, quad);
                        if !mincho && (jfm.width != 0. || left == Dash && right == Dash) {
                            jfm
                        } else {
                            SpaceBox {
                                width: 0.,
                                stretch: if ptex_cm { 26214. * sp } else { pt * 0.4 },
                                shrink: pt * 0.5,
                            }
                        }
                    }
                    _ => right.before(left, zw, quad),
                }
            } else if luaja {
                right.luatexja(left, zw, 72. / 72.27 / f64::from(scale))
            } else if let Some(body) = p.composition.lua_skip {
                let mut glue = right.before(left, zw, quad);
                let body = f64::from(body / scale);
                // In LuaTeX-ja's ujis metric the half-em bearing can
                // shrink all the way to zero. It also inherits the
                // paragraph's kanjiskip stretch, even next to Latin text
                // and inline math. A real space is handled by boundary.
                match (left, right) {
                    (Dot | Close, Ja | Open | Dash | Half | Latin | Object)
                    | (Ja | Half | Dash | Latin | Object, Open) => {
                        glue.width = zw * 0.5;
                        glue.shrink = glue.width;
                        glue.stretch = body * 0.1;
                    }
                    (Mid, Mid) => glue.shrink = glue.width,
                    (_, Close | Dot) | (Open, _)
                        if left.japanese() && right.japanese() && glue.width == 0. =>
                    {
                        glue.stretch = 0.;
                        glue.shrink = body * 0.01;
                    }
                    _ if left.japanese()
                        && right.japanese()
                        && glue.width == 0.
                        && run.points.is_some() =>
                    {
                        glue.stretch = body * 0.1;
                        glue.shrink = body * 0.01;
                    }
                    _ => {}
                }
                glue
            } else if p.composition.xe
                && (matches!(right, Ja | Half | Dash)
                    || matches!(left, Dot | Close) && matches!(right, Object | Latin | Space))
            {
                // CJKglue between ordinary characters stretches but does
                // not shrink. The glue after a closing mark is separate.
                let mut glue = right.before(left, zw, quad);
                if matches!(left, Dot | Close) {
                    glue.shrink = shrink_punct(i - 1, false);
                } else if matches!(left, Ja | Half | Dash) {
                    glue.shrink = 0.;
                }
                glue
            } else {
                let mut glue = right.before(left, zw, quad);
                if p.composition.enabled && !p.composition.xe && glue.stretch > 0. {
                    // pTeX scans the coefficients of \kanjiskip and
                    // \xkanjiskip to 16 fractional bits before scaling
                    // by zw or em. The JFM bearings themselves are fixed.
                    let fraction = |n: f64| (65536. * n).round() / 65536.;
                    if left.japanese() && right.japanese() {
                        glue.stretch = zw * fraction(0.1);
                        glue.shrink = zw * fraction(0.01);
                    } else {
                        glue.stretch = quad * fraction(0.15);
                        glue.shrink = quad * fraction(0.06);
                    }
                }
                glue
            }
        };
        // A list label (including a proof or bibliography label) is
        // one natural-width box. Only the body is justified.
        if item.text_range.start < label_end {
            before.stretch = 0.;
            before.shrink = 0.;
            after.stretch = 0.;
            after.shrink = 0.;
        }
        sum = sum + before + after;
        metrics.push(Metric {
            class,
            offset,
            before,
            after,
            sum,
            penalty,
        });
        prev = class;
        prev_cell = cell;
    }
    // Western-only author lists still have the tabular gap and the
    // stretchable \and separator. Neither counts as Japanese text.
    if !any
        && p.inline_cuts.is_empty()
        && !tex_paragraph
        && !article_prose
        && p.composition.author_columns.is_none()
    {
        return None;
    }
    if p.composition.tabs.is_some()
        || p.composition.role == super::Role::Claim
        || p.composition.author_columns.is_some()
    {
        let stops: Vec<_> = g
            .items
            .iter()
            .enumerate()
            .filter_map(|(i, item)| (&p.text[item.text_range.clone()] == "　").then_some(i))
            .collect();
        if let (Some(tabs), [a, b, c]) = (p.composition.tabs, stops.as_slice()) {
            set_index_columns(&mut metrics, [*a, *b, *c], tabs, width, quad);
        } else if let Some(size) = p.composition.author_columns
            && !stops.is_empty()
        {
            // Each tabular has a 6pt separation on both sides. The
            // intervening 1em plus .17fil shares the slack with centering.
            let count = stops.len() as f64;
            let letters = sum.width - stops.iter().map(|&i| metrics[i].after.width).sum::<f64>();
            // article.cls changes \large in size12.clo, but leaves
            // \tabcolsep at 6pt. jsclasses magnifies both together.
            let (padding, large) = super::imported::article_design(size, 12)
                .map_or((1.2 * quad, 1.2 * quad), |em| {
                    (12. * pt, f64::from(em / scale))
                });
            let gap = padding + large * 0.9791565;
            let free = (f64::from(width) - letters - count * gap - padding).max(0.);
            for i in stops {
                metrics[i].after.width = gap + free * 0.17 / (2. + 0.17 * count);
            }
            accumulate(&mut metrics);
        } else if p.composition.role == super::Role::Claim
            && let [a, b] = stops[..]
        {
            let first = quad * 2.200012;
            let last =
                f64::from(width) - sum.width + metrics[a].after.width + metrics[b].after.width
                    - first;
            if last >= 0. {
                metrics[a].after.width = first;
                metrics[b].after.width = last;
                accumulate(&mut metrics);
            }
        }
    }
    // jsclasses still uses Western dash ligatures in Japanese prose.
    // The explicit Japanese dash is excluded by latin::{before,after}_dash.
    let js = js_prose(p);
    let dash_penalty = tex_paragraph || p.composition.ptex_article || js;
    let section_numbers = js && p.text.contains('§');
    let numeric_hyphens = (tex_paragraph || article_prose)
        && settings.explicit_hyphen < 10_000
        && division_limit > 0
        && p.text.contains('-');
    let mut piece_start = 0;
    let mut points = Vec::with_capacity(pieces.len() + 1);
    let math_margin = inline_margin.filter(|_| {
        article_prose
            && contains_japanese
            && matches!(
                p.composition.role,
                super::Role::Body | super::Role::Statement
            )
    });
    points.push(Boundary::default());
    for piece in pieces {
        // Unicode keeps §2 together, but pTeX inserts breakable
        // xkanjiskip after a Japanese section sign. The Latin \S
        // stays attached to its number, as do signs inside labels.
        if section_numbers || numeric_hyphens {
            for (offset, mark) in p.text[piece_start..piece.visible].match_indices(['§', '-']) {
                let sign = piece_start + offset;
                let byte = sign + mark.len();
                if byte < label_end
                    || !p.text[byte..piece.visible].starts_with(|c: char| c.is_ascii_digit())
                {
                    continue;
                }
                let Some(end) = g.boundary(byte).filter(|&end| end > 0) else {
                    continue;
                };
                let hyphenated = match mark {
                    "§" if section_numbers
                        && !p.script_mark_at(sign)
                        && metrics[end - 1].class == Ja =>
                    {
                        false
                    }
                    "-" if numeric_hyphens && numeric_suffix(p, sign, &p.runs[owners[end - 1]]) => {
                        true
                    }
                    _ => continue,
                };
                points.push(Boundary {
                    byte,
                    visible_byte: byte,
                    end,
                    visible: end,
                    hyphenated,
                    ..Boundary::default()
                });
            }
            piece_start = piece.end;
        }
        // A \newblock preceded by an ordinary space is one break
        // opportunity. Keep the visible end before the space and resume
        // beyond the inserted glue, never with a gap at the left margin.
        let mut end = piece.end;
        if !piece.hard && !p.bibliography_spaces.is_empty() {
            let n = p.bibliography_spaces.partition_point(|&at| at < end);
            if n > 0 && p.bibliography_spaces[n - 1] + '\u{fffc}'.len_utf8() == end {
                continue;
            }
            for &at in &p.bibliography_spaces[n..] {
                if at != end {
                    break;
                }
                end += '\u{fffc}'.len_utf8();
            }
        }
        if !piece.hard && piece.end < label_end {
            continue;
        }
        if !piece.hard
            && !ties.is_empty()
            && ties
                .get(ties.partition_point(|t| t.end < piece.end))
                .is_some_and(|t| t.start <= piece.end)
        {
            continue;
        }
        // amsart's \author@andify prefers the comma before the final
        // name (penalty -2) to the other separators (-1), and ties AND
        // to the next name. Keep the actual source and copied spaces.
        if !piece.hard && !p.article_joins.is_empty() {
            let pos = p.article_joins.partition_point(|s| s.end < piece.end);
            if let Some(join) = p.article_joins.get(pos).filter(|r| r.start < piece.end) {
                if piece.end == join.end && join.len() > 2 {
                    continue;
                }
                if piece.end == join.start + 2
                    && let Some(next) = metrics.get_mut(g.boundary(piece.end)?)
                {
                    next.penalty = if join.len() == 2 { -1. } else { -4. };
                }
            }
        }
        // U+FFFC admits breaks on both sides. In "$1$-Lipschitz"
        // the legal discretionary follows the printed hyphen. Keep
        // math-internal cuts and hard breaks in their original places.
        if (tex_paragraph || article_prose)
            && !piece.hard
            && p.text[..piece.end].ends_with('\u{fffc}')
            && p.text[piece.end..].starts_with(['-', '‐'])
        {
            continue;
        }
        if (article_prose || ptex_slide)
            && !piece.hard
            && piece.visible == piece.end
            && end == piece.end
        {
            // pTeX inserts xkanjiskip between prose and a formula only
            // on the Japanese side. A numeral followed by a fraction
            // (3$\frac12$), or an adjacent Latin suffix, is one word.
            // The cuts inside the formula remain separate objects.
            let (left, right) = p.text.split_at(piece.end);
            let latin = |c: char| c.is_ascii_alphanumeric();
            let fraction = ['¼', '½', '¾'];
            // Keep Latin fractions attached. A marked Japanese fraction
            // can break at the surrounding inter-script glue.
            if (left.ends_with(western) && right.starts_with(fraction)
                || left.ends_with(fraction) && right.starts_with(western))
                && !p.script_mark_at(piece.end)
                && !left
                    .char_indices()
                    .next_back()
                    .is_some_and(|(i, _)| p.script_mark_at(i))
            {
                continue;
            }
            if left.ends_with(latin) && right.starts_with('\u{fffc}')
                || left.ends_with('\u{fffc}') && right.starts_with(latin)
            {
                continue;
            }
        }
        let mut visible = g.boundary(piece.visible)?;
        let mut visible_byte = piece.visible;
        // The Unicode break after '/' is absent in TeX prose. In a
        // compound such as right/left, TeX inserts no discretionary
        // there. Keep explicit breaks and the path rules for mono runs.
        if (p.article_ink || article_prose && p.composition.js_text)
            && !piece.hard
            && piece.end == piece.visible
            && visible > 0
            && p.text[..piece.end]
                .strip_suffix('/')
                .is_some_and(|left| left.ends_with(char::is_alphanumeric))
            && p.text[piece.end..].starts_with(char::is_alphanumeric)
            && super::super::latin::metric_face(p, p.runs[owners[visible - 1]].face)
                .is_some_and(super::super::latin::expandable)
        {
            continue;
        }
        // A color pop is a whatsit. When it follows the final space
        // TeX cannot remove that glue before appending parfill. Keep
        // both candidates, including a last line with just the pop.
        if p.article_ink
            && p.block.align == Alignment::Justify
            && piece.hard
            && piece.end == p.text.len()
            && piece.visible > 0
            && &p.text[piece.visible..piece.end] == " "
            && p.colors.last().is_some_and(|&(_, color)| color != [0; 3])
        {
            points.push(Boundary {
                visible,
                end: visible,
                byte: piece.visible,
                visible_byte,
                ..Boundary::default()
            });
            visible = g.boundary(piece.end)?;
            visible_byte = piece.end;
        }
        // LuaTeX inserts a discretionary after an explicit hyphen even
        // when the typewriter font has hyphenchar=-1. Other engines keep
        // the word intact. URL punctuation is handled separately.
        if !piece.hard
            && piece.visible == piece.end
            && visible > 0
            && visible < owners.len()
            && piece.end > 0
            && piece.end < p.text.len()
            && p.runs[owners[visible - 1]].typewriter()
            && p.runs[owners[visible]].typewriter()
            && p.text.as_bytes()[piece.end - 1].is_ascii_graphic()
            && p.text.as_bytes()[piece.end].is_ascii_graphic()
            && !(p.composition.lua && p.text.as_bytes()[piece.end - 1] == b'-')
        {
            continue;
        }
        // xeCJK cancels the space to the right of a full-width mark
        // exactly at a line break. Inside the line it keeps that glue.
        let trim = if p.composition.xe
            && visible > 0
            && matches!(metrics[visible - 1].class, Dot | Close | Mid)
        {
            let i = visible - 1;
            let face = &shapers.get(p.runs[owners[i]].face)?.face;
            let id = rustybuzz::ttf_parser::GlyphId(g.items[i].glyph_id.to_u32() as u16);
            let m = &metrics[i];
            face.glyph_bounding_box(id).map_or(0., |b| {
                let right = f64::from(b.x_max) / f64::from(face.units_per_em());
                (m.after.width - em(i) * (right + f64::from(m.offset))).clamp(0., m.after.width)
            })
        } else if !p.composition.italic_ends.is_empty()
            && !p.composition.xe
            && !p.composition.lua
            && !piece.hard
            && piece.end == piece.visible
            && visible > 0
            && metrics[visible - 1].class == Latin
            && metrics.get(visible).is_some_and(|m| m.class.japanese())
        {
            let i = visible - 1;
            let range = g.items[i].text_range.clone();
            em(i) * super::super::latin::trailing_correction(p, p.runs[owners[i]].face, range)
        } else {
            0.
        };
        // In pTeX, a printed hyphen immediately before a Japanese
        // character breaks at inter-character glue, not a discretionary.
        // Keep the explicit hyphen demerits for Latin compounds.
        let ptex_glue = (js || p.composition.ptex_article)
            && p.text[..piece.end].ends_with('-')
            && metrics.get(visible).is_some_and(|m| m.class.japanese());
        points.push(Boundary {
            math_margin: math_margin.filter(|_| {
                visible > 0
                    && p.runs[owners[visible - 1]].form == super::super::runs::TextForm::MathEnd
            }),
            visible,
            end: g.boundary(end)?,
            trim,
            byte: end,
            visible_byte,
            hard: piece.hard,
            // The printed mark is already present. An automatic split
            // instead has a Dash carrying the width of the inserted ink.
            hyphenated: article
                && (!any || article_prose || ragged_latin)
                && !piece.hard
                && piece.visible == piece.end
                && !ptex_glue
                && (p.text[..piece.end].ends_with(['-', '‐'])
                    || dash_penalty && super::super::latin::after_dash(p, piece.end)),
            dash: None,
        });
    }
    if article {
        identifiers::extend(p, g, &mut points, &mut metrics, scale, &em);
    }
    // The byline begins with centring glue. The abstract's label is
    // boxed. Neither exposes a character at the first left margin.
    let inset = first < width
        || p.article_title
        || matches!(
            p.article_skip,
            super::super::ArticleSkip::Author | super::super::ArticleSkip::Abstract
        );
    let optics = optical::Optics::new(microtype, p, g, owners, &metrics, &em, scale, inset);
    // LaTeX first tries a paragraph at pretolerance, then at tolerance.
    // Paying a relation penalty can be necessary to stay in the first
    // pass. A loose line from a later pass must not beat that solution.
    // Keep a shared budget for very wide pages and zero-width material.
    let mut checks = 2_000_000usize;
    // \@floatboxreset centers the float (zero finalhyphendemerits)
    // and its parbox uses \sloppy. Inside \@makecaption the text itself
    // is justified. The negative kern affects only the final break.
    // A p{...} column enters \@arrayparboxrestore, which also selects
    // \sloppy. Its emergency pass can separate two short words even
    // when there is no stretchable space on the first line.
    // amsart, article and jsclasses use \sloppy in thebibliography.
    // Its tolerance and
    // emergency stretch are local to the list. Unlike a caption, a
    // reference keeps the ordinary final-hyphen demerits.
    let caption = p.article_skip.caption();
    let sloppy = caption
        || p.article_ink && p.composition.paragraph_column()
        || p.article_skip == super::super::ArticleSkip::BibliographyItem
        || p.composition.bib_label.is_some();
    let settings = if sloppy {
        LineSettings {
            final_hyphen: if caption { 0 } else { settings.final_hyphen },
            tolerance: 9999,
            ..settings
        }
    } else {
        settings
    };
    // article.cls reserves \@pnumwidth on every line of a section
    // entry. The final page field already occupies space in the shaped
    // text, so credit its advance once when testing the last line.
    let (correction, final_extra) = if p.composition.contents.is_some()
        && p.composition.hanging
        && let Some(&last) = owners.last()
        && matches!(p.runs[last].content, Content::Page(_))
    {
        let end = owners.len();
        let reserved = u32::try_from(g.position(end) - g.position(end - 1)).ok()?;
        (correction.map(|c| c - 1.55 * em(0)), reserved)
    } else {
        (correction, caption_margin)
    };
    let ordinary = |tolerance| Pass {
        final_extra,
        tolerance,
        extra: 0.,
        overhang: 0.,
        add_hyphens: false,
    };
    let justify = article && p.block.align == Alignment::Justify;
    let stretch = if sloppy && !owners.is_empty() {
        (3. * em(0) * f64::from(scale)) as f32
    } else if tex_paragraph {
        emergency_stretch
    } else {
        p.composition.emergency_stretch
    };
    let extra = f64::from(stretch / scale);
    let overhang = match settings.overfull {
        Overfull::Reflow => 0.,
        Overfull::Tex if tex_paragraph || article_prose => f64::INFINITY,
        Overfull::Auto if tex_paragraph => f64::INFINITY,
        _ if article_prose => quad * 0.5,
        _ => extra / 6.,
    };
    // AMS front matter has stretchable side skips. It still uses
    // discretionaries when the author disables the first pass.
    let search = justify
        || p.article_title
        || p.article_ink && p.composition.paragraph_column()
        || p.article_skip == super::super::ArticleSkip::Author;
    let passes = [
        (search && settings.pretolerance >= 0)
            .then_some(ordinary(f64::from(settings.pretolerance))),
        // Only the last finite-tolerance pass may force a line.
        search.then_some(Pass {
            overhang: if extra == 0. { overhang } else { 0. },
            add_hyphens: division_limit > 0 && settings.hyphen < 10_000,
            ..ordinary(f64::from(settings.tolerance))
        }),
        (justify && (!any || article_prose) && extra > 0.).then_some(Pass {
            final_extra,
            tolerance: f64::from(settings.tolerance),
            add_hyphens: false,
            extra,
            overhang,
        }),
        Some(ordinary(f64::INFINITY)),
    ];
    let mut choices = passes.into_iter().flatten().find_map(|pass| {
        if pass.add_hyphens
            && (!any && (extra > 0. || tex_paragraph) || article_prose)
            && checks > 0
        {
            let default = Hyphenation::default();
            let patterns = match &p.english {
                Some(lang) => lang.hyphenation.as_ref(),
                None => Some(&default),
            };
            if let Some(patterns) = patterns {
                // The class has already uppercased its title. Recover
                // the pattern input without changing glyph byte offsets.
                let folded;
                let words =
                    if p.article_title || p.article_skip == super::super::ArticleSkip::Author {
                        folded = p.text.to_ascii_lowercase();
                        &folded
                    } else {
                        &p.text
                    };
                let selected = patterns.for_layout(true, p.article_ink, settings.hyphen_patterns);
                let cuts = english::discretionary_points(
                    &selected, p, words, g, owners, shapers, &em, checks,
                );
                checks = checks.saturating_sub(cuts.len());
                add_discretionaries(&mut points, cuts, |at| {
                    if let Ok(i) = ligatures.binary_search_by_key(&at, |part| part.right) {
                        return ligatures[i].adjustment;
                    }
                    if owners[at - 1] != owners[at] {
                        return 0.;
                    }
                    let cluster = |i: usize| &p.text[g.items[i].text_range.clone()];
                    let slot = p.runs[owners[at]].face;
                    em(at - 1)
                        * super::super::latin::split_kern(p, slot, cluster(at - 1), cluster(at))
                });
            }
        }
        choose(
            &points,
            &metrics,
            &optics,
            first,
            width,
            correction,
            p,
            pass,
            settings,
            division_limit,
            &mut checks,
        )
    })?;
    // Remove the temporary kern as the class does with \lastbox. When
    // the caption spans lines, only the unboxed suffix is reflowed.
    // Reuse its discretionaries and the paragraph's remaining budget.
    let mut last = 0;
    if caption_margin > 0 {
        while choices[last].next + 1 < points.len() {
            last = choices[last].next;
        }
        if last > 0 && (choices[last].columns > width || choices[last].ratio < 0.) {
            let suffix = passes.into_iter().flatten().find_map(|pass| {
                choose(
                    &points[last..],
                    &metrics,
                    &optics,
                    width,
                    width,
                    correction,
                    p,
                    Pass {
                        final_extra: 0,
                        ..pass
                    },
                    settings,
                    division_limit,
                    &mut checks,
                )
            })?;
            for (to, mut from) in choices[last..].iter_mut().zip(suffix) {
                from.next += last;
                *to = from;
            }
        }
    }
    let first = if last == 0 {
        first + caption_margin
    } else {
        first
    };
    let mut lines = Vec::new();
    let mut pos = 0.;
    let mut i = 0;
    let mut ends = links.iter_mut().peekable();
    // Latin-only prose in jsclasses is still set by dvipdfmx.
    // Keep the DVI pen separate from the truncated Type 1 advances,
    // including the fractional widths of justified interword glue.
    let js_latin = js && !p.composition.lua && !p.lmodern && !contains_japanese;
    let fine = p.composition.ptex_article && contains_japanese || js_latin;
    if fine {
        g.residual.resize(g.items.len(), 0.);
    }
    while i + 1 < points.len() {
        let Choice {
            next,
            ratio,
            columns,
            ..
        } = choices[i];
        let part = &points[next];
        let start = points[i].byte;
        let room = if i == 0 { first } else { width };
        let correction = correction[usize::from(i != 0)];
        let (ratio, columns, expansion) = if let Some(line) = optics.line(points[i].end, part) {
            let a = points[i].end;
            let mut total = metrics[part.visible - 1].sum - (metrics[a].sum - metrics[a].after);
            total.width -= part.trim;
            let fill = part.hard || next + 1 == points.len() || !justify;
            let (left, amount, glue, used) = line.pack(total, f64::from(room) + correction, fill);
            adjustments.push((left, amount));
            (glue, used.round().clamp(0., f64::from(room)) as u32, amount)
        } else {
            (ratio, columns, 0)
        };
        #[cfg(feature = "layout-trace")]
        if (p.article_ink && super::super::layout_trace::enabled())
            || ((article_prose || p.composition.xe || ragged_latin)
                && super::super::layout_trace::japanese())
        {
            let a = points[i].end;
            let b = part.visible;
            let total = metrics[b - 1].sum - (metrics[a].sum - metrics[a].after);
            let bp = |v: f64| v * f64::from(scale);
            // One entry per shaped cluster. A discretionary hyphen
            // contributes to the width only at the selected boundary.
            let clusters: Vec<_> = (a..b)
                .map(|k| {
                    let m = &metrics[k];
                    let advance = m.after + if k > a { m.before } else { SpaceBox::default() };
                    (
                        g.items[k].text_range.start,
                        bp(advance.width),
                        bp(advance.stretch),
                        bp(advance.shrink),
                    )
                })
                .collect();
            let record = if p.article_ink && super::super::layout_trace::enabled() {
                super::super::layout_trace::record
            } else {
                super::super::layout_trace::record_js
            };
            record(serde_json::json!({
                "kind": "break", "start": a, "end": b,
                "natural": bp(total.width - part.trim), "target": bp(f64::from(room) + correction),
                "stretch": bp(total.stretch), "shrink": bp(total.shrink),
                "ratio": ratio, "hyphenated": part.hyphenated, "clusters": clusters,
                "expansion": expansion, "protrusion": adjustments.last().map_or(0., |m| bp(f64::from(m.0))),
            }));
        }
        let first_fill = fills.partition_point(|&k| k < points[i].end);
        let after = fills.partition_point(|&k| k < points[next].visible);
        if first_fill < after {
            // Absolute panels have integer bounds, whereas TeX spreads
            // fractionally measured inter-section and footer glue.
            let delta = p
                .slide_format
                .map_or(0., |s| f64::from(s.width_delta) * 0.001 / f64::from(scale));
            let add = (f64::from(room - columns) + delta + correction).max(0.)
                / (after - first_fill) as f64;
            for &k in &fills[first_fill..after] {
                metrics[k].after.width += add;
            }
        }
        let columns = if first_fill < after { room } else { columns };
        if let Some(dash) = &part.dash {
            hyphens.push((part.visible, dash.glyph.clone()));
        }
        lines.push(Line {
            source: start..part.byte,
            visible_end: part.visible_byte,
            columns,
        });
        let mut cumulative = 0_f64;
        let mut set_glue = |glue: SpaceBox, implicit: bool| {
            let width = glue.at(ratio);
            if !fine || !ptex_cm || !width.is_finite() || width == glue.width {
                return width;
            }
            // pTeX rounds implicit kanjiskip at each boundary. Explicit
            // glue (including the skips alongside a kinsoku penalty)
            // shares TeX's running rounding error over the whole line.
            let flex = (width - glue.width) / sp;
            if implicit {
                glue.width + flex.round() * sp
            } else {
                let before = cumulative.round();
                cumulative += flex;
                glue.width + (cumulative.round() - before) * sp
            }
        };
        for k in points[i].end..points[next].end {
            let m = &metrics[k];
            let mut advance = set_glue(m.after, false) + optics.extra(k, expansion);
            if k + 1 < points[next].visible {
                let glue = metrics[k + 1].before;
                let kanji = m.class.japanese()
                    && metrics[k + 1].class.japanese()
                    && glue.width == 0.
                    && glue.shrink == pt * 0.5;
                let implicit =
                    kanji && m.class != Open && !matches!(metrics[k + 1].class, Close | Dot);
                let mut gap = set_glue(glue, implicit);
                if fine && !ptex_cm && kanji {
                    gap = (gap / sp).round() * sp;
                }
                if gap > 0. && ends.peek().is_some() {
                    while let Some(link) = ends.next_if(|link| link.glyphs.end <= k + 1) {
                        if link.glyphs.end == k + 1 {
                            let edge = (pos + advance.max(0.)).round() as u64;
                            link.trailing = ((pos + (advance + gap).max(0.)).round() as u64)
                                .saturating_sub(edge);
                        }
                    }
                }
                advance += gap;
            } else if k + 1 == part.visible {
                // The mark itself is drawn after this glyph. Retain
                // only its pair adjustment in the advance to its origin.
                advance -= part.trim + part.dash.as_ref().map_or(0., |d| f64::from(d.width));
            }
            pos += advance.max(0.);
            let x = pos.round() as u64;
            if fine {
                g.residual[k] = (pos - x as f64) as f32;
            }
            let w = x.saturating_sub(g.position(k));
            g.ends[k] = x;
            let item = &mut g.items[k];
            item.x_advance = (w as f64 / em(k)) as f32;
            if m.class.japanese() {
                item.x_offset = m.offset;
            }
        }
        i = next;
    }
    Some(typeset::Paragraph {
        lines,
        squared_slack: 0,
    })
}

use super::super::{Error, Geometry, Shaper};

/// Only an indivisible object can require a smaller em. Leave the nominal
/// size of every other run (including the equation number) untouched. Both
/// the PDF and editor use this adjusted run, preserving vector math and links.
pub(in super::super) fn fit_objects<'a, 'b>(
    ps: &[Paragraph],
    shapers: &[Shaper<'_, '_>],
    geometry: impl Fn(usize) -> &'a Geometry<'b>,
    all_objects: bool,
) -> Result<Option<Vec<Paragraph>>, Error>
where
    'b: 'a,
{
    let mut fitted: Option<Vec<Paragraph>> = None;
    for (i, p) in ps.iter().enumerate() {
        if p.slide.is_some()
            || (!all_objects
                && !p.display_math
                && p.composition.cell.is_none()
                && p.composition.label.is_none())
        {
            continue;
        }
        let g = geometry(i);
        let units = g.scale;
        let full = p.composition.column_width().map_or(g.width.get(), |w| {
            ((w / units).round() as u32).min(g.width.get())
        });
        let side = (p.composition.side.unwrap_or(p.side_inset as f32) / units).round();
        let body = full as f32 - side * if p.composition.left_only { 1. } else { 2. };
        for (k, r) in p.runs.iter().enumerate() {
            let Content::Object(object) = r.content else {
                continue;
            };
            let pt = r.size.unwrap_or(g.settings.size);
            let indent = if k == 0 {
                (p.composition.indent.unwrap_or(p.block.indent as f32) / units).ceil()
            } else {
                0.
            };
            let mut width = body - indent;
            if g.display_margin != 0
                && p.unbreakable_alignment()
                && side == 0.
                && indent == 0.
                && super::super::equations::Equation::with_margin(
                    u64::from(object.width),
                    full,
                    g.display_margin,
                    f64::from(pt) / f64::from(units),
                ) > full
            {
                continue;
            }
            if let Some(label) = p.end_label.as_deref()
                && p.ams_fields().is_none()
                && !p.tagged_equation()
            {
                let (_, advance) = p.display_label(label, shapers, g)?;
                width -= advance as f32 + shapers[0].face.units_per_em() as f32;
            }
            if object.width > 0
                && width > 1.
                && object.width as f32 * pt / 1000. / units > width - 0.001
            {
                let limit = if let Some(eq) = p.equation.as_ref() {
                    eq.max_em(body - indent, width, p.elastic_display(g.display_margin)) * units
                } else {
                    (width - 0.02) * units * 1000. / object.width as f32
                };
                if limit.is_finite() && limit > 0. && limit < pt {
                    fitted.get_or_insert_with(|| ps.to_vec())[i].runs[k].size = Some(limit);
                }
            }
        }
    }
    Ok(fitted)
}

/// Extra breakpoints are confined to a *single* overlong Unicode token
/// (often a path, DOI or identifier). Never split a grapheme, ligature or
/// math leaf. No synthetic hyphens or blank characters in copy and paste.
pub(in super::super) fn emergency(
    p: &Paragraph,
    g: &Glyphs,
    pieces: &mut Vec<Piece>,
    index: usize,
    first: u32,
    width: u32,
    budget: usize,
) -> Result<(), Error> {
    use unicode_segmentation::UnicodeSegmentation;
    let room = |k| u64::from(if k == 0 { first } else { width });
    if !pieces
        .iter()
        .enumerate()
        .any(|(k, b)| b.end_column - b.start_column > room(k))
    {
        return Ok(());
    }
    let mut out = Vec::with_capacity(pieces.len());
    let mut start = 0;
    let mut left = budget.saturating_sub(pieces.len());
    for (k, mut b) in std::mem::take(pieces).into_iter().enumerate() {
        if b.end_column - b.start_column > room(k) {
            let mut prev = g.boundary(start).ok_or(Error::Geometry)?;
            let mut byte = start;
            for (offset, _) in p.text[start..b.visible].grapheme_indices(true).skip(1) {
                let Some(stop) = g.boundary(start + offset) else {
                    continue;
                };
                let advance = g.position(stop) - g.position(prev);
                if advance == 0 {
                    continue;
                }
                if advance > room(out.len()) {
                    return Err(typeset::Error::TooWide {
                        paragraph: index,
                        source: byte..start + offset,
                        columns: advance as usize,
                    }
                    .into());
                }
                if b.start_column + advance >= b.end_column {
                    break;
                }
                left = left.checked_sub(1).ok_or(typeset::Error::PieceLimit)?;
                let end = start + offset;
                out.push(Piece {
                    end,
                    visible: end,
                    start_column: b.start_column,
                    end_column: b.start_column + advance,
                    hard: false,
                    last: false,
                    heading: false,
                    tracks_start: b.tracks_start,
                    tracks_end: b.tracks_start,
                });
                b.start_column += advance;
                prev = stop;
                byte = end;
            }
            if b.end_column - b.start_column > room(out.len()) {
                return Err(typeset::Error::TooWide {
                    paragraph: index,
                    source: byte..b.visible,
                    columns: (b.end_column - b.start_column) as usize,
                }
                .into());
            }
        }
        start = b.end;
        out.push(b);
    }
    *pieces = out;
    Ok(())
}
