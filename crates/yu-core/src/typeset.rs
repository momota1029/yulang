//! Line and page layout of already rendered paragraphs. See spec/yumark.md
//! and Yulang.LineBreaking. The input strings remain owned by the caller.
use crate::pagination::{self, Layout, paginate};
use std::{cmp::Reverse, num::NonZeroU32, ops::Range};
use unicode_linebreak::{BreakClass, BreakOpportunity, break_property, linebreaks};
use unicode_segmentation::UnicodeSegmentation;
use unicode_width::UnicodeWidthStr;

#[doc(hidden)]
pub mod alphabet;
pub mod deferred;
#[cfg(feature = "syntax")]
pub mod html;
mod joint;
mod policy;
#[cfg(feature = "syntax")]
pub(crate) mod tex_symbols;
pub use policy::Policy;
use policy::Weighted;

#[cfg(any(feature = "syntax", feature = "pdf"))]
#[doc(hidden)]
pub fn web_address(address: &str) -> bool {
    // Keep HTML links, PDF actions and TeX output on the same input subset.
    // URI fragments are allowed (http::Uri itself discards them).
    address.len() <= 4096
        && address
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || b"-._~:/?#[]@!$&'()*+,;=%".contains(&b))
        && address.parse::<http::Uri>().is_ok_and(|u| {
            matches!(u.scheme_str(), Some("https" | "http"))
                && u.host().is_some_and(|h| !h.is_empty())
                && u.authority().is_some_and(|a| !a.as_str().contains('@'))
        })
}

#[derive(Clone, Copy)]
enum Mode<'a> {
    Staged,
    Joint,
    Weighted(Weighted<'a>),
}

#[cfg(feature = "pdf")]
pub mod pdf;

#[derive(Debug, PartialEq, Eq)]
pub struct Document {
    pub paragraphs: Vec<Paragraph>,
    pub pages: Layout,
}

#[derive(Debug, PartialEq, Eq)]
pub struct Paragraph {
    pub lines: Vec<Line>,
    /// Omits the last line of this paragraph, even when it ends on a page break.
    pub squared_slack: u128,
}

#[derive(Debug, PartialEq, Eq)]
pub struct Line {
    /// Contiguous byte range in the rendered paragraph, including separators.
    pub source: Range<usize>,
    /// Exclusive end of the part to display.
    pub visible_end: usize,
    /// Natural advance after punctuation compression, before justification.
    pub columns: u32,
}

#[derive(Debug, PartialEq, Eq)]
pub enum Error {
    TooWide {
        paragraph: usize,
        source: Range<usize>,
        columns: usize,
    },
    NoPagination,
    InvalidPolicy,
    /// A joint search would need more than eight million trace entries.
    StateLimit,
    PieceLimit,
    Resource(pagination::Limit),
}

/// Fix each paragraph's optimal lines before selecting page breaks.
/// The budget counts indivisible pieces across the whole document.
/// Each paragraph, even an empty string, contributes at least one.
pub fn typeset(
    paragraphs: &[impl AsRef<str>],
    columns: NonZeroU32,
    height: NonZeroU32,
    max_pieces: usize,
) -> Result<Document, Error> {
    layout_by(
        paragraphs,
        columns,
        height,
        max_pieces,
        Mode::Staged,
        |_, _, s| Ok(Advance::plain(s.width())),
    )
}

/// Optimize page count before line count. The original two-stage API
/// remains available for comparison and large fixed-line previews.
pub fn typeset_joint(
    paragraphs: &[impl AsRef<str>],
    columns: NonZeroU32,
    height: NonZeroU32,
    max_pieces: usize,
) -> Result<Document, Error> {
    layout_by(
        paragraphs,
        columns,
        height,
        max_pieces,
        Mode::Joint,
        |_, _, s| Ok(Advance::plain(s.width())),
    )
}

/// Use the same policy as the print renderer on fixed columns.
/// Fixed columns have no expandable tracking positions.
pub fn typeset_weighted(
    paragraphs: &[impl AsRef<str>],
    columns: NonZeroU32,
    height: NonZeroU32,
    max_pieces: usize,
    policy: Policy,
    headings: &[bool],
) -> Result<Document, Error> {
    let weighted = Weighted {
        policy,
        headings,
        em: 0,
        height: height.get() as u64 * 1000,
    };
    layout_by(
        paragraphs,
        columns,
        height,
        max_pieces,
        Mode::Weighted(weighted),
        |_, _, s| Ok(Advance::plain(s.width())),
    )
}

// Keep break opportunities, trailing space handling and both optimization
// stages identical for columns and integer font units.
fn layout_by<'a, E: From<Error>>(
    paragraphs: &'a [impl AsRef<str>],
    columns: NonZeroU32,
    height: NonZeroU32,
    max_pieces: usize,
    mode: Mode<'_>,
    mut advance: impl FnMut(usize, usize, &'a str) -> Result<Advance, E>,
) -> Result<Document, E> {
    if paragraphs.len() > max_pieces {
        return Err(Error::PieceLimit.into());
    }
    let weighted = match mode {
        Mode::Weighted(w) => {
            w.validate(paragraphs.len())?;
            Some(w)
        }
        _ => None,
    };
    let mut output = reserve(paragraphs.len())?;
    let mut lengths = reserve(paragraphs.len())?;
    let mut remaining = max_pieces;
    let mut all = Vec::new();
    for (index, paragraph) in paragraphs.iter().enumerate() {
        let mut pieces = measure(
            paragraph.as_ref(),
            index,
            columns.get(),
            remaining,
            true,
            &mut advance,
        )?;
        remaining -= pieces.len();
        if let Some(w) = weighted {
            pieces
                .iter_mut()
                .for_each(|p| p.heading = w.headings[index]);
        } else {
            let wrapped = wrap(&pieces, columns.get(), columns.get())?;
            lengths.push(
                u32::try_from(wrapped.lines.len())
                    .ok()
                    .and_then(NonZeroU32::new)
                    .ok_or(Error::Resource(pagination::Limit::Lines))?,
            );
            output.push(wrapped);
        }
        if !matches!(mode, Mode::Staged) {
            all.try_reserve(pieces.len())
                .map_err(|_| Error::Resource(pagination::Limit::Allocation))?;
            all.extend(pieces);
        }
    }
    if weighted.is_some() && !all.is_empty() {
        return Ok(joint::solve(&all, columns.get(), height.get(), weighted)?);
    }
    let pages = paginate(height, &lengths, max_pieces).map_err(Error::Resource)?;
    if matches!(mode, Mode::Joint) {
        // No reflow can beat this lower bound. At equal total line count,
        // each paragraph must already use its minimum count independently.
        let lines = output.iter().map(|p| p.lines.len()).sum::<usize>();
        let least = lines.div_ceil(height.get() as usize);
        if all.len() > lines && pages.as_ref().is_none_or(|p| p.lines.len() > least) {
            return Ok(joint::solve(&all, columns.get(), height.get(), None)?);
        }
    }
    let pages = pages.ok_or(Error::NoPagination)?;
    Ok(Document {
        paragraphs: output,
        pages,
    })
}

fn reserve<T>(size: usize) -> Result<Vec<T>, Error> {
    let mut v = Vec::new();
    v.try_reserve_exact(size)
        .map_err(|_| Error::Resource(pagination::Limit::Allocation))?;
    Ok(v)
}

// Cumulative columns include internal spaces. At a line end the width
// stops before the final run of ASCII spaces and any hard separator.
struct Piece {
    end: usize,
    visible: usize,
    start_column: u64,
    end_column: u64,
    hard: bool,
    last: bool,
    heading: bool,
    tracks_start: u64,
    tracks_end: u64,
}

struct Advance {
    width: usize,
    // Savings only when the preceding piece belongs to this line.
    join: usize,
    // Extra advance at the same boundary, omitted at line start.
    pad: usize,
    tracks: u64,
    before: bool,
}

impl Advance {
    fn plain(width: usize) -> Self {
        Self {
            width,
            join: 0,
            pad: 0,
            tracks: 0,
            before: false,
        }
    }
}

fn measure<'a, E: From<Error>>(
    text: &'a str,
    paragraph: usize,
    width: u32,
    budget: usize,
    soft_breaks: bool,
    advance: &mut impl FnMut(usize, usize, &'a str) -> Result<Advance, E>,
) -> Result<Vec<Piece>, E> {
    let mut pieces = Vec::new();
    let mut boundaries = text
        .grapheme_indices(true)
        .map(|(i, _)| i)
        .chain(std::iter::once(text.len()))
        .peekable();
    let mut start = 0;
    let mut column = 0u64;
    let mut tracks_end = 0;
    // The Unicode iterator has no break for the empty string.
    let empty = text.is_empty().then_some((0, BreakOpportunity::Mandatory));
    for (end, kind) in linebreaks(text).chain(empty) {
        // A label is one box. Shaping at an optional line boundary would
        // lose kerning across it, e.g. in a hyphen followed by a capital.
        if !soft_breaks && kind != BreakOpportunity::Mandatory {
            continue;
        }
        while boundaries.next_if(|&i| i < end).is_some() {}
        if boundaries.peek() != Some(&end) {
            continue;
        }
        if pieces.len() == budget {
            return Err(Error::PieceLimit.into());
        }
        let hard = kind == BreakOpportunity::Mandatory;
        let raw = &text[start..end];
        let content = if hard {
            raw.strip_suffix("\r\n").unwrap_or_else(|| {
                raw.strip_suffix(|c: char| {
                    matches!(
                        break_property(c as u32),
                        BreakClass::Mandatory
                            | BreakClass::CarriageReturn
                            | BreakClass::LineFeed
                            | BreakClass::NextLine
                    )
                })
                .unwrap_or(raw)
            })
        } else {
            raw
        };
        let body = content.trim_end_matches(' ');
        let Advance {
            width: columns,
            join,
            pad,
            tracks,
            before,
        } = advance(paragraph, start, body)?;
        if columns > width as usize {
            return Err(Error::TooWide {
                paragraph,
                source: start..start + body.len(),
                columns,
            }
            .into());
        }
        let spaces = advance(paragraph, start + body.len(), &content[body.len()..])?;
        let tracks_start = tracks_end + u64::from(before);
        tracks_end = tracks_start + tracks;
        let start_column = column - join as u64 + pad as u64;
        let end_column = start_column + columns as u64;
        pieces
            .try_reserve(1)
            .map_err(|_| Error::Resource(pagination::Limit::Allocation))?;
        pieces.push(Piece {
            end,
            visible: start + body.len(),
            start_column,
            end_column,
            hard,
            last: end == text.len(),
            heading: false,
            tracks_start,
            tracks_end,
        });
        column = end_column + spaces.width as u64;
        start = end;
    }
    Ok(pieces)
}

#[derive(Clone, Copy, Default)]
struct Choice {
    lines: usize,
    cost: u128,
    next: usize,
}

impl Choice {
    fn key(self) -> (usize, u128, Reverse<usize>) {
        (self.lines, self.cost, Reverse(self.next))
    }
}

// Each piece fits on its own, so every suffix is reachable. Moving the
// start left can only move the furthest legal end left. Shortening the
// first line of a suffix or dropping it cannot increase its line count.
// A first-line indent reduces the width for i = 0 only. The caller
// checks the first piece fits. All later suffixes keep their full width.
fn wrap(pieces: &[Piece], columns: u32, first_columns: u32) -> Result<Paragraph, Error> {
    let n = pieces.len();
    let mut table = reserve(n + 1)?;
    table.resize(n + 1, Choice::default());
    let mut end = n;
    for i in (0..n).rev() {
        let columns = if i == 0 { first_columns } else { columns };
        let start = pieces[i].start_column;
        if pieces[i].hard {
            end = i + 1;
        }
        while pieces[end - 1].end_column - start > columns as u64 {
            end -= 1;
        }
        let candidate = |j: usize| {
            let used = pieces[j - 1].end_column - start;
            let penalty = if j == n {
                0
            } else {
                (columns as u128 - used as u128).pow(2)
            };
            Choice {
                lines: 1 + table[j].lines,
                cost: penalty + table[j].cost,
                next: j,
            }
        };
        let mut best = candidate(end);
        for j in (i + 1..end).rev() {
            if table[j].lines > table[end].lines {
                break;
            }
            let other = candidate(j);
            if other.key() < best.key() {
                best = other;
            }
        }
        table[i] = best;
    }
    let mut lines = reserve(table[0].lines)?;
    let mut i = 0;
    let mut start = 0;
    while i < n {
        let next = table[i].next;
        let last = &pieces[next - 1];
        lines.push(Line {
            source: start..last.end,
            visible_end: last.visible,
            columns: (last.end_column - pieces[i].start_column) as u32,
        });
        i = next;
        start = last.end;
    }
    Ok(Paragraph {
        lines,
        squared_slack: table[0].cost,
    })
}
