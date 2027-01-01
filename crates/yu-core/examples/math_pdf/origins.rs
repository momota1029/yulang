//! Resolve explicit source scopes against the final advance rectangles.
//! Neither the text nor the ordinal of a paragraph identifies its origin.
#[cfg(not(target_arch = "wasm32"))]
mod panels;
#[cfg(any(target_arch = "wasm32", test))]
mod spelling;
#[cfg(any(target_arch = "wasm32", test))]
pub(crate) use spelling::Spelling;

use serde::Serialize;
use std::{ops::Range, path::Path};
use yu_core::effect::nominal::syntax::SourceFile;
use yu_core::typeset::pdf::Placement;

#[derive(Default)]
pub(super) struct Origins {
    collect: bool,
    files: Vec<SourceFile>,
    stack: Vec<Site>,
    runs: Vec<Run>,
    #[cfg(not(target_arch = "wasm32"))]
    panels: Vec<Option<(Range<usize>, u32, u32)>>,
    #[cfg(not(target_arch = "wasm32"))]
    slides: Vec<Vec<Option<Range<usize>>>>,
}

/// UTF-8 ranges in the entry manuscript. Coordinates are editable only as
/// a pair. A computed position can still navigate to its command.
pub use yumark_editor::PanelSource;

#[derive(Clone)]
struct Site {
    file: Option<SourceFile>,
    span: Range<usize>,
    literal: bool,
    consumed: usize,
}

#[derive(Clone)]
struct Run {
    spelling: bool,
    paragraph: usize,
    bytes: Range<usize>,
    sites: Vec<Site>,
    // After a glyph with a different source width, track both byte
    // boundaries. The source count excludes the gaps tracked below.
    widths: Vec<(usize, usize)>,
    // (visible byte boundary, cumulative bytes of comments and indentation).
    // These gaps belong to neither adjacent glyph.
    gaps: Vec<(usize, usize)>,
}

#[derive(Serialize)]
pub(super) struct Map<'a, Entries = Vec<Entry>> {
    pub file: &'a str,
    pub entries: Entries,
}

#[derive(Serialize)]
pub struct Entry {
    #[serde(
        skip_serializing_if = "Option::is_none",
        serialize_with = "serialize_file"
    )]
    pub(super) file: Option<SourceFile>,
    pub source: Range<usize>,
    pub kind: &'static str,
    pub placement: Placement,
}

#[allow(dead_code)] // Used by the interactive targets only.
impl Entry {
    /// Source file of a child module. None denotes the entry manuscript.
    pub fn file(&self) -> Option<&Path> {
        self.file.as_deref()
    }

    pub(super) fn distance(
        &self,
        root: &Path,
        path: &Path,
        offset: usize,
    ) -> Option<(usize, usize)> {
        if self.file.as_deref().unwrap_or(root) != path {
            return None;
        }
        let closest = offset.clamp(
            self.source.start,
            self.source.end.saturating_sub(1).max(self.source.start),
        );
        Some((offset.abs_diff(closest), self.source.len()))
    }

    // The preview sends the path, never the rest of the source file.
    // Comparing the whole source at every glyph would be quadratic.
    pub(super) fn same_location(&self, other: &Self) -> bool {
        self.source == other.source
            && self.kind == other.kind
            && self.placement == other.placement
            && self.file.as_deref().map(Path::as_os_str)
                == other.file.as_deref().map(Path::as_os_str)
    }
}

fn serialize_file<S: serde::Serializer>(
    file: &Option<SourceFile>,
    out: S,
) -> Result<S::Ok, S::Error> {
    file.as_deref().serialize(out)
}

pub(super) fn site<'a>(
    spec: &str,
    source: &str,
    files: &'a [SourceFile],
) -> Result<(bool, Range<usize>, Option<&'a SourceFile>), String> {
    let mut parts = spec.split(':');
    let literal = match parts.next() {
        Some("text") => true,
        Some("embed") => false,
        _ => return Err("invalid origin kind".into()),
    };
    let mut offset = || {
        parts
            .next()
            .and_then(|v| v.parse::<usize>().ok())
            .ok_or("invalid origin offset")
    };
    let span = offset()?..offset()?;
    let file = parts
        .next()
        .map(|id| {
            id.parse::<usize>()
                .ok()
                .and_then(|n| n.checked_sub(1))
                .and_then(|i| files.get(i))
                .ok_or("invalid source file")
        })
        .transpose()?;
    let text = file.map_or(source, SourceFile::text);
    if parts.next().is_some() || text.get(span.clone()).is_none() {
        return Err(format!("invalid source range {span:?}"));
    }
    Ok((literal, span, file))
}

impl Origins {
    /// Plain --flow only tracks active sites for diagnostic locations.
    pub fn new(collect: bool, files: Vec<SourceFile>) -> Self {
        Self {
            collect,
            files,
            ..Self::default()
        }
    }

    pub fn enter(&mut self, spec: &str, source: &str) -> Result<(), String> {
        let (literal, span, file) = site(spec, source, &self.files)?;
        if self.stack.last().is_some_and(|s| s.literal) {
            return Err("nested source inside literal".into());
        }
        self.stack.push(Site {
            file: file.cloned(),
            span,
            literal,
            consumed: 0,
        });
        Ok(())
    }

    // Capture the enclosing site before any nested drawing or text sites
    // enter the stack. The ordinary hit map deliberately includes both.
    pub(super) fn panel(&mut self, panel: yu_core::typeset::pdf::mixed::Panel) {
        #[cfg(not(target_arch = "wasm32"))]
        if self.collect {
            debug_assert_eq!(panel.id, self.panels.len());
            self.panels.push(
                self.stack
                    .last()
                    .filter(|s| !s.literal && s.file.is_none())
                    .map(|s| (s.span.clone(), panel.x, panel.y)),
            );
        }
        #[cfg(target_arch = "wasm32")]
        let _ = panel;
    }

    pub fn current(&self) -> Option<Range<usize>> {
        self.stack.last().map(|s| s.span.clone())
    }

    /// Inline delimiters consume source bytes without adding selectable
    /// text. Validate them before advancing the next literal's offset.
    pub fn separator(&mut self, source: &str, separator: &str) -> Result<(), String> {
        if let Some(last) = self.stack.last_mut().filter(|s| self.collect && s.literal) {
            let source = last.file.as_ref().map_or(source, SourceFile::text);
            let input = &source[last.span.start + last.consumed..last.span.end];
            if !input.starts_with(separator) {
                return Err(format!(
                    "expected separator {separator:?} at {:?}",
                    last.span
                ));
            }
            last.consumed += separator.len();
        }
        Ok(())
    }

    pub fn leave(&mut self) -> Result<(), String> {
        let last = self.stack.pop().ok_or("unmatched end of source range")?;
        if self.collect && last.literal && last.consumed != last.span.len() {
            return Err(format!("incomplete literal at {:?}", last.span));
        }
        Ok(())
    }

    pub fn record(
        &mut self,
        paragraph: usize,
        bytes: Range<usize>,
        text: Option<&str>,
        source: &str,
    ) -> Result<(), String> {
        if !self.collect || bytes.is_empty() {
            return Ok(());
        }
        if self.stack.is_empty() {
            return Err(format!("no origin in paragraph {}", paragraph + 1));
        }
        let mut sites = self.stack.clone();
        let mut widths = Vec::new();
        let mut gaps = Vec::new();
        if let Some(last) = self.stack.last_mut().filter(|s| s.literal) {
            let source = last.file.as_ref().map_or(source, SourceFile::text);
            let input = &source[last.span.start + last.consumed..last.span.end];
            let value = text.ok_or("expected text for literal origin")?;
            let mut at = 0;
            // Keep the full spelling of each escape or typographic dash
            // selectable, even if its UTF-8 representation grew shorter.
            let base = last.span.start + last.consumed;
            let mut skipped = 0;
            for (index, ch) in value.char_indices() {
                // A continuation line in a list keeps its newline, but its
                // indentation belongs to the list structure. Preserve any
                // indentation actually rendered in ordinary paragraphs.
                if source[..base + at].ends_with(['\n', '\r']) && !input[at..].starts_with(ch) {
                    let rest = &input[at..];
                    let indent = rest.len() - rest.trim_start_matches([' ', '\t']).len();
                    if indent > 0 {
                        at += indent;
                        skipped += indent;
                        gaps.push((index, skipped));
                    }
                }
                while let Some((kind, end)) = yu_syntax::yumark_comment(source, base + at) {
                    if kind == yu_syntax::SyntaxKind::Error || end > last.span.end {
                        return Err(format!("invalid comment at {:?}", last.span));
                    }
                    skipped += end - (base + at);
                    at = end - base;
                    gaps.push((index, skipped));
                }
                let rest = &input[at..];
                let width = match ch {
                    '$' if rest.starts_with(r"\$") => 2,
                    '\n' if rest.starts_with("\r\n") => 2,
                    '–' if rest.starts_with("--") => 2,
                    '—' if rest.starts_with("---") => 3,
                    _ if rest.starts_with(ch) => ch.len_utf8(),
                    _ => return Err(format!("literal differs from source at {:?}", last.span)),
                };
                at += width;
                if width != ch.len_utf8() {
                    widths.push((index + ch.len_utf8(), at - skipped));
                }
            }
            last.consumed += at;
            let site = sites.last_mut().unwrap();
            site.span = site.span.start + site.consumed..site.span.start + last.consumed;
        }
        self.runs.push(Run {
            spelling: false,
            paragraph,
            bytes,
            sites,
            widths,
            gaps,
        });
        Ok(())
    }

    // record() consumed and validated the original spelling. The displayed
    // caption maps to that entire span, never to synthetic UTF-8 offsets.
    pub fn generated_caption(&mut self, paragraph: usize, bytes: Range<usize>) {
        if let Some(run) = self
            .runs
            .last_mut()
            .filter(|r| r.paragraph == paragraph && r.bytes == bytes)
        {
            for site in &mut run.sites {
                site.literal = false;
            }
            run.widths.clear();
            run.gaps.clear();
        }
    }

    pub fn finish(&self) -> Result<(), String> {
        if !self.stack.is_empty() {
            return Err("unclosed source range".into());
        }
        Ok(())
    }

    pub fn project(&self, p: Placement, anchor: Option<(usize, usize)>, entries: &mut Vec<Entry>) {
        // Resolve against the call that created the attachment, keeping
        // the note's own paragraph and cluster range in the emitted map.
        let (paragraph, bytes) = match anchor {
            Some((owner, at)) => (owner, at..at + 1),
            None => (p.paragraph, p.bytes.clone()),
        };
        let i = self
            .runs
            .partition_point(|r| (r.paragraph, r.bytes.end) <= (paragraph, bytes.start));
        for r in &self.runs[i..] {
            if r.paragraph != paragraph || r.bytes.start >= bytes.end {
                break;
            }
            // An attached note remains visible, but its glyphs are not
            // additional copies of the first byte in the open command.
            if anchor.is_some() && r.spelling {
                continue;
            }
            for site in r.sites.iter().rev() {
                let (span, kind) = if site.literal {
                    let a = bytes.start.max(r.bytes.start) - r.bytes.start;
                    let b = bytes.end.min(r.bytes.end) - r.bytes.start;
                    let start = site.span.start;
                    let offset = |byte| {
                        let i = r.widths.partition_point(|&(end, _)| end <= byte);
                        if i == 0 {
                            start + byte
                        } else {
                            let (visible, original) = r.widths[i - 1];
                            start + original + (byte - visible)
                        }
                    };
                    let gap = |byte, after| {
                        let count = r
                            .gaps
                            .partition_point(|&(at, _)| at < byte || after && at == byte);
                        if count == 0 { 0 } else { r.gaps[count - 1].1 }
                    };
                    (
                        offset(a) + gap(a, true)..offset(b) + gap(b, false),
                        if r.spelling { "spelling" } else { "literal" },
                    )
                } else {
                    (site.span.clone(), "embedding")
                };
                entries.push(Entry {
                    file: site.file.clone(),
                    source: span,
                    kind,
                    placement: p.clone(),
                });
            }
        }
    }
}

#[cfg(test)]
#[test]
fn a_run_in_separator_advances_only_the_expected_source_space() {
    let source = r"\paragraph_title[Step] 本文";
    let start = source.find(" 本").unwrap();
    let mut sites = Origins::new(true, Vec::new());
    sites
        .enter(&format!("text:{start}:{}", source.len()), source)
        .unwrap();
    assert!(sites.separator(source, " & ").is_err());
    sites.separator(source, " ").unwrap();
    assert!(sites.separator(source, " ").is_err());
    sites
        .record(0, 0.."本文".len(), Some("本文"), source)
        .unwrap();
    sites.leave().unwrap();
    let span = sites.runs[0].sites.last().unwrap().span.clone();
    assert_eq!(&source[span], "本文");
}

#[cfg(test)]
#[test]
fn dashes_and_escapes_project_to_complete_original_spellings() {
    let source = "頁--A---\\$\r\n--後–";
    let visible = "頁–A—$\n–後–";
    let mut sites = Origins::new(true, Vec::new());
    sites
        .enter(&format!("text:0:{}", source.len()), source)
        .unwrap();
    sites
        .record(0, 0..visible.len(), Some(visible), source)
        .unwrap();
    sites.leave().unwrap();
    let mut entries = Vec::new();
    for (at, c) in visible.char_indices() {
        sites.project(
            Placement {
                paragraph: 0,
                bytes: at..at + c.len_utf8(),
                page: 0,
                row: 0,
                left: 0.,
                right: 1.,
                top: 0.,
                bottom: 1.,
            },
            None,
            &mut entries,
        );
    }
    let parts: Vec<_> = entries.iter().map(|e| &source[e.source.clone()]).collect();
    assert_eq!(
        parts,
        ["頁", "--", "A", "---", "\\$", "\r\n", "--", "後", "–"]
    );
}

#[cfg(test)]
#[test]
fn editing_one_scope_rebases_neighbors_and_note_anchors_in_different_units() {
    use yu_core::typeset::pdf::mixed::Paragraph;

    let input = r"\x()t";
    let mut sites = Origins::new(true, Vec::new());
    sites.enter("embed:0:4", input).unwrap();
    sites.record(0, 0..1, None, input).unwrap();
    sites.leave().unwrap();
    sites.enter("text:4:5", input).unwrap();
    sites.record(0, 1..2, Some("t"), input).unwrap();
    sites.leave().unwrap();
    let mut paragraphs = [Paragraph::default(), Paragraph::default()];
    paragraphs[0].text("Xt");
    paragraphs[1].bottom_at = Some((0, 1));
    let text = r"\式(";
    sites
        .show_spelling(
            &mut paragraphs,
            Spelling {
                file: None,
                span: 0..4,
                text,
                display: false,
            },
        )
        .unwrap();
    assert_eq!(paragraphs[0].plain_text(), r"\式(t");
    assert_eq!(paragraphs[1].bottom_at, Some((0, text.len())));
    assert!(sites.runs[0].spelling);
    assert_eq!(sites.runs[0].sites[0].span, 0..text.len());
    let tail = text.len()..text.len() + 1;
    assert_eq!(sites.runs[1].bytes, tail);
    assert_eq!(sites.runs[1].sites[0].span, tail);
}
