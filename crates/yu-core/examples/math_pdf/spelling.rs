//! Typeset the spelling of one embedding. All offsets here are UTF-8 bytes.
#[cfg(not(target_arch = "wasm32"))]
mod draft;
#[cfg(any(target_arch = "wasm32", test))]
mod projection;

#[cfg(not(target_arch = "wasm32"))]
use super::proof::Preview;
use super::{origins::Entry, proof::Proof};
#[cfg(not(target_arch = "wasm32"))]
use std::{collections::HashMap, sync::Arc};
use std::{
    fmt::Write,
    ops::Range,
    path::{Path, PathBuf},
};
use yu_core::effect::nominal::syntax::SourceFile;

#[derive(Clone, Debug, serde::Deserialize)]
pub struct Reveal {
    pub file: PathBuf,
    pub start: usize,
    pub end: usize,
}

#[cfg(not(target_arch = "wasm32"))]
pub(crate) struct DraftMapping {
    target: Reveal,
    source: String,
    replacement: Replacement,
}

impl Reveal {
    #[cfg(not(target_arch = "wasm32"))]
    pub(crate) fn compose(
        &self,
        canonical: &Proof,
        editor: &mut Preview,
        files: &HashMap<PathBuf, Arc<str>>,
        english: bool,
    ) -> Option<Proof> {
        let original = files.get(&self.file)?;
        let target = self.start..self.end;
        let raw = original.get(target.clone())?;
        let root = Path::new(&canonical.entry);
        let (entry, block) = self.embedding(canonical, raw)?;
        // Only extend block eligibility to an actual placed panel. A user
        // command with the same spelling elsewhere keeps the ordinary rules.
        if block
            && placement(raw)
            && !canonical.frame.area.panels.iter().any(|area| {
                area.page == entry.placement.page
                    && (area.first..area.end).contains(&entry.placement.paragraph)
            })
        {
            return None;
        }
        let (source, replacement) = replace(original, target, block);
        let mut temporary = files.clone();
        temporary.insert(self.file.clone(), source.into());
        let mut view = editor.compose(&temporary, english).ok()?;
        if view.entry != canonical.entry {
            return None;
        }
        self.restore(
            root,
            original,
            entry.file.as_ref(),
            &replacement,
            &mut view.entries,
        )?;
        Some(view)
    }

    fn embedding<'a>(&self, canonical: &'a Proof, raw: &str) -> Option<(&'a Entry, bool)> {
        let root = Path::new(&canonical.entry);
        let entry = canonical.entries.iter().find(|e| {
            e.kind == "embedding" && e.source == (self.start..self.end) && self.owns(root, e)
        })?;
        let block = raw.starts_with("$$")
            || !canonical.entries.iter().any(|e| {
                e.placement.paragraph == entry.placement.paragraph
                    && self.owns(root, e)
                    && (e.source.end <= self.start || e.source.start >= self.end)
            });
        eligible(raw, block).then_some((entry, block))
    }

    fn owns(&self, root: &Path, entry: &Entry) -> bool {
        entry.file.as_deref().unwrap_or(root) == self.file
    }

    fn restore(
        &self,
        root: &Path,
        original: &str,
        file: Option<&SourceFile>,
        replacement: &Replacement,
        entries: &mut [Entry],
    ) -> Option<()> {
        // Enclosing sites may straddle the edit. A boundary strictly
        // inside the synthetic code has no counterpart in the original.
        let offset = |pos: usize| {
            if pos <= self.start {
                Some(pos)
            } else {
                self.end.checked_add(pos.checked_sub(replacement.end)?)
            }
        };
        // A flow newline always occupies one byte, even for CRLF source.
        let raw = original.get(self.start..self.end)?;
        let omitted: Vec<_> = raw
            .match_indices("\r\n")
            .enumerate()
            .map(|(n, (at, _))| at - n)
            .collect();
        let visible = raw.len() - omitted.len();
        let leading = raw.len() - raw.trim_start_matches(['\r', '\n']).len();
        let leading = leading - raw[..leading].matches("\r\n").count();
        let mut run: Option<(usize, usize)> = None;
        for e in entries.iter_mut().filter(|e| self.owns(root, e)) {
            let source = if e.kind == "embedding" && e.source == replacement.call {
                let p = &e.placement;
                // A reused argument can be rendered twice even within a
                // single paragraph. A display owns its paragraph from byte 0.
                let origin = match run {
                    Some((paragraph, at))
                        if p.paragraph == paragraph
                            && p.bytes.start < at.checked_add(visible)? =>
                    {
                        at
                    }
                    _ if replacement.call.start != self.start => 0,
                    _ => p.bytes.start.checked_sub(leading)?,
                };
                run = Some((p.paragraph, origin));
                let byte = |pos: usize| {
                    let at = pos.checked_sub(origin)?;
                    if at > visible {
                        return None;
                    }
                    self.start
                        .checked_add(at + omitted.partition_point(|&i| i < at))
                };
                let span = byte(p.bytes.start)?..byte(p.bytes.end)?;
                if span.is_empty() || span.end > self.end {
                    return None;
                }
                e.kind = "spelling";
                span
            } else {
                offset(e.source.start)?..offset(e.source.end)?
            };
            original.get(source.clone())?;
            // A child entry carries the revision as well as the path.
            // Keep its source ranges relative to the same original bytes.
            e.file = file.cloned();
            e.source = source;
        }
        (run.is_some() || raw.trim().is_empty()).then_some(())
    }
}

fn placement(raw: &str) -> bool {
    raw.starts_with(r"\place(") && raw.strip_suffix(';').unwrap_or(raw).ends_with('}')
}

fn eligible(raw: &str, block: bool) -> bool {
    let panel = block && placement(raw);
    if !raw.starts_with(['\\', '$', '['])
        || raw.len() < 2
        || raw.starts_with("$$:")
        || (!panel && !raw.starts_with("$$") && raw.contains(['\n', '\r']))
        || (panel && raw.contains("$$:"))
        || raw.split('\\').skip(1).any(numbered)
    {
        return false;
    }
    // A standalone command can have effects on subsequent sections.
    // Match the browser's narrow exception for plain front matter.
    if block && !panel && !raw.starts_with('$') {
        let Some((name, text)) = raw.split_once(':') else {
            return false;
        };
        return matches!(
            name,
            "\\title" | "\\author" | "\\affiliation" | "\\abstract" | "\\keywords"
        ) && text.starts_with([' ', '\t'])
            && !text.trim().is_empty()
            && !text.contains(['$', '\\']);
    }
    true
}

// Removing a label, citation or note can change the rest of the book.
// Check each qualified command component at an identifier boundary.
fn numbered(mut command: &str) -> bool {
    loop {
        let end = command
            .find(|c| !unicode_ident::is_xid_continue(c))
            .unwrap_or(command.len());
        let (name, tail) = command.split_at(end);
        if matches!(
            name,
            "label" | "tag" | "bib" | "bibliography" | "bibliography_with" | "note"
        ) {
            return true;
        }
        let Some(next) = tail.strip_prefix("::").filter(|_| !name.is_empty()) else {
            return false;
        };
        command = next;
    }
}

// Match write_text in std::mark. A stray carriage return is also a
// newline here, so the draft cannot smuggle a command across records.
fn records(text: &str) -> String {
    let mut out = String::new();
    for (i, line) in text.replace("\r\n", "\n").split(['\r', '\n']).enumerate() {
        if i != 0 {
            out.push_str("newline\n");
        }
        writeln!(out, "text {line}").unwrap();
    }
    out
}

struct Replacement {
    call: Range<usize>,
    end: usize,
}

#[cfg(not(target_arch = "wasm32"))]
fn replace(original: &str, target: Range<usize>, block: bool) -> (String, Replacement) {
    let mut text = original[..target.start].to_owned();
    if block {
        // Blank lines inside a slide consume pairs of line breaks. An
        // unmatched break would give the synthetic paragraph a leading
        // byte, shifting every mapped cluster and its later drafts.
        let odd = placement(&original[target.clone()])
            && text
                .rsplit('\n')
                .take_while(|s| s.trim_matches([' ', '\t', '\r']).is_empty())
                .count()
                % 2
                == 1;
        text.push_str(if odd { "\n" } else { "\n\n" });
    }
    let start = text.len();
    text.push_str("\\std::text::str::repeat(\"");
    for c in original[target.clone()].chars() {
        write!(text, "\\u{{{:x}}}", u32::from(c)).unwrap();
    }
    text.push_str("\", 1);");
    let call = start..text.len();
    if block {
        // A single embedding requests RenderBlock. The empty second
        // inline makes a text paragraph, even between adjacent prose.
        text.push_str("\\std::text::str::repeat(\"\", 1);\n\n");
    }
    let end = text.len();
    text.push_str(&original[target.end..]);
    (text, Replacement { call, end })
}

#[cfg(all(test, not(target_arch = "wasm32")))]
mod tests {
    use super::*;
    use yu_core::typeset::pdf::Placement;

    pub(super) fn site(source: Range<usize>, paragraph: usize, bytes: Range<usize>) -> Entry {
        Entry {
            file: None,
            kind: "embedding",
            source,
            placement: Placement {
                paragraph,
                bytes,
                page: 0,
                row: 0,
                left: 0.,
                right: 1.,
                top: 0.,
                bottom: 1.,
            },
        }
    }

    #[test]
    fn reject_numbered_and_effectful_sites_at_command_boundaries() {
        for raw in [
            "$$:step\nx=1\n$$",
            "$$::group\nx=1\n$$",
            r#"$$x\label("x")$$"#,
            r"$$x\tag:a$$",
            r"\std::mark::bib(1)",
            r"\文献::bibliography(books)",
            r"\bibliography_with()",
            r"[\note{a}]:strong",
        ] {
            assert!(!eligible(raw, false), "{raw}");
        }
        for raw in [
            r"\notebook()",
            r"\bib_2",
            r"\tag付き",
            "\\bib\u{301}",
            r"[x]:emph",
            "$x$",
        ] {
            assert!(eligible(raw, false), "{raw}");
        }
        for raw in [
            r"\run()",
            r"\embed mod child",
            r"\title: $x$",
            r"\abstract: \run()",
            "text",
        ] {
            assert!(!eligible(raw, true), "{raw}");
        }
        for raw in ["$$\nx=1\n$$", "$u$", "\\title: 題", "\\keywords:\tfoo"] {
            assert!(eligible(raw, true), "{raw}");
        }
        assert!(!eligible("\\f(a,\nb)", false));
    }

    #[test]
    fn placed_block_spelling_keeps_the_zero_based_paragraph_origin() {
        let raw = r"\place(x=400+20, y=10*9, width=240, height=180){\curve()}";
        assert!(eligible(raw, true));
        assert!(eligible(&raw.replace('{', "{\n  "), true));
        for command in [
            r"\placebo(a){x}",
            r"\place(a){\note(x)}",
            r"\place(a){$$:n x $$}",
        ] {
            assert!(!eligible(command, true));
        }
        for (prefix, pad) in [
            ("", 2),
            ("\n", 1),
            ("\r\n  ", 1),
            ("\n\n", 2),
            ("\n  \n\n\t", 1),
        ] {
            let before = format!("\\slide[図]{{{prefix}");
            let source = format!("{before}{raw}\n}}");
            let at = before.len();
            let (_, replacement) = replace(&source, at..at + raw.len(), true);
            assert_eq!(replacement.call.start, at + pad, "{prefix:?}");
        }
    }

    #[test]
    fn every_scalar_is_data_even_in_a_multiline_block() {
        let raw = "\"\\\x24{}\n😀";
        let (text, r) = replace(raw, 0..raw.len(), true);
        assert_eq!(&text[..r.call.start], "\n\n");
        assert_eq!(
            &text[r.call.clone()],
            r#"\std::text::str::repeat("\u{22}\u{5c}\u{24}\u{7b}\u{7d}\u{a}\u{1f600}", 1);"#
        );
        assert_eq!(
            &text[r.call.end..r.end],
            "\\std::text::str::repeat(\"\", 1);\n\n"
        );
    }

    #[test]
    fn inline_clusters_repetitions_and_enclosing_sites_use_original_bytes() {
        let file = Path::new("main.yu");
        let original = "前$π$後";
        let target = Reveal {
            file: file.into(),
            start: 3,
            end: 7,
        };
        let (_, r) = replace(original, 3..7, false);
        let mut entries = [
            site(0..3, 0, 0..3),
            site(r.call.clone(), 0, 3..4),
            site(r.call.clone(), 0, 4..6),
            site(r.call.clone(), 0, 6..7),
            site(r.call.clone(), 0, 7..8),
            site(r.call.clone(), 1, 15..16),
            site(r.end..r.end + 3, 1, 16..19),
            site(0..r.end + 3, 1, 16..19),
        ];
        target
            .restore(file, original, None, &r, &mut entries)
            .unwrap();
        assert!(entries[1..6].iter().all(|e| e.kind == "spelling"));
        assert_eq!(
            entries.map(|e| e.source),
            [0..3, 3..4, 4..6, 6..7, 3..4, 3..4, 7..10, 0..10]
        );
    }

    #[test]
    fn block_uses_paragraph_origin_and_requires_a_valid_mapped_cluster() {
        let file = Path::new("main.yu");
        let original = "$$π$$";
        let target = Reveal {
            file: file.into(),
            start: 0,
            end: 6,
        };
        let (_, r) = replace(original, 0..6, true);
        let mut entry = [site(r.call.clone(), 7, 2..4)];
        target
            .restore(file, original, None, &r, &mut entry)
            .unwrap();
        assert_eq!(entry[0].source, 2..4);
        for bytes in [2..3, 3..4, 5..7] {
            let mut bad = [site(r.call.clone(), 7, bytes)];
            assert!(target.restore(file, original, None, &r, &mut bad).is_none());
        }
        assert!(target.restore(file, original, None, &r, &mut []).is_none());
    }
}
