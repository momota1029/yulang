//! Read a limited set of inline constructs in formatted BibTeX fields.
//! The caller owns the styling. Unknown input remains literal, including
//! every group of an unsupported formula. No command is ever evaluated.
mod formula;

use crate::effect::nominal::syntax::yumark::prose;
use biblatex::{Chunk, ChunksExt, ChunksRef};

/// biblatex groups a hyperlink's label as protected case. Preserve the
/// group boundary and the original ASCII dashes in the address before
/// joining the chunks. Protected titles still lose only their braces.
pub(super) fn field(source: &str, cs: ChunksRef<'_>) -> String {
    let mut fields = None;
    for (i, chunk) in cs.iter().enumerate() {
        let value = chunk.v.get();
        if !value.contains(r"\href{") && !value.contains(r"\url{") {
            continue;
        }
        if let Some(Chunk::Verbatim(label)) = cs.get(i + 1).map(|c| &c.v)
            && !label.is_empty()
            && value.rsplit_once(r"\href{").is_some_and(|(_, rest)| {
                rest.trim_end()
                    .strip_suffix('}')
                    .is_some_and(|s| !s.contains(['{', '}']))
            })
        {
            fields.get_or_insert_with(|| cs.to_vec())[i + 1].v =
                Chunk::Verbatim(format!("{{{label}}}"));
        }
        let Some(raw) = source.get(chunk.span.clone()) else {
            continue;
        };
        if raw.contains("--") && value.contains(['–', '—']) {
            let adjusted = restore_addresses(value, raw);
            if adjusted != value {
                *fields.get_or_insert_with(|| cs.to_vec())[i].v.get_mut() = adjusted;
            }
        }
    }
    fields.as_deref().unwrap_or(cs).format_verbatim()
}

fn restore_addresses(mut s: &str, original: &str) -> String {
    let mut out = String::with_capacity(s.len());
    while let Some((text, tail)) = s.split_once('\\') {
        out.push_str(text);
        out.push('\\');
        s = tail;
        if (s.starts_with("href{") || s.starts_with("url{"))
            && let Some((head, rest)) = s.split_once('}')
        {
            let ascii = head.replace('–', "--").replace('—', "---");
            let spelling = ascii
                .replace('&', r"\&")
                .replace('#', r"\#")
                .replace('%', r"\%");
            let found = |t: &str| original.contains(&format!("\\{t}}}"));
            out.push_str(if found(&ascii) || found(&spelling) {
                &ascii
            } else {
                head
            });
            out.push('}');
            s = rest;
        }
    }
    out.push_str(s);
    out
}

/// Tab-delimited inline records for the bundled reference formatter only.
/// An empty list keeps the original, plain work and its source location.
pub(in super::super) fn read(path: &str, text: &str) -> Vec<String> {
    if !path
        .rsplit_once('.')
        .is_some_and(|(_, ext)| ext.eq_ignore_ascii_case("bib"))
        || text.len() > 32 * 1024
        || text.contains(['\t', '\n', '\r'])
        || !(text.contains(['\\', '$', '~']) || text.contains("--"))
    {
        return Vec::new();
    }
    let mut parts = Vec::new();
    let mut start = 0;
    let mut at = 0;
    while let Some(next) = text[at..].find(['\\', '$', '~']) {
        at += next;
        if parts.len() > 512 {
            return Vec::new();
        }
        let tail = &text[at..];
        let mut rest = &tail[1..];
        let token = if let Some(after) = tail.strip_prefix('$') {
            // biblatex also produces literal dollars (e.g. \$12). A
            // price must not swallow the next formula or hyperlink.
            after.split_once('$').and_then(|(body, end)| {
                if body.starts_with(char::is_whitespace) != body.ends_with(char::is_whitespace) {
                    return None;
                }
                rest = end;
                formula::parse(body).map(|xml| format!("math\t{xml}"))
            })
        } else if tail.starts_with('~') {
            let before = text[..at].rsplit(char::is_whitespace).next().unwrap_or("");
            (!before.contains("://")).then(|| "text\t\u{a0}".to_owned())
        } else {
            let name = rest.trim_start_matches(|c: char| c.is_ascii_alphabetic());
            let command = &rest[..rest.len() - name.len()];
            if command.is_empty() {
                // Skip an escaped dollar, tilde or backslash as a unit.
                if let Some(c) = rest.chars().next() {
                    rest = &rest[c.len_utf8()..];
                }
                None
            } else {
                rest = name;
                command_part(command, &mut rest)
            }
        };
        if let Some(piece) = token {
            if at > start {
                parts.push(format!("text\t{}", prose(&text[start..at])));
            }
            parts.push(piece);
            start = text.len() - rest.len();
        }
        at = text.len() - rest.len();
    }
    if start < text.len() {
        let last = &text[start..];
        let plain = prose(last);
        if start != 0 || plain != last {
            parts.push(format!("text\t{plain}"));
        }
    }
    parts
}

fn command_part(cmd: &str, rest: &mut &str) -> Option<String> {
    let kind = match cmd {
        "S" | "P" => {
            let symbol = if cmd == "S" { "§" } else { "¶" };
            let s = rest.trim_start_matches(' ');
            // biblatex inserts a separator after an unknown control word,
            // treating the digits of \S4 as part of the word.
            let tail = s.trim_start_matches(|c: char| c.is_ascii_digit() || c == '.');
            let suffix = &s[..s.len() - tail.len()];
            *rest = if !suffix.is_empty()
                && tail.strip_prefix(' ').is_some_and(|after| {
                    after.starts_with([',', ';', ':', '.', ')', '、', '。', '」'])
                }) {
                &tail[1..]
            } else {
                tail
            };
            return Some(format!("text\t{symbol}{suffix}"));
        }
        "textbf" => "strong",
        "textit" => "italic",
        "emph" => "emph",
        "href" | "url" => "link",
        _ => return None,
    };
    let (arg, after) = group(rest)?;
    let (kind, arg) = match (kind, arg.strip_suffix(r"\/")) {
        ("emph", Some(body)) => ("emph-corrected", body),
        _ => (kind, arg),
    };
    let (token, after) = if kind == "link" {
        let (caption, after) = if cmd == "url" {
            (arg, after)
        } else {
            group(after)?
        };
        if !crate::typeset::web_address(arg)
            || caption.trim().is_empty()
            || caption.contains(['{', '}', '\\', '$'])
        {
            return None;
        }
        (format!("link\t{arg}\t{caption}"), after)
    } else {
        if arg.contains(['{', '}', '\\', '$']) || arg.is_empty() {
            return None;
        }
        (format!("{kind}\t{}", prose(arg)), after)
    };
    *rest = after;
    Some(token)
}

fn group(s: &str) -> Option<(&str, &str)> {
    let (body, tail) = s
        .trim_start_matches(' ')
        .strip_prefix('{')?
        .split_once('}')?;
    (!body.contains('{')).then_some((body, tail))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn keep_url_spelling_and_label_without_undoing_title_formatting() {
        let raw = r"@misc{k,title={An {AMS} paper--revised. \href{https://example.org/a--b}{A \& B} and \url{https://example.org/~c---d}}}";
        let db = biblatex::Bibliography::parse(raw).unwrap();
        let title = db.get("k").unwrap().get("title").unwrap();
        assert_eq!(
            field(raw, title),
            r"An AMS paper–revised. \href{https://example.org/a--b}{A & B} and \url{https://example.org/~c---d}"
        );
        assert_eq!(
            read("refs.bib", r"\S4 , p.~2"),
            ["text\t§4", "text\t, p.", "text\t\u{a0}", "text\t2"]
        );
    }

    #[test]
    fn protect_literal_dollars_unrecognized_commands_and_other_sources() {
        let text = r"Book $q$ and \emph{Work}";
        for path in ["", "file.toml"] {
            assert!(read(path, text).is_empty());
        }
        for text in [
            r"\input{a}",
            r"\href{file:///x}{read}",
            r"price \$12",
            r"$\write{a}$",
            "$x",
            "$x$\tend",
            r"\href{https://x.org}{a",
        ] {
            assert!(read("file.bib", text).is_empty(), "{text}");
        }
        assert_eq!(
            read("file.bib", r"Price $12. \url{https://example.org/a--b}"),
            [
                "text\tPrice $12. ",
                "link\thttps://example.org/a--b\thttps://example.org/a--b"
            ]
        );
        assert_eq!(
            read("file.bib", "Price $12, see $k$."),
            ["text\tPrice $12, see ", "math\t<mi>k</mi>", "text\t."]
        );
        let parts = read(
            "file.BIB",
            r"See \href{https://example.org/a--b}{A & B}, \S4 and \textbf{17}--18",
        );
        assert_eq!(
            parts,
            [
                "text\tSee ",
                "link\thttps://example.org/a--b\tA & B",
                "text\t, ",
                "text\t§4",
                "text\t and ",
                "strong\t17",
                "text\t–18"
            ]
        );
    }
}
