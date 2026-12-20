use super::{Renderer, math::delimited, scan::group};
use std::fmt::Write;

// Naked text must work anywhere in the draft, including immediately after
// a command or on the first line of a block quotation.
pub(super) fn plain(s: &str) -> bool {
    let start = s.trim_start();
    let marker = start.trim_start_matches(|c: char| c.is_ascii_digit());
    if start.len() != marker.len() && marker.starts_with(". ") {
        return false;
    }
    plain_fragment(s) && !start.starts_with("- ") && !s.starts_with('(')
}

// A citation locator always follows a fullwidth parenthesis or a formula,
// so neither an opening parenthesis nor a list marker can start a block.
fn plain_fragment(s: &str) -> bool {
    !s.contains(['\\', '$', '{', '}', '[', ']', '#', '/', '%', '*', '\x60'])
        && !s.contains(char::is_control)
}

impl Renderer<'_> {
    pub(super) fn literal(&mut self, out: &mut String, text: &str) {
        self.review.insert("literal TeX");
        out.push_str("\\tex_literal(\"");
        Self::escape(out, text);
        out.push_str("\")");
    }

    pub(super) fn escape(out: &mut String, text: &str) {
        for c in text.chars() {
            match c {
                '\r' | '\n' | '\t' => out.push(' '),
                '\\' => out.push_str("\\\\"),
                '"' => out.push_str("\\u{22}"),
                // In Yulang a percent sign can open interpolation.
                '%' => out.push_str("\\u{25}"),
                x if x.is_control() => write!(out, "\\u{{{:x}}}", x as u32).unwrap(),
                _ => out.push(c),
            }
        }
    }

    pub(super) fn inline(&mut self, out: &mut String, text: &str) {
        self.inline_at(out, text, 0);
    }

    // Stage the whole locator before emitting anything. If even one command
    // is unknown, keep the original locator with all of its formula spans.
    fn simple_locator(&mut self, out: &mut String, mut text: &str) -> Option<()> {
        let mut parts = Vec::new();
        while let Some(at) = text.find(['\\', '$']) {
            let (prefix, rest) = text.split_at(at);
            let f = delimited(rest)?;
            if !plain_fragment(prefix) || f.kind != "inline" {
                return None;
            }
            let translated = self.catalog.translate(f.inner).ok()?;
            text = &rest[f.raw.len()..];
            parts.push((prefix, f, translated));
        }
        if !plain_fragment(text) {
            return None;
        }
        for (prefix, f, translated) in parts {
            out.push_str(&prefix.replace('~', "\u{a0}"));
            self.write_formula(out, f, Ok(translated), "");
        }
        out.push_str(&text.replace('~', "\u{a0}"));
        Some(())
    }

    fn inline_at(&mut self, out: &mut String, text: &str, depth: u8) {
        let mut s = text;
        while !s.is_empty() {
            let first = s.chars().next().unwrap();
            let rest = &s[first.len_utf8()..];
            if first == '%' {
                self.review.insert("comment");
                s = rest.split_once('\n').map_or("", |(_, t)| t);
                continue;
            }
            if let Some(mut f) = delimited(s) {
                s = &s[f.raw.len()..];
                // An equation inside a statement belongs to that item. Its
                // label is not a top-level declaration in the generated draft.
                let nested = f.kind == "equation";
                if nested
                    && let Some((_, body)) = f
                        .inner
                        .trim_start()
                        .strip_prefix(r"\label")
                        .and_then(|s| group(s, '{', '}'))
                {
                    self.review.insert("unresolved label");
                    f.inner = body;
                }
                let result = self.catalog.translate(f.inner);
                let separate = nested && result.is_ok();
                if separate {
                    out.push_str("\n\n");
                }
                self.write_formula(out, f, result, "");
                if separate {
                    out.push_str("\n\n");
                }
                continue;
            }
            if first == '\\' {
                let len = rest
                    .find(|c: char| !c.is_ascii_alphabetic())
                    .unwrap_or(rest.len());
                let (command, tail) = rest.split_at(len);
                if matches!(command, "textbf" | "emph" | "textit" | "textsf" | "texttt")
                    && let Some((text, after)) = group(tail, '{', '}')
                    && (plain(text) || depth < 8 && text.contains('$'))
                    && !text.is_empty()
                {
                    self.review.insert("font style");
                    self.inline_at(out, text, depth + 1);
                    s = after;
                    continue;
                }
                if matches!(command, "quad" | "qquad") && !self.catalog.declared(command) {
                    out.push_str(if command == "quad" {
                        r"\glue(1000)"
                    } else {
                        r"\glue(2000)"
                    });
                    s = tail.trim_start();
                    continue;
                }
                if command == "cite" {
                    let (locator, tail) =
                        group(tail, '[', ']').map_or((None, tail), |(arg, next)| (Some(arg), next));
                    if let Some((keys, after)) = group(tail, '{', '}')
                        && keys.split(',').all(|key| {
                            !key.trim().is_empty()
                                && key
                                    .trim()
                                    .bytes()
                                    .all(|b| b.is_ascii_alphanumeric() || b".:_-".contains(&b))
                        })
                    {
                        for key in keys.split(',').map(str::trim) {
                            self.keys.insert(key.to_owned());
                            write!(out, "\\bib(\"{key}\")").unwrap();
                        }
                        if let Some(extra) = locator {
                            out.push('（');
                            if self.simple_locator(out, extra).is_none() {
                                self.literal_with_math(out, extra, "citation locator");
                            }
                            out.push('）');
                        }
                        self.review.insert("bibliography placeholder");
                        s = after;
                        continue;
                    }
                }
                if self.catalog.reference(command)
                    && let Some((key, after)) = group(tail, '{', '}')
                    && let Some(Some(id)) = self.labels.get(key)
                {
                    write!(out, "\\ref:{id};").unwrap();
                    s = after;
                    continue;
                }
                let remaining = if len == 0 {
                    &tail[tail.chars().next().map_or(0, char::len_utf8)..]
                } else {
                    tail
                };
                let after = group(remaining, '{', '}').map_or(remaining, |(_, tail)| tail);
                self.literal_with_math(
                    out,
                    &s[..s.len() - after.len()],
                    "unsupported command argument",
                );
                s = after;
                continue;
            }
            let n = rest.find(['\\', '$', '%']).unwrap_or(rest.len()) + first.len_utf8();
            let (chunk, tail) = s.split_at(n);
            let simple = chunk.replace(['\n', '\t', '\r'], " ");
            if plain(&simple) {
                out.push_str(&simple);
            } else {
                self.literal(out, &simple);
            }
            s = tail;
        }
    }
}
