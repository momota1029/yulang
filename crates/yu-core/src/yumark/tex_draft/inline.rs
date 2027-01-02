use super::{Renderer, math::delimited, scan::group};
use std::fmt::Write;

// Naked text must work anywhere in the draft, including immediately after
// a command or on the first line of a block quotation.
// The TeX punctuation following an inline command must stay in prose.
// In particular, a colon can introduce an indented body after the
// paragraph splitter has put a display on a separate line.
fn end_command(out: &mut String, tail: &str) {
    if tail.starts_with(['(', ';', ':']) {
        out.push(';');
    }
}

// A display introduces its own paragraph breaks even when TeX has no
// intervening blank line. A comment absorbs the rest of its source line.
fn ends_paragraph(tail: &str) -> bool {
    let mut next = tail.trim_start();
    while let Some(comment) = next.strip_prefix('%') {
        next = comment.split_once('\n').map_or("", |(_, s)| s.trim_start());
    }
    next.is_empty() || delimited(next).is_some_and(|f| f.kind != "inline")
}

pub(super) fn plain(s: &str) -> bool {
    let start = s.trim_start();
    let marker = start.trim_start_matches(|c: char| c.is_ascii_digit());
    if start.len() != marker.len() && marker.starts_with(". ") {
        return false;
    }
    plain_fragment(s) && !start.starts_with("- ") && !s.starts_with('(')
}

// A citation locator always follows a parenthesis or a formula,
// so neither an opening parenthesis nor a list marker can start a block.
pub(super) fn plain_fragment(s: &str) -> bool {
    !s.contains(['\\', '$', '{', '}', '[', ']', '#', '%', '*', '\x60'])
        && !s.contains("//")
        && !s.contains(char::is_control)
}

// Only decode complete TeX quote pairs within one text run. An unmatched
// backtick remains protected so it cannot absorb an adjacent math span.
pub(super) fn prose(s: String) -> String {
    let s = match crate::effect::nominal::syntax::yumark::prose(&s) {
        std::borrow::Cow::Borrowed(_) => s,
        std::borrow::Cow::Owned(text) => text,
    };
    if !s.contains("``") {
        return s;
    }
    let mut text = s.as_str();
    let mut out = String::with_capacity(s.len());
    while let Some((before, rest)) = text.split_once("``") {
        let Some((body, tail)) = rest.split_once("''") else {
            return s;
        };
        if body.is_empty() || body.contains('`') {
            return s;
        }
        out.push_str(before);
        out.push('“');
        out.push_str(body);
        out.push('”');
        text = tail;
    }
    out.push_str(text);
    out
}

// The scanner has already separated paragraphs. Folding a soft line
// break also consumes its adjacent source indentation. Leave deliberate
// spacing on a single line, non-breaking spaces and literal spans alone.
fn prose_line(s: &str) -> String {
    if !s.contains(['\r', '\n']) {
        return prose(s.replace('\t', " "));
    }
    let mut line = String::with_capacity(s.len());
    let mut wrapped = false;
    for c in s.chars() {
        match c {
            '\n' | '\r' => {
                if !wrapped {
                    line.truncate(line.trim_end_matches(' ').len());
                    line.push(' ');
                }
                wrapped = true;
            }
            ' ' | '\t' if wrapped => (),
            '\t' => line.push(' '),
            _ => {
                wrapped = false;
                line.push(c);
            }
        }
    }
    prose(line)
}

impl Renderer<'_> {
    pub(super) fn literal(&mut self, out: &mut String, text: &str) {
        self.review.insert("literal TeX");
        out.push_str("\\literal(\"");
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

    pub(super) fn heading(
        &mut self,
        out: &mut String,
        text: &str,
        depth: usize,
        numbered: bool,
        label: Option<&str>,
    ) {
        let plain = self.plain_letters(text);
        let marker = || {
            let mut prefix = "#".repeat(depth);
            if let Some(key) = label {
                write!(prefix, ":{key}").unwrap();
            }
            prefix.push(' ');
            prefix
        };
        if numbered && let Some(title) = &plain {
            out.push_str(&marker());
            out.push_str(title);
            return;
        }
        // A hash heading is always numbered and carries plain text. A
        // title call can instead hold real formula nodes and their spans.
        let name = match depth {
            1 => "section",
            2 => "subsection",
            _ => "subsubsection",
        };
        let start = out.len();
        write!(out, "\\{name}_title").unwrap();
        if numbered {
            out.push_str("(numbered=true");
            if let Some(key) = label {
                write!(out, ", ref=\"{key}\"").unwrap();
            }
            out.push(')');
        } else {
            self.review.insert("unnumbered heading");
        }
        out.push('[');
        if let Some(title) = plain {
            out.push_str(&title);
        } else if text.is_empty() || self.simple_phrase(out, text).is_none() {
            out.truncate(start);
            if numbered {
                out.push_str(&marker());
            }
            out.push_str("TeX\n\n");
            self.literal_with_math(out, text, "heading");
            return;
        }
        out.push(']');
    }

    // \S is a Latin section sign even inside a Japanese citation.
    // An explicit empty group ends the word without absorbing later space.
    fn section_sign<'s>(&self, s: &'s str) -> Option<&'s str> {
        let s = s.strip_prefix('\\')?;
        let n = s.bytes().take_while(u8::is_ascii_alphabetic).count();
        let (name, rest) = s.split_at(n);
        if !matches!(name, "S" | "textsection") || self.catalog.declared(name) {
            return None;
        }
        let rest = rest.trim_start_matches([' ', '\t', '\r', '\n']);
        Some(rest.strip_prefix("{}").unwrap_or(rest))
    }

    // Stage the whole heading or locator before recording formula sites.
    // A failed translation must give the fallback the original ranges.
    fn simple_phrase(&mut self, out: &mut String, mut text: &str) -> Option<()> {
        // Keep every formula slice in the original buffer. Normalize
        // physical newlines only in the surrounding text.
        if let Some((inner, "")) = group(text, '{', '}')
            && !inner.is_empty()
        {
            text = inner;
        }
        let fold = |s: &str| {
            let text = prose_line(s).replace('~', "\u{a0}");
            plain_fragment(&text).then_some(text)
        };
        let mut parts = Vec::new();
        let mut run = String::new();
        while let Some(at) = text.find(['\\', '$']) {
            let (prefix, rest) = text.split_at(at);
            run.push_str(&fold(prefix)?);
            if let Some(after) = self.section_sign(rest) {
                run.push_str(r"\section_sign;");
                text = after;
                continue;
            }
            let f = delimited(rest)?;
            if f.kind != "inline" {
                return None;
            }
            let translated = self.catalog.translate(f.inner, &self.labels).ok()?;
            text = &rest[f.raw.len()..];
            parts.push((std::mem::take(&mut run), f, translated));
        }
        run.push_str(&fold(text)?);
        for (prefix, f, translated) in parts {
            out.push_str(&prefix);
            self.write_formula(out, f, Ok(translated), "");
        }
        out.push_str(&run);
        Some(())
    }

    fn inline_at(&mut self, out: &mut String, text: &str, depth: u8) {
        let begin = out.len();
        let mut s = text;
        while !s.is_empty() {
            let first = s.chars().next().unwrap();
            let rest = &s[first.len_utf8()..];
            if first == '%' {
                self.review.insert("comment");
                // A comment absorbs the endline. Indentation on the
                // next line cannot add a space in the middle of a word.
                s = rest
                    .split_once('\n')
                    .map_or("", |(_, t)| t.trim_start_matches([' ', '\t']));
                continue;
            }
            if let Some(mut f) = delimited(s) {
                s = &s[f.raw.len()..];
                // An equation inside a statement belongs to that item. Its
                // label is not a top-level declaration in the generated draft.
                let nested = f.kind == "equation";
                let mut id = String::new();
                if nested && self.presentation {
                    let (label, body) = super::slides::equation_label(f.inner);
                    f.inner = body;
                    if let Some((_, anchor)) = self.slide_equations.get(&self.offset(f.raw)) {
                        id = format!(":{anchor}");
                    }
                    if let Some(key) = label
                        && self.labels.get(key).is_none_or(Option::is_none)
                    {
                        self.review.insert("unresolved label");
                    }
                } else if nested
                    && let Some((_, body)) = f
                        .inner
                        .trim_start()
                        .strip_prefix(r"\label")
                        .and_then(|s| group(s, '{', '}'))
                {
                    self.review.insert("unresolved label");
                    f.inner = body;
                }
                let aligned =
                    f.kind == "display" && f.inner.trim_start().starts_with(r"\begin{aligned}");
                if aligned {
                    // Keep the subslice itself so macro usage offsets still
                    // refer to the input after trimming display whitespace.
                    f.inner = f.inner.trim();
                }
                let result = if aligned || nested && self.presentation {
                    self.catalog.equation(f.inner, &self.labels)
                } else {
                    self.catalog.translate(f.inner, &self.labels)
                };
                // The display owns its paragraph breaks. Folding source line
                // ends to spaces here would paint the indentation of the TeX
                // file in the next paragraph. Preserve explicit spaces (~,
                // backslash-space, Unicode) and every inline/literal span.
                let display = (nested || f.kind == "display") && result.is_ok();
                if display {
                    let body = out[begin..].trim_end_matches([' ', '\t']);
                    out.truncate(begin + body.len());
                    s = s.trim_start_matches([' ', '\t', '\r', '\n']);
                    while let Some(comment) = s.strip_prefix('%') {
                        self.review.insert("comment");
                        s = comment.split_once('\n').map_or("", |(_, rest)| {
                            rest.trim_start_matches([' ', '\t', '\r', '\n'])
                        });
                    }
                }
                let separate = nested && display;
                if separate {
                    out.push_str("\n\n");
                }
                // A bare formula at block level uses display math even
                // with single dollar signs. Supply inline context outside
                // the mapped range, so it still points to just $ ... $.
                let standalone = f.kind == "inline"
                    && result.is_ok()
                    && depth == 0
                    && (out.is_empty() || out.ends_with('\n'))
                    && ends_paragraph(s);
                if standalone {
                    out.push_str(r"\in_text[");
                }
                self.write_formula(out, f, result, &id);
                if standalone {
                    out.push(']');
                }
                if separate {
                    out.push_str("\n\n");
                }
                continue;
            }
            if first == '\\'
                && let Some(after) = self.section_sign(s)
            {
                out.push_str(r"\section_sign;");
                s = after;
                continue;
            }
            if matches!(first, '\\' | '{')
                && let Some((letter, after)) = self.letter(s)
            {
                out.push(letter);
                s = after;
                continue;
            }
            if first == '\\'
                && let Some(after) = rest
                    .strip_prefix("\r\n")
                    .or_else(|| rest.strip_prefix([' ', '\n', '\r', '\t']))
            {
                out.push('\u{a0}');
                s = after;
                continue;
            }
            if first == '\\' {
                let len = rest
                    .find(|c: char| !c.is_ascii_alphabetic())
                    .unwrap_or(rest.len());
                let (command, tail) = rest.split_at(len);
                if matches!(command, "textbf" | "emph" | "textit" | "textsf" | "texttt")
                    && let Some((text, after)) = group(tail, '{', '}')
                    && !text.is_empty()
                    && (self.plain_letters(text).is_some() || depth < 8 && text.contains('$'))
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
                    end_command(out, s);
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
                                    .all(|b| b.is_ascii_alphanumeric() || b".:/_-+".contains(&b))
                        })
                    {
                        // Keep formatted text in the optional argument of a single
                        // citation. simple_phrase stages the complete note
                        // before adding any formula sites to the map.
                        // The locator is part of the citation in Japanese as
                        // well. Language only affects the fallback delimiters.
                        if !keys.contains(',')
                            && let Some(extra) = locator.filter(|s| s.contains(['$', '\\']))
                        {
                            let start = out.len();
                            let key = keys.trim();
                            write!(out, "\\bib_note(\"{key}\")[").unwrap();
                            if self.simple_phrase(out, extra.trim()).is_some() {
                                self.keys.insert(key.to_owned());
                                out.push(']');
                                end_command(out, after);
                                self.review.insert("bibliography placeholder");
                                s = after;
                                continue;
                            }
                            out.truncate(start);
                        }
                        // A plain locator and key can travel together as strings.
                        let mut locator = locator;
                        if !keys.contains(',')
                            && let Some(extra) = locator.map(str::trim).map(|s| {
                                if let Some((inner, "")) = group(s, '{', '}') {
                                    inner
                                } else {
                                    s
                                }
                            })
                            && !extra.trim().is_empty()
                            && plain_fragment(extra)
                        {
                            let key = keys.trim();
                            let note = prose(extra.trim().replace('~', "\u{a0}"));
                            self.keys.insert(key.to_owned());
                            write!(
                                out,
                                "\\bib_at(\"{key}\", {})",
                                serde_json::Value::String(note)
                            )
                            .unwrap();
                            locator = None;
                        } else {
                            for key in keys.split(',').map(str::trim) {
                                self.keys.insert(key.to_owned());
                                write!(out, "\\bib(\"{key}\")").unwrap();
                            }
                        }
                        if let Some(extra) = locator {
                            out.push_str(if self.english { " (" } else { "（" });
                            if self.simple_phrase(out, extra).is_none() {
                                self.literal_with_math(out, extra, "citation locator");
                            }
                            out.push(if self.english { ')' } else { '）' });
                        } else {
                            end_command(out, after);
                        }
                        self.review.insert("bibliography placeholder");
                        s = after;
                        continue;
                    }
                }
                let page = command == "pageref" && !self.catalog.declared(command);
                if (self.catalog.reference(command) || page)
                    && let Some((key, after)) = group(tail, '{', '}')
                {
                    if let Some(Some(id)) = self.labels.get(key) {
                        let call = if page {
                            "page_ref"
                        } else if self.equation_keys.contains(key) && command == "eqref" {
                            "paren_ref"
                        } else if self.equation_keys.contains(key) && command == "ref" {
                            "number_ref"
                        } else {
                            "ref"
                        };
                        write!(out, "\\{call}:{id};").unwrap();
                        s = after;
                        continue;
                    }
                    if matches!(command, "ref" | "eqref" | "pageref" | "autoref")
                        && !self.catalog.declared(command)
                        && !key.is_empty()
                        && key.len() <= 180
                        && key
                            .chars()
                            .all(|c| c.is_alphanumeric() || ":._-+".contains(c))
                    {
                        self.review.insert("unresolved label");
                        self.unresolved.insert(key.to_owned());
                        write!(out, r#"\missing("{command}","{key}")"#).unwrap();
                        // Punctuation such as (a) belongs to the manuscript,
                        // not to another argument list of the missing link.
                        end_command(out, after);
                        s = after;
                        continue;
                    }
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
            // Leave the opening brace of a protected letter, as in
            // M{\"u}ller, with the control sequence. Always make progress
            // when the group was already tried at the start of this chunk.
            let n = if n > 1 && s[..n].ends_with('{') && s[n..].starts_with('\\') {
                n - 1
            } else {
                n
            };
            let (chunk, tail) = s.split_at(n);
            let mut simple = prose_line(chunk);
            // A bare tie in prose is the same unbreakable space as in a
            // citation locator. An accent (\~n) is consumed by letter above.
            if simple.contains('~') {
                simple = simple.replace('~', "\u{a0}");
            }
            // A dash following inline math cannot start a list. A
            // paragraph opening parenthesis cannot continue a command.
            let after_math = s.len() < text.len() && out.ends_with(" $");
            let detached = out.is_empty() || out.ends_with("\n\n") || out.ends_with(';');
            if plain(&simple)
                || ((after_math || detached && simple.starts_with('(')) && plain_fragment(&simple))
            {
                out.push_str(&simple);
            } else {
                self.literal(out, &simple);
            }
            s = tail;
        }
    }
}

#[test]
fn standalone_inline_formulas_keep_their_paragraph_and_map() {
    use crate::yumark::tex_map;
    let tex = r"\newcommand{\A}{a}
\begin{document}
$x$ % comment

\(\A\)

Before $b$.

$c$ and $d$.

$p$\[q\]$r$

\[y\]

$$z$$
\end{document}";
    let result = tex_map::Request {
        source: tex.into(),
        path: None,
        draft_path: None,
        section: None,
    }
    .convert_document()
    .unwrap();
    let yu = result["source"].as_str().unwrap();
    assert_eq!(yu.matches(r"\in_text[").count(), 4, "{yu}");
    for part in [
        r"\in_text[$ x $]",
        r"\in_text[$ \A; $]",
        "Before $ b $.",
        "$ c $ and $ d $.",
        r"\in_text[$ p $]",
        "$$ q $$",
        r"\in_text[$ r $]",
        "$$ y $$",
        "$$ z $$",
    ] {
        assert!(yu.contains(part), "{yu}");
    }
    assert_eq!(tex_map::verify(&result["map"], tex, yu), Ok(7));
}
