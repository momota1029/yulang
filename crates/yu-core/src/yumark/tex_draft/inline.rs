use super::{Renderer, scan::group};
use std::fmt::Write;

// Naked text must work anywhere in the draft, including immediately after
// a command or on the first line of a block quotation.
pub(super) fn plain(s: &str) -> bool {
    let start = s.trim_start();
    let marker = start.trim_start_matches(|c: char| c.is_ascii_digit());
    if start.len() != marker.len() && marker.starts_with(". ") {
        return false;
    }
    !s.contains(['\\', '$', '{', '}', '[', ']', '#', '/', '%', '\x60'])
        && !s.contains(char::is_control)
        && !start.starts_with("- ")
        && !s.starts_with('(')
}

// Accept only a small mathematical alphabet. A backslash, keyword or
// expression that cannot be translated safely keeps the entire formula.
pub(super) fn math(s: &str) -> Option<String> {
    let s = s.trim();
    if s.is_empty() || s.len() > 180 {
        return None;
    }
    math_body(s, 0)
}
fn math_body(s: &str, depth: usize) -> Option<String> {
    if depth > 8 || s.trim().is_empty() {
        return None;
    }
    let mut translated = String::new();
    let mut rest = s;
    while !rest.is_empty() {
        if let Some(command) = rest.strip_prefix('\\') {
            let stop = command
                .find(|c: char| !c.is_ascii_alphabetic())
                .unwrap_or(command.len());
            let name = &command[..stop];
            if matches!(name, "sqrt" | "frac") {
                let (arg, next) = group(&command[stop..], '{', '}')?;
                let first = math_body(arg, depth + 1)?;
                if name == "frac" {
                    let (den, next) = group(next, '{', '}')?;
                    let second = math_body(den, depth + 1)?;
                    write!(translated, "frac({first},{second})").unwrap();
                    rest = next;
                } else {
                    write!(translated, "sqrt({first})").unwrap();
                    rest = next;
                }
                continue;
            }
            translated.push_str(match name {
                "mu" => "μ",
                "nu" => "ν",
                "pi" => "π",
                "omega" => "ω",
                "alpha" => "α",
                "beta" => "β",
                "gamma" => "γ",
                "le" | "leq" => "≤",
                "ge" | "geq" => "≥",
                "neq" => "≠",
                "in" => "∈",
                "to" => "→",
                "times" => "×",
                "cdot" => "⋅",
                _ => return None,
            });
            rest = &command[stop..];
        } else {
            let c = rest.chars().next()?;
            rest = &rest[c.len_utf8()..];
            if c.is_ascii_alphabetic() && rest.starts_with(|x: char| x.is_ascii_alphabetic()) {
                return None;
            }
            if !c.is_ascii_alphanumeric() && !" _^=+-<>,.()".contains(c) {
                return None;
            }
            translated.push(c);
        }
    }
    let mut parens = 0usize;
    let mut prev = None;
    for c in translated.chars().filter(|c| !c.is_whitespace()) {
        // A comma outside a nested pair would become another argument
        // of the enclosing frac/sqrt command.
        if depth > 0 && parens == 0 && c == ',' {
            return None;
        }
        if matches!(c, '_' | '^') && matches!(prev, None | Some('^' | '_' | '(' | ',')) {
            return None;
        }
        if matches!(prev, Some('^' | '_')) && matches!(c, ')' | ',') {
            return None;
        }
        prev = Some(c);
        if c == '(' {
            parens += 1;
        }
        if c == ')' {
            parens = parens.checked_sub(1)?;
        }
    }
    (parens == 0 && !matches!(prev, None | Some('^' | '_'))).then_some(translated)
}

impl Renderer<'_> {
    pub(super) fn literal(&mut self, out: &mut String, text: &str) {
        self.review.insert("literal TeX");
        let trimmed = text.replace(['\r', '\n', '\t'], " ");
        out.push_str("\\tex_literal(\"");
        for c in trimmed.chars() {
            match c {
                '\\' => out.push_str("\\\\"),
                '"' => out.push_str("\\u{22}"),
                // In Yulang a percent sign can open interpolation.
                '%' => out.push_str("\\u{25}"),
                x if x.is_control() => write!(out, "\\u{{{:x}}}", x as u32).unwrap(),
                _ => out.push(c),
            }
        }
        out.push_str("\")");
    }

    pub(super) fn inline(&mut self, out: &mut String, text: &str) {
        let mut s = text;
        while !s.is_empty() {
            let first = s.chars().next().unwrap();
            let rest = &s[first.len_utf8()..];
            if first == '%' {
                self.review.insert("comment");
                s = rest.split_once('\n').map_or("", |(_, t)| t);
                continue;
            }
            if let Some((formula, tail)) = s.strip_prefix("$$").and_then(|r| r.split_once("$$")) {
                if let Some(m) = math(formula) {
                    write!(out, "\n\n$$ {m} $$\n\n").unwrap();
                } else {
                    self.literal(out, &s[..s.len() - tail.len()]);
                }
                s = tail;
                continue;
            }
            if first == '$' {
                if let Some((formula, tail)) = rest.split_once('$') {
                    if let Some(m) = math(formula) {
                        write!(out, "$ {m} $").unwrap();
                    } else {
                        self.literal(out, &s[..s.len() - tail.len()]);
                    }
                    s = tail;
                    continue;
                }
            }
            if first == '\\' {
                let len = rest
                    .find(|c: char| !c.is_ascii_alphabetic())
                    .unwrap_or(rest.len());
                let (command, tail) = rest.split_at(len);
                if matches!(command, "textbf" | "emph" | "textit" | "textsf" | "texttt")
                    && let Some((text, after)) = group(tail, '{', '}')
                    && plain(text)
                    && !text.is_empty()
                {
                    self.review.insert("font style");
                    out.push_str(text);
                    s = after;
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
                            self.literal(out, extra);
                            out.push('）');
                        }
                        self.review.insert("bibliography placeholder");
                        s = after;
                        continue;
                    }
                }
                if matches!(command, "ref" | "eqref" | "Cref" | "cref")
                    && let Some((key, after)) = group(tail, '{', '}')
                    && let Some(Some(id)) = self.labels.get(key)
                {
                    write!(out, "\\ref:{id};").unwrap();
                    s = after;
                    continue;
                }
                if rest.starts_with('[')
                    && let Some((formula, after)) = rest[1..].split_once(r"\]")
                {
                    if let Some(m) = math(formula) {
                        write!(out, "\n\n$$ {m} $$\n\n").unwrap();
                    } else {
                        self.literal(out, &s[..s.len() - after.len()]);
                    }
                    s = after;
                    continue;
                }
                let remaining = if len == 0 {
                    &tail[tail.chars().next().map_or(0, char::len_utf8)..]
                } else {
                    tail
                };
                let after = group(remaining, '{', '}').map_or(remaining, |(_, tail)| tail);
                self.literal(out, &s[..s.len() - after.len()]);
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
