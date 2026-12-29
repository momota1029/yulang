use super::Section;
use super::formula::branches;

// Balanced arguments, including citation locators in theorem titles.
pub(super) fn group(s: &str, open: char, close: char) -> Option<(&str, &str)> {
    let s = s.trim_start().strip_prefix(open)?;
    let mut depth = 0usize;
    let mut it = s.char_indices();
    while let Some((i, c)) = it.next() {
        if c == '\\' {
            it.next();
            continue;
        }
        if c == '%' {
            it.find(|(_, c)| *c == '\n');
            continue;
        }
        if c == close && depth == 0 {
            return Some((&s[..i], &s[i + 1..]));
        }
        if c == open {
            depth += 1;
        }
        if c == close {
            depth -= 1;
        }
    }
    None
}
fn command<'a>(s: &'a str, name: &str) -> Option<(&'a str, &'a str)> {
    group(s.trim_start().strip_prefix(name)?, '{', '}')
}
fn heading(s: &str) -> Option<(usize, &str, &str, bool)> {
    let (level, after) = [r"\section", r"\subsection", r"\subsubsection"]
        .iter()
        .enumerate()
        .find_map(|(i, key)| s.trim_start().strip_prefix(key).map(|rest| (i + 1, rest)))?;
    let rest = after.strip_prefix('*').unwrap_or(after);
    let rest = group(rest, '[', ']').map_or(rest, |(_, tail)| tail);
    let (title, tail) = group(rest, '{', '}')?;
    Some((level, title, tail, !after.starts_with('*')))
}

// A raw substring search mistakes comments and escaped backslashes for
// closing commands. This iterator only walks the current physical line.
fn controls(line: &str) -> impl Iterator<Item = (usize, &str)> {
    let mut chars = line.char_indices();
    std::iter::from_fn(move || {
        while let Some((at, ch)) = chars.next() {
            if ch == '%' {
                return None;
            }
            if ch == '\\' {
                chars.next();
                return Some((at, &line[at..]));
            }
        }
        None
    })
    .fuse()
}

pub(super) fn literal_environment(name: &str) -> bool {
    matches!(
        name,
        "verbatim" | "verbatim*" | "lstlisting" | "minted" | "comment"
    )
}

pub(super) fn sections(s: &str) -> (&str, Section<'_>, Vec<Section<'_>>) {
    let mut preamble = None;
    let mut body = 0;
    let mut end = s.len();
    let mut offset = 0;
    let mut result: Vec<Section<'_>> = vec![];
    let mut active = Vec::<usize>::new();
    let mut verbatim = None;
    for line in s.split_inclusive('\n') {
        let mut start = offset;
        offset += line.len();
        let mut line = line;
        if let Some(name) = verbatim {
            if command(line, r"\end").is_some_and(|(arg, _)| arg == name) {
                verbatim = None;
            }
            continue;
        }
        if let Some((name, tail)) = command(line, r"\begin") {
            if literal_environment(name) {
                verbatim = Some(name);
            }
            if name == "document" {
                preamble = Some(&s[..start]);
                line = tail;
                start = offset - line.len();
                body = if line.trim().is_empty() {
                    offset
                } else {
                    start
                };
                result.clear();
                active.clear();
            } else if verbatim.is_some() {
                continue;
            }
        }
        let close = controls(line).find(|(_, tail)| tail.starts_with(r"\end{document}"));
        if let Some((at, _)) = close {
            line = &line[..at];
            end = start + at;
        }
        if let Some((level, title, _, _)) = heading(line) {
            while active.last().is_some_and(|&i| result[i].level >= level) {
                result[active.pop().unwrap()].end = start;
            }
            active.push(result.len());
            result.push(Section {
                title,
                start,
                end,
                level,
            });
        }
        if close.is_some() {
            break;
        }
    }
    for i in active {
        result[i].end = end;
    }
    // Fragments without a document environment keep all their text, even
    // before the first heading. The original section picker stays unchanged.
    let all = Section {
        title: "全文",
        start: body,
        end,
        level: 1,
    };
    if result.is_empty() && body < end {
        result.push(all.clone());
    }
    let before = result.first().map_or(0, |s| s.start);
    (preamble.unwrap_or(&s[..before]), all, result)
}

pub(super) struct Block<'a> {
    pub start: usize,
    pub original: &'a str,
    pub kind: &'a str,
    pub text: &'a str,
    pub title: Option<&'a str>,
    pub label: Option<&'a str>,
    pub numbered: bool,
    pub level: usize,
    pub statement: Option<&'static str>,
    pub body_on_next_line: bool,
    pub branches: Vec<branches::Row<'a>>,
}

fn statement(kind: &str) -> Option<&'static str> {
    Some(match kind.trim_end_matches('*') {
        "definition" | "defn" | "def" => "definition",
        "theorem" | "thm" => "theorem",
        "lemma" | "lem" => "lemma",
        "proposition" | "prop" => "proposition",
        "corollary" | "cor" => "corollary",
        "remark" | "rem" => "remark",
        "example" => "example",
        "exercise" => "exercise",
        "proof" => "proof",
        _ => return None,
    })
}
pub(super) fn blocks(s: &str) -> Vec<Block<'_>> {
    let mut lines = s.split_inclusive('\n').peekable();
    let mut result = vec![];
    let mut end = 0;
    while let Some(line) = lines.next() {
        let start = end;
        end += line.len();
        let mut b = Block {
            start,
            original: "",
            kind: "paragraph",
            text: "",
            title: None,
            label: None,
            numbered: false,
            level: 0,
            statement: None,
            body_on_next_line: false,
            branches: Vec::new(),
        };
        if let Some((level, title, tail, numbered)) = heading(line) {
            b.level = level;
            b.text = title;
            b.kind = "heading";
            let mut extra = tail;
            if extra.trim().is_empty()
                && lines
                    .peek()
                    .is_some_and(|l| command(l, r"\label").is_some())
            {
                extra = lines.next().unwrap();
                end += extra.len();
            }
            if let Some((k, t)) = command(extra, r"\label") {
                b.label = Some(k);
                extra = t;
            }
            b.title = (!extra.trim().is_empty()).then_some(extra.trim());
            b.numbered = numbered;
        } else if let Some((name, tail)) = command(line, r"\begin") {
            let closing = format!("\\end{{{name}}}");
            let mut depth = 1;
            let mut closed = false;
            let mut scan = tail;
            loop {
                for (_, tail) in controls(scan) {
                    if command(tail, r"\begin").is_some_and(|(k, _)| k == name) {
                        depth += 1;
                    } else if let Some(after) = tail.strip_prefix(&closing) {
                        depth -= 1;
                        if depth == 0 {
                            // Keep the entire line literal if there is other
                            // content after the environment, including comments.
                            closed = after.trim().is_empty();
                            break;
                        }
                    }
                }
                if depth == 0 {
                    break;
                }
                let Some(next) = lines.next() else {
                    break;
                };
                end += next.len();
                scan = next;
            }
            let raw = &s[start..end];
            b.kind = "tex";
            if closed
                && let Some((_, body)) = command(raw, r"\begin")
                && let Some(mut text) = body.trim_end().strip_suffix(&closing)
            {
                if name == "align*" && raw.trim_start().starts_with(r"\begin{align*}") {
                    b.kind = name;
                }
                if name == "equation" || statement(name).is_some() {
                    b.kind = name;
                }
                let original_body = text;
                b.statement = statement(name);
                if b.statement.is_some()
                    && let Some((title, rest)) = group(text, '[', ']')
                {
                    b.title = Some(title);
                    text = rest;
                }
                if let Some((key, rest)) = command(text, r"\label") {
                    b.label = Some(key);
                    text = rest;
                }
                let prefix = original_body.len() - text.trim_start().len();
                b.body_on_next_line = original_body[..prefix].contains('\n');
                b.text = text.trim();
                b.numbered =
                    b.statement.is_some() && b.statement != Some("proof") && !name.ends_with('*');
                if name == "equation" && b.label.is_none() {
                    (b.label, b.text) = branches::label(b.text);
                }
                if name == "subequations"
                    && raw.trim_start().starts_with(r"\begin{subequations}")
                    && let Some(rows) = branches::rows(b.text)
                {
                    b.kind = name;
                    b.numbered = true;
                    b.branches = rows;
                }
            }
        } else {
            // An environment at the start of a line can belong to a display
            // inside this paragraph. Keep it in the same item so an array is
            // either translated whole or indexed as one unconverted formula.
            let mut previous = line;
            let mut display_end = end;
            while let Some(next) = lines.peek() {
                if next.trim().is_empty() || heading(next).is_some() {
                    break;
                }
                if end >= display_end && matches!(previous.trim(), r"\[" | "$$") {
                    let tail = s[end - previous.len()..].trim_start();
                    // Bound lookahead on unmatched openers to the formula budget.
                    let limit = tail.floor_char_boundary(4100.min(tail.len()));
                    if let Some(f) = super::math::delimited(&tail[..limit]) {
                        display_end = s.len() - tail.len() + f.raw.len();
                    }
                }
                if end >= display_end && command(next, r"\begin").is_some() {
                    break;
                }
                previous = lines.next().unwrap();
                end += previous.len();
            }
            b.text = s[start..end].trim();
        }
        while lines.peek().is_some_and(|l| l.trim().is_empty()) {
            end += lines.next().unwrap().len();
        }
        b.original = &s[start..end];
        result.push(b);
    }
    result
}
