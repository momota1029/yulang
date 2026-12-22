//! Import structural Beamer frames only. Keep slices of the input buffer
//! through inline rendering so repeated formulas retain distinct origins.
use super::{
    Renderer, math,
    scan::{self, group},
};
use std::fmt::Write;

pub(super) fn is_frame(b: &scan::Block<'_>) -> bool {
    frame(b).is_some()
}

fn frame<'a>(b: &scan::Block<'a>) -> Option<&'a str> {
    if b.kind != "tex" {
        return None;
    }
    let (name, rest) = group(b.original.trim_start().strip_prefix(r"\begin")?, '{', '}')?;
    if name != "frame" {
        return None;
    }
    let (inner, tail) = rest.rsplit_once(r"\end{frame}")?;
    // The block scanner leaves incomplete environments literal. Check the
    // closing line too, since an empty frame has no extracted body either.
    let mut line = inner.rsplit('\n').next()?.chars();
    while let Some(c) = line.next() {
        if c == '%' || c == '\\' && line.next().is_none() {
            return None;
        }
    }
    let tail = tail.trim();
    (tail.is_empty() || tail.starts_with('%')).then_some(inner)
}

#[derive(Default)]
struct Header<'a> {
    title: Option<&'a str>,
    label: Option<&'a str>,
    body: &'a str,
    review: std::collections::BTreeSet<&'static str>,
}

// Only a frame option or a label next to the frame title identifies the
// frame. A label inside a theorem or display belongs to that counter.
fn header(inner: &str) -> Header<'_> {
    let mut h = Header::default();
    let mut text = inner.trim_start();
    loop {
        if let Some((key, rest)) = text
            .strip_prefix(r"\label")
            .and_then(|s| group(s, '{', '}'))
            && h.label.is_none()
        {
            h.label = Some(key.trim());
            text = rest.trim_start();
        } else if text.starts_with('%') {
            h.review.insert("comment");
            text = text.split_once('\n').map_or("", |(_, t)| t.trim_start());
        } else if h.title.is_some() {
            break;
        } else if let Some((options, tail)) =
            group(text, '<', '>').or_else(|| group(text, '[', ']'))
        {
            for option in options.split(',') {
                if let Some(("label", key)) = option.trim().split_once('=')
                    && text.starts_with('[')
                    && h.label.is_none()
                    && !key.is_empty()
                    && !key.contains(['\\', '{', '}'])
                {
                    h.label = Some(key.trim());
                } else {
                    h.review.insert("frame options");
                }
            }
            text = tail.trim_start();
        } else {
            let head = text.strip_prefix(r"\frametitle").map_or(text, |s| {
                group(s, '[', ']').map_or(s, |(_, tail)| {
                    h.review.insert("short frame title");
                    tail
                })
            });
            if let Some((t, rest)) = group(head, '{', '}') {
                h.title = Some(t);
                text = rest.trim_start();
            } else {
                break;
            }
        }
    }
    h.body = text;
    h
}

pub(super) fn frame_label<'a>(b: &scan::Block<'a>) -> Option<&'a str> {
    header(frame(b)?).label.filter(|key| !key.is_empty())
}

// Retain exact source slices for the formula and macro locator. Only a
// leading or trailing command can be removed without splicing the body.
pub(super) fn equation_label(source: &str) -> (Option<&str>, &str) {
    let s = source.trim();
    if let Some((key, tail)) = s.strip_prefix(r"\label").and_then(|t| group(t, '{', '}')) {
        return (Some(key.trim()).filter(|k| !k.is_empty()), tail.trim());
    }
    if let Some((body, end)) = s.rsplit_once(r"\label")
        && !body.ends_with('\\')
        && !body.rsplit('\n').next().unwrap_or("").contains('%')
        && let Some((key, rest)) = group(end, '{', '}')
        && rest.trim().is_empty()
    {
        return (Some(key.trim()).filter(|k| !k.is_empty()), body.trim_end());
    }
    (None, s)
}

impl Renderer<'_> {
    pub(super) fn slide_block(&mut self, out: &mut String, b: &scan::Block<'_>) {
        let mut title = None;
        let mut label = None;
        let body = if let Some(inner) = frame(b) {
            let h = header(inner);
            self.review.extend(h.review);
            title = h.title;
            label = h.label.and_then(|k| self.labels.get(k)).cloned().flatten();
            h.body
        } else {
            self.review.insert("outside frame");
            if b.level > 0 {
                let Some(rest) = b.title else { return };
                if rest.starts_with('%') {
                    return;
                }
                rest
            } else {
                if b.original.lines().all(directive) {
                    return;
                }
                b.original
            }
        };

        out.push_str("\\slide[");
        if let Some(title) = title {
            if title.contains("$$") || title.contains(r"\[") || title.contains(r"\begin{equation}")
            {
                self.literal_with_math(out, title, "display in frame title");
            } else {
                self.inline(out, title);
            }
        }
        out.push_str("]{\n\n");
        if let Some(id) = label {
            writeln!(out, "\\slide_label(\"{id}\")\n").unwrap();
        }
        let start = out.len();
        let mut text = body.trim();
        let mut size = self.style.size;
        while let Some((n, rest)) = self.size_prefix(text) {
            size = n;
            text = rest;
        }
        if !self.columns(out, text, size) {
            self.slide_content(out, text, size);
        }
        // The backend requires a paragraph even on an intentionally blank slide.
        if out[start..].trim().is_empty() {
            out.push_str("\\tex_literal(\"　\")");
        }
        out.push_str("\n}");
    }

    fn size_prefix<'a>(&self, text: &'a str) -> Option<(u16, &'a str)> {
        let t = text.trim_start().strip_prefix('\\')?;
        let n = t
            .find(|c: char| !c.is_ascii_alphabetic())
            .unwrap_or(t.len());
        Some((self.style.font(&t[..n])?, t[n..].trim_start()))
    }

    // A place is absolute. Only convert entire column groups to independent
    // rectangles; preceding/following text would need measured vertical flow.
    fn columns(&mut self, out: &mut String, text: &str, size: u16) -> bool {
        let Some(cols) = self.style.columns(text) else {
            return false;
        };
        self.review.insert("Beamer columns");
        for (x, width, content) in cols {
            writeln!(
                out,
                "\\place(x={x},y=36,width={width},height={},wrap=false){{\n",
                219 - self.style.foot
            )
            .unwrap();
            self.slide_content(out, content, size);
            out.push_str("\n}\n\n");
        }
        true
    }

    fn slide_run(&mut self, out: &mut String, text: &str, size: u16, bullet: &mut Option<String>) {
        let text = text.trim();
        if text.is_empty() {
            return;
        }
        let start = out.len();
        if size != self.style.size {
            writeln!(out, "\\tex_fit({size}){{\n").unwrap();
        }
        let content = out.len();
        if let Some(marker) = bullet.take() {
            out.push_str(&marker);
        }
        self.inline(out, text);
        if out[content..].trim().is_empty() {
            out.truncate(start);
        } else if size != self.style.size {
            out.push_str("\n}");
        }
    }

    fn slide_content(&mut self, out: &mut String, mut text: &str, mut size: u16) {
        let mut bullet = None;
        let mut lists = Vec::<Option<usize>>::new();
        let mut s = text;
        while let Some(at) = s.find(['\\', '$', '%', '{', '\n']) {
            let token = &s[at..];
            if let Some(tail) = token.strip_prefix('\n') {
                // A single source newline is a space. At an empty line
                // finish the paragraph before the inline pass normalises it.
                if tail.trim_start_matches([' ', '\t', '\r']).starts_with('\n') {
                    self.slide_run(out, &text[..text.len() - token.len()], size, &mut bullet);
                    out.push_str("\n\n");
                    text = tail.trim_start();
                    s = text;
                } else {
                    s = tail;
                }
                continue;
            }
            if token.starts_with('{') {
                if let Some((inside, after)) = group(token, '{', '}')
                    && let Some((pt, content)) = self.size_prefix(inside)
                {
                    self.slide_run(out, &text[..text.len() - token.len()], size, &mut bullet);
                    out.push_str("\n\n");
                    self.slide_run(out, content, pt, &mut bullet);
                    out.push_str("\n\n");
                    text = after.trim_start();
                    s = text;
                } else {
                    s = &token[1..];
                }
                continue;
            }
            if token.starts_with('%') {
                s = token.split_once('\n').map_or("", |(_, t)| t);
                continue;
            }
            if let Some(f) = math::delimited(token) {
                s = &token[f.raw.len()..];
                continue;
            }
            let Some(rest) = token.strip_prefix('\\') else {
                s = &token[1..];
                continue;
            };
            let n = rest
                .find(|c: char| !c.is_ascii_alphabetic())
                .unwrap_or(rest.len());
            let (name, tail) = rest.split_at(n);
            let mut next = tail;
            let mut marker = None;
            let mut heading = None;
            let mut literal = false;
            match name {
                "begin" | "end" if let Some((env, after)) = group(tail, '{', '}') => {
                    next = after;
                    let open = name == "begin";
                    match env {
                        "itemize" | "description" | "enumerate" => {
                            if open {
                                lists.push((env == "enumerate").then_some(0))
                            } else {
                                lists.pop();
                            }
                        }
                        "center" | "flushleft" | "flushright" | "figure" | "quote" | "block"
                        | "exampleblock" | "alertblock" | "columns" | "column" | "minipage" => {}
                        _ if open && scan::literal_environment(env) => {
                            let close = format!("\\end{{{env}}}");
                            next = after.split_once(&close).map_or("", |(_, t)| t);
                            literal = true;
                        }
                        _ => {
                            s = after;
                            continue;
                        }
                    }
                    if open
                        && !literal
                        && !matches!(env, "center" | "quote" | "flushleft" | "flushright")
                    {
                        next = group(next, '[', ']').map_or(next, |(_, t)| t);
                        if matches!(env, "column" | "minipage") {
                            next = group(next, '{', '}').map_or(next, |(_, t)| t);
                        } else if matches!(env, "block" | "alertblock" | "exampleblock")
                            && let Some((title, after_title)) = group(next, '{', '}')
                        {
                            heading = Some(title);
                            next = after_title;
                        }
                    }
                }
                "item" => {
                    next = group(tail, '<', '>').map_or(tail, |(_, t)| t);
                    marker = Some(if let Some(Some(num)) = lists.last_mut() {
                        *num += 1;
                        format!("{num}． ")
                    } else {
                        String::from("• ")
                    });
                }
                "vspace" | "hspace" | "column" if let Some((_, t)) = group(tail, '{', '}') => {
                    next = t
                }
                "par" | "centering" | "vfill" | "medskip" | "bigskip" | "smallskip" => {}
                _ if self.style.font(name).is_some() => {}
                _ => {
                    // Skip escaped symbols and whole arguments of unfamiliar
                    // commands. Inline rendering retains the original spelling.
                    s = if n == 0 {
                        &tail[tail.chars().next().map_or(0, char::len_utf8)..]
                    } else {
                        group(tail, '{', '}').map_or(tail, |(_, t)| t)
                    };
                    continue;
                }
            }
            self.review.insert("Beamer layout");
            self.slide_run(out, &text[..text.len() - token.len()], size, &mut bullet);
            if let Some(pt) = self.style.font(name) {
                size = pt;
            }
            if !out.ends_with('\n') {
                out.push_str("\n\n");
            }
            if literal {
                self.literal(out, &token[..token.len() - next.len()]);
                out.push_str("\n\n");
            }
            if let Some(title) = heading {
                self.slide_run(out, title, size, &mut bullet);
                out.push_str("\n\n");
            }
            if let Some(marker) = marker {
                bullet = Some(marker);
            }
            text = next.trim_start();
            s = text;
        }
        self.slide_run(out, text, size, &mut bullet);
    }
}

fn directive(line: &str) -> bool {
    let line = line.trim();
    if line.is_empty() || line.starts_with('%') {
        return true;
    }
    let Some(rest) = line.strip_prefix('\\') else {
        return false;
    };
    let n = rest
        .find(|c: char| !c.is_ascii_alphabetic())
        .unwrap_or(rest.len());
    let (name, mut tail) = rest.split_at(n);
    if name == "newif"
        && let Some(flag) = tail.trim().strip_prefix(r"\if")
    {
        return flag.chars().all(|c| c.is_ascii_alphabetic());
    }
    if !matches!(
        name,
        "appendix"
            | "begingroup"
            | "endgroup"
            | "fi"
            | "else"
            | "input"
            | "include"
            | "newcommand"
            | "renewcommand"
            | "providecommand"
            | "author"
            | "title"
            | "subtitle"
            | "date"
            | "institute"
            | "label"
            | "maketitle"
            | "titlepage"
            | "part"
    ) && !name.starts_with("if")
        && !name.ends_with("true")
        && !name.ends_with("false")
    {
        return false;
    }
    while let Some((_, after)) = group(tail, '{', '}').or_else(|| group(tail, '[', ']')) {
        tail = after;
    }
    tail.trim().is_empty() || tail.trim_start().starts_with('%')
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn repeated_math_keeps_both_frame_offsets() {
        let tex = r"\begin{frame}[t]
\frametitle[short]{A $x$}
\begin{block}{Note}
\begin{enumerate}\item $x$\item text\end{enumerate}
\end{block}
\end{frame}";
        let mut renderer = Renderer {
            tex,
            ..Default::default()
        };
        let mut out = String::new();
        renderer.slide_block(&mut out, &scan::blocks(tex)[0]);
        assert!(out.starts_with(r"\slide[A $"));
        assert!(out.contains("Note") && out.contains("2． text"));
        assert_eq!(renderer.formulas.len(), 2);
        for (formula, (start, _)) in renderer.formulas.iter().zip(tex.match_indices("$x$")) {
            assert_eq!(formula.span.start, start);
            let rendered = &out[formula.span.yu_start..formula.span.yu_end];
            assert!(rendered.starts_with('$') && rendered.ends_with('$'));
        }
    }

    #[test]
    fn verbatim_is_not_a_beamer_command_or_a_formula() {
        let tex = r"\begin{frame}[fragile]
\begin{verbatim}
\item $x$
\end{verbatim}
\end{frame}";
        let mut renderer = Renderer {
            tex,
            ..Default::default()
        };
        let mut out = String::new();
        renderer.slide_block(&mut out, &scan::blocks(tex)[0]);
        assert!(renderer.formulas.is_empty());
        assert!(out.contains(r"\\item $x$"));
        assert!(!is_frame(&scan::blocks(r"\begin{frame} % \end{frame}")[0]));
        assert!(is_frame(&scan::blocks(r"\begin{frame}\end{frame}")[0]));
    }
}
