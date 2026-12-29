//! Indent only the emitted document body, after resolving labels. In
//! particular, a literal environment or a line of code is not markup.
const UNIT: &str = "  ";

fn literal(name: &str) -> bool {
    matches!(
        name.trim_end_matches('*'),
        "verbatim"
            | "Verbatim"
            | "BVerbatim"
            | "lstlisting"
            | "minted"
            | "alltt"
            | "semiverbatim"
            | "filecontents"
            | "comment"
    )
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Scope<'a> {
    Environment(&'a str),
    Group,
}

/// A group can span lines inside an environment and vice versa. Only
/// leading closes change this line's margin. Skip escaped symbols,
/// comments and literal text even when they contain apparent delimiters.
fn line_depth<'a>(line: &'a str, levels: &mut Vec<Scope<'a>>) -> usize {
    let mut depth = levels.len();
    let mut rest = line.trim_start_matches([' ', '\t']);
    let mut leading = true;
    // The drawing writer emits a path's moves and segments on their
    // own lines. They belong to the path, one level below its command.
    if levels.last() == Some(&Scope::Environment("tikzpicture"))
        && (rest.starts_with('(') || rest.starts_with("-- ") || rest.starts_with(".. controls "))
    {
        depth += 1;
    }
    while let Some(at) = rest.find(['%', '\\', '{', '}']) {
        leading &= rest[..at].trim().is_empty();
        rest = &rest[at..];
        if let Some(tail) = rest.strip_prefix('{') {
            levels.push(Scope::Group);
            leading = false;
            rest = tail;
            continue;
        }
        if let Some(tail) = rest.strip_prefix('}') {
            if levels.last() == Some(&Scope::Group) {
                levels.pop();
                if leading {
                    depth = levels.len();
                }
            }
            rest = tail;
            continue;
        }
        let Some(tail) = rest.strip_prefix('\\') else {
            break;
        };
        let Some(first) = tail.chars().next() else {
            break;
        };
        if !first.is_ascii_alphabetic() {
            rest = &tail[first.len_utf8()..];
            leading = false;
            continue;
        }
        let command = tail.len()
            - tail
                .trim_start_matches(|c: char| c.is_ascii_alphabetic())
                .len();
        let (word, tail) = tail.split_at(command);
        rest = tail;
        if word == "verb" {
            let text = tail.strip_prefix('*').unwrap_or(tail);
            let Some(delimiter) = text.chars().next() else {
                break;
            };
            let Some((_, after)) = text[delimiter.len_utf8()..].split_once(delimiter) else {
                break;
            };
            rest = after;
            leading = false;
            continue;
        }
        if !matches!(word, "begin" | "end") {
            leading = false;
            continue;
        }
        let Some((env, after)) = tail.strip_prefix('{').and_then(|s| s.split_once('}')) else {
            break;
        };
        rest = after;
        if word == "begin" {
            levels.push(Scope::Environment(env));
            leading = false;
            if literal(env) {
                break;
            }
        } else if levels.last() == Some(&Scope::Environment(env)) {
            levels.pop();
            if leading {
                depth = levels.len();
            }
        }
    }
    depth
}

// A paragraph in the printer is one logical line, sometimes thousands
// of characters long. In ordinary prose a single inter-word space can
// also be a physical TeX line ending. Never split an argument, an inline
// formula or an explicit space. The width is a target, not a hard limit.
fn prose(out: &mut String, line: &str, depth: usize, levels: &[Scope<'_>]) {
    const WIDTH: usize = 96;
    if line.len() <= WIDTH
        // UpTeX can give a physical endline different spacing even
        // between ASCII tokens in a mixed Japanese paragraph.
        || !line.is_ascii()
        || !(line.starts_with(|c: char| c.is_ascii_alphabetic() || c == '$')
            || [
                r"\item ",
                r"\noindent ",
                r"\emph{",
                r"\textbf{",
                r"\textit{",
                r"\textup{",
            ]
            .iter()
            .any(|token| line.starts_with(token)))
        || line.contains(['%', '&', '\t'])
        || [
            r"\verb",
            r"\lstinline",
            r"\begin{",
            r"\end{",
            r"\\",
            r"\(",
            r"\[",
            "$$",
        ]
        .iter()
        .any(|token| line.contains(token))
        || !levels.iter().all(|scope| {
            matches!(
                scope,
                Scope::Environment(
                    "abstract"
                        | "proof"
                        | "theorem"
                        | "lemma"
                        | "proposition"
                        | "corollary"
                        | "remark"
                        | "definition"
                        | "claim"
                        | "example"
                        | "enumerate"
                        | "itemize"
                        | "description"
                )
            )
        })
    {
        out.push_str(line);
        return;
    }
    let width = WIDTH.saturating_sub(UNIT.len() * depth).max(48);
    let (mut group, mut math, mut slash) = (0usize, false, false);
    let bytes = line.as_bytes();
    let breaks = line.char_indices().filter_map(|(i, c)| {
        if slash {
            slash = false;
            return None;
        }
        match c {
            '\\' => slash = true,
            '{' => group += 1,
            '}' => group = group.saturating_sub(1),
            '$' if group == 0 => math = !math,
            ' ' if !math && group == 0 && i > 0 && i + 1 < bytes.len() => {
                // Preserve intentional runs of spaces.
                if bytes[i - 1].is_ascii_graphic() && bytes[i + 1].is_ascii_graphic() {
                    return Some(i);
                }
            }
            _ => (),
        }
        None
    });
    let mut start = 0;
    let mut last = None;
    for i in breaks.chain([line.trim_end_matches(['\r', '\n']).len()]) {
        if i - start > width
            && let Some(at) = last
        {
            out.push_str(&line[start..at]);
            out.push('\n');
            for _ in 0..depth {
                out.push_str(UNIT);
            }
            start = at + 1;
        }
        last = Some(i);
    }
    out.push_str(&line[start..]);
}

pub(super) fn document(out: &mut String, body: &str) {
    let mut levels = Vec::new();
    let start = out.len();
    let mut blank = false;
    for line in body.split_inclusive('\n') {
        if let Some(&Scope::Environment(env)) = levels.last()
            && literal(env)
        {
            // Do not reindent verbatim content or its end marker.
            if line
                .trim_start()
                .strip_prefix(r"\end{")
                .and_then(|s| s.split_once('}'))
                .is_some_and(|(name, _)| name == env)
            {
                line_depth(line, &mut levels);
            }
            out.push_str(line);
            continue;
        }
        // Adjacent blocks can both request a paragraph break. Keep one
        // blank line between them, without adding one at either edge of
        // the document. Literal environments above own every input byte.
        if line.trim_matches([' ', '\t', '\r', '\n']).is_empty() {
            blank = true;
            continue;
        }
        if blank && out.len() > start {
            out.push('\n');
        }
        blank = false;
        let depth = line_depth(line, &mut levels);
        // A display may leave a TeX source space before its continuation.
        // The empty outer margin needs normalising too. Escaped spaces,
        // ideographic spaces and all literal lines above remain intact.
        let line = line.trim_start_matches([' ', '\t']);
        for _ in 0..depth {
            out.push_str(UNIT);
        }
        prose(out, line, depth, &levels);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn long_prose_wraps_only_between_words_and_keeps_the_margin() {
        let formula = format!("$ {} x $", "x + ".repeat(40));
        let italic = format!("\\emph{{{}}}", "a separated phrase ".repeat(8));
        let line = format!(
            "First {}{formula} {italic} word\\ pair in the proof.",
            "a word ".repeat(20)
        );
        let input = format!("\\begin{{proof}}\n{line}\n\\end{{proof}}\n");
        let mut once = String::new();
        document(&mut once, &input);
        assert!(once.lines().count() >= 6);
        assert!(once.contains(&formula) && once.contains(&italic) && once.contains(r"word\ pair"));
        let mut twice = String::new();
        document(&mut twice, &once);
        assert_eq!(once, twice);
        assert_eq!(
            once.lines()
                .filter_map(|s| s.strip_prefix(UNIT))
                .collect::<Vec<_>>()
                .join(" "),
            line
        );
        for keep in [
            format!("Keep \\verb|{line}|"),
            format!("Annotated {line} % note"),
            "段落の 行の途中 ".repeat(30),
        ] {
            let mut out = String::new();
            document(&mut out, &keep);
            assert_eq!(out, keep);
        }
    }

    #[test]
    fn keep_run_in_titles_together_when_the_paragraph_wraps() {
        let prefix = r"\textbf{Uniform control.}";
        let s = format!("{prefix} {}", "We use the following estimate. ".repeat(8));
        let mut out = String::new();
        document(&mut out, &s);
        assert!(out.starts_with(prefix) && out.lines().count() > 1);
        assert_eq!(out.replace('\n', " "), s);
        let mixed = format!(r"\noindent \textit{{和文の見出し．}} $ x $を固定する．{s}");
        let mut out = String::new();
        document(&mut out, &mixed);
        assert_eq!(out, mixed);
    }

    #[test]
    fn proof_list_and_aligned_equation_keep_their_own_margins() {
        let body = r"\section{First}
\begin{proof}[Idea]
\begin{enumerate}
\item With $x$.
\begin{equation}
\begin{aligned}
x &= 2 \\
y &= 3
\end{aligned}\label{pair}
\end{equation}
\end{enumerate}

This concludes the proof.
\end{proof}
Next.";
        let expected = r"\section{First}
\begin{proof}[Idea]
  \begin{enumerate}
    \item With $x$.
    \begin{equation}
      \begin{aligned}
        x &= 2 \\
        y &= 3
      \end{aligned}\label{pair}
    \end{equation}
  \end{enumerate}

  This concludes the proof.
\end{proof}
Next.";
        for input in [body, expected] {
            let mut out = String::new();
            document(&mut out, input);
            assert_eq!(out, expected);
        }
    }

    #[test]
    fn multiline_arguments_and_tikz_segments_keep_their_own_level() {
        let expected = r"\begin{frame}
  \resizebox{\linewidth}{!}{%
    \begin{tikzpicture}
      \path[draw={rgb,255:red,1;green,2;blue,3}]
        (0,0)
        -- (1,2)
        .. controls (3,4) and (5,6) .. (7,8);
      \node at (0,0) {\{ \verb*+}+ \}}; % {
    \end{tikzpicture}%
  }
  \textbf{\emph{%
      Two levels.
  }} More.
\end{frame}
Next.";
        let flat = expected
            .lines()
            .map(str::trim_start)
            .collect::<Vec<_>>()
            .join("\n");
        for input in [&flat[..], expected] {
            let mut out = String::new();
            document(&mut out, input);
            assert_eq!(out, expected);
        }
    }

    #[test]
    fn outer_prose_returns_to_column_zero_after_a_display() {
        let mut out = String::new();
        document(
            &mut out,
            "  \\begin{equation}\na=b\n \\end{equation}\n Then.\n\t\\ Next.\n　字下げ。\n",
        );
        assert_eq!(
            out,
            "\\begin{equation}\n  a=b\n\\end{equation}\nThen.\n\\ Next.\n　字下げ。\n"
        );
    }

    #[test]
    fn repeated_paragraph_breaks_collapse_only_in_ordinary_output() {
        let body = "\n\n\\begin{proof}\nFirst.\n\n \t\n\nSecond.\n\n\n\\begin{verbatim}\n a\n\n\n\tb\n\\end{verbatim}\n\n\n\\end{proof}\n\n";
        let mut out = String::from("\\begin{document}\n");
        document(&mut out, body);
        assert_eq!(
            out,
            concat!(
                "\\begin{document}\n\\begin{proof}\n",
                "  First.\n\n  Second.\n\n",
                "  \\begin{verbatim}\n a\n\n\n\tb\n\\end{verbatim}\n\n",
                "\\end{proof}\n"
            )
        );
    }

    #[test]
    fn ignores_comments_literal_text_and_single_line_environments() {
        let mut out = String::new();
        let body = r"\begin{frame}[fragile]
\verb|\end{frame}| 50\% % \end{frame}
\\begin{fake} $\begin{pmatrix}a\\b\end{pmatrix}$
\begin{verbatim}
  \begin{example}
      code
\end{verbatim}
\pushQED{\qed}\begin{equation*}
x
\end{equation*}\popQED
\end{frame}
Text.";
        document(&mut out, body);
        assert!(
            out.contains("\\begin{verbatim}\n  \\begin{example}\n      code\n\\end{verbatim}\n")
        );
        assert!(out.contains("\n  \\pushQED{\\qed}\\begin{equation*}\n    x\n  \\end{equation*}"));
        assert!(out.ends_with("\n\\end{frame}\nText."));
    }
}
