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
        out.push_str(line);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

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
