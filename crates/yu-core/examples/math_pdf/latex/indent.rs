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

/// Count an environment on its own line or inside a grouping command
/// such as \resizebox or \pushQED. Skip escaped control symbols and
/// comments. An inline matrix can open and close on the same line.
fn line_depth<'a>(line: &'a str, levels: &mut Vec<&'a str>) -> usize {
    let mut depth = levels.len();
    let mut rest = line.trim_start_matches([' ', '\t']);
    let mut leading = true;
    while let Some(at) = rest.find(['%', '\\']) {
        leading &= rest[..at].trim().is_empty();
        rest = &rest[at..];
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
            levels.push(env);
            leading = false;
            if literal(env) {
                break;
            }
        } else if levels.last() == Some(&env) {
            levels.pop();
            if leading {
                depth = levels.len();
            }
        }
    }
    depth
}

pub(super) fn document(out: &mut String, body: &str) {
    let mut levels: Vec<&str> = Vec::new();
    for line in body.split_inclusive('\n') {
        if let Some(&env) = levels.last().filter(|env| literal(env)) {
            // Do not reindent verbatim content or its end marker.
            if line
                .trim_start()
                .strip_prefix(r"\end{")
                .and_then(|s| s.split_once('}'))
                .is_some_and(|(name, _)| name == env)
            {
                levels.pop();
            }
            out.push_str(line);
            continue;
        }
        let depth = line_depth(line, &mut levels);
        let line = if depth == 0 {
            line
        } else {
            line.trim_start_matches([' ', '\t'])
        };
        if !line.trim().is_empty() {
            for _ in 0..depth {
                out.push_str(UNIT);
            }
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
