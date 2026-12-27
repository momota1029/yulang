//! Keep code as one inert block, with line numbers outside the source.
use super::{Span, Tex};
use std::fmt::Write;

pub(super) const PREAMBLE: &str = r"\usepackage{listings}
\lstset{basicstyle=\ttfamily\footnotesize,columns=fullflexible,
  keepspaces=true,showstringspaces=false,breaklines=true,
  numberstyle=\tiny,numbersep=1em}
";

fn number(info: &str) -> Option<u32> {
    info.split_ascii_whitespace()
        .find_map(|field| field.strip_prefix("first="))?
        .parse()
        .ok()
        .filter(|n| (1..=10_000_000).contains(n))
}

// A listing must not close its own literal environment. TeX can rewrite
// ^^ sequences before tokenization. Keep those inputs in escaped text.
fn literal(code: &str) -> bool {
    !(code.contains(r"\end") && code.contains("lstlisting"))
        && !code.contains("^^")
        && !code
            .chars()
            .any(|c| c.is_control() && c != '\n' && c != '\t')
}

pub(super) fn prepare(spans: &mut Vec<Span<'_>>) {
    if !spans.iter().any(|s| s.kind == "code-block") {
        return;
    }
    let slides = spans.iter().any(|s| s.kind == "slide-start");
    let lua = spans
        .iter()
        .any(|s| s.kind == "paper" && s.name.split_ascii_whitespace().any(|f| f == "engine=lua"));
    let mut out = Vec::with_capacity(spans.len());
    for mut part in spans.drain(..) {
        if part.kind != "code-block"
            || !slides && (lua || part.text.is_ascii()) && literal(&part.text)
        {
            out.push(part);
            continue;
        }
        // A positioned slide needs lines rather than a fragile environment.
        // The 8-bit listings reader also cannot handle arbitrary UTF-8.
        let code = std::mem::take(&mut part.text);
        let first = number(part.name);
        part.kind = "paragraph";
        part.name = "";
        part.family = "";
        part.article_size = Some(8);
        for (i, line) in code.lines().enumerate() {
            out.push(part.clone());
            let mut text = part.clone();
            text.kind = "text";
            text.family = "literal";
            if let Some(n) = first {
                write!(text.text, "{}   ", n as usize + i).unwrap();
            }
            text.text.push_str(if line.is_empty() { " " } else { line });
            out.push(text);
        }
    }
    *spans = out;
}

pub(super) fn environment(part: &Span<'_>) -> Tex {
    if !literal(&part.text) {
        return Err("invalid listing".into());
    }
    // Arbitrary fence metadata is not a listings option or a TeX command.
    let language = part.name.split_ascii_whitespace().nth(1).unwrap_or("");
    let mut options = Vec::new();
    let known = match language.to_ascii_lowercase().as_str() {
        "python" | "py" => "Python",
        "matlab" | "m" => "Matlab",
        "r" => "R",
        "bash" | "sh" => "bash",
        "c" => "C",
        "cpp" | "c++" => "C++",
        "java" => "Java",
        _ => "",
    };
    if !known.is_empty() {
        options.push(format!("language={known}"));
    }
    if let Some(stop) = part
        .name
        .split_ascii_whitespace()
        .filter_map(|field| field.strip_prefix("tabsize=")?.parse::<u8>().ok())
        .filter(|n| (1..=32).contains(n))
        .next_back()
    {
        options.push(format!("tabsize={stop}"));
    }
    let mut fields = part.name.split_ascii_whitespace();
    if fields.any(|s| s == "frame=single") {
        options.push("frame=single".to_owned());
        if let Some(shade) = part
            .name
            .split_ascii_whitespace()
            .find_map(|s| s.strip_prefix("shade="))
            .and_then(|s| s.parse::<u8>().ok())
            .filter(|n| (1..=100).contains(n))
        {
            options.push(format!(r"backgroundcolor=\color{{black!{shade}}}"));
        }
    }
    if let Some(n) = number(part.name) {
        let digits = (n as usize + part.text.lines().count()).to_string().len();
        let margin = (digits.div_ceil(2) + 1).max(3);
        options.push(format!(
            "numbers=left,firstnumber={n},xleftmargin={margin}em"
        ));
    }
    let mut out = format!("\\begin{{lstlisting}}[{}]\n", options.join(","));
    out.push_str(&part.text);
    if !out.ends_with('\n') {
        out.push('\n');
    }
    out.push_str(r"\end{lstlisting}");
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::super::export;

    #[test]
    fn raw_lines_are_preserved_without_reinterpreting_them_as_markup() {
        let source = concat!(
            "code-block 1 listing\nlisting Python first=84\n",
            "|def price(x):\n|    return '$' + str(x)  # 10%\n|\n",
            "|print(r'\\end{tabular}\\YumarkBibliography{}')\n|\n",
        );
        let tex = export(source).unwrap();
        assert!(tex.contains(r"\usepackage{listings}"));
        assert!(tex.contains(
            r"\begin{lstlisting}[language=Python,numbers=left,firstnumber=84,xleftmargin=3em]"
        ));
        assert!(tex.contains("def price(x):\n    return '$' + str(x)  # 10%\n\nprint(r'\\end{tabular}\\YumarkBibliography{}')\n\\end{lstlisting}"));
    }

    #[test]
    fn listing_keeps_tabs_and_a_numeric_tab_stop() {
        let tex =
            export("code-block 1 listing\nlisting C tabsize=4 first=8\n|\tif (a)\n|\t\tf();\n")
                .unwrap();
        assert!(tex.contains("language=C,tabsize=4,numbers=left,firstnumber=8"));
        assert!(tex.contains("\n\tif (a)\n\t\tf();\n"));
        for stop in ["0", "33", "4,escapechar=$"] {
            let tex = export(&format!(
                "code-block 1 listing\nlisting C tabsize={stop}\n|a\tb\n"
            ))
            .unwrap();
            assert!(!tex.contains("tabsize=") && !tex.contains("escapechar="));
        }
    }

    #[test]
    fn frame_and_shade_keep_typed_options() {
        let shown =
            export("code-block 1 listing\nlisting R frame=single shade=3 first=94\n|x <- 2\n")
                .unwrap();
        assert!(shown.contains(
            r"[language=R,frame=single,backgroundcolor=\color{black!3},numbers=left,firstnumber=94,"
        ));
        for bad in ["shade=101", "shade=3],escapechar=$", "shade=-1"] {
            let tex = export(&format!(
                "code-block 1 listing\nlisting text frame=single {bad}\n|x\n"
            ))
            .unwrap();
            assert!(!tex.contains("backgroundcolor"));
            assert!(!tex.contains("escapechar"));
        }
    }

    #[test]
    fn control_words_cannot_end_the_environment_or_set_options() {
        let injected = "code-block 1 listing\nlisting other,escapechar=$ first=2]\n|print(2)\n";
        let tex = export(injected).unwrap();
        assert!(!tex.contains("escapechar="));
        assert!(!tex.contains("firstnumber="));
        for line in [r"\end{lstlisting}\input{secret}", r"^^5cend{lstlisting}"] {
            let tex = export(&format!("code-block 1 listing\nlisting text\n|{line}\n")).unwrap();
            assert!(!tex.contains(r"\begin{lstlisting}"));
            assert!(!tex.contains(r"\input{secret}"));
            assert!(tex.contains(r"\texttt{"));
        }
    }
}
