//! Keep code as one inert block, with line numbers outside the source.
use super::{Index, Span, Tex, escape, take_text};
use std::fmt::Write;

pub(super) const PREAMBLE: &str = r"\usepackage{listings}
\lstset{basicstyle=\ttfamily\footnotesize,columns=fullflexible,
  keepspaces=true,showstringspaces=false,breaklines=true}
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

pub(super) struct Caption {
    text: String,
    label: String,
}

#[derive(Clone, Default)]
pub(super) struct Names {
    pub(super) caption_package: bool,
    first: Option<String>,
    current: Option<String>,
}

impl Names {
    pub fn declare(&self, out: &mut String) {
        if let Some(name) = self.first.as_deref().filter(|n| *n != "Listing") {
            writeln!(out, r"\renewcommand{{\lstlistingname}}{{{name}}}").unwrap();
        }
    }
}

pub(super) fn caption(
    part: &Span<'_>,
    spans: &mut &[Span<'_>],
    index: &mut Index,
    body: &mut String,
) -> Result<Option<Caption>, String> {
    let text = take_text(spans, index)?;
    let (_, tail) = spans
        .split_first()
        .filter(|(p, _)| p.kind == "listing-end")
        .ok_or("a listing caption must be one paragraph")?;
    *spans = tail;
    let name = escape(&part.text)?;
    let labels = index.label(part.name, part.family, &part.text)?;
    let title = &mut index.listing_names;
    title.caption_package |= part.kind == "listing-caption";
    if title.first.is_none() {
        title.first = Some(name.clone());
    } else if title.current.as_ref() != Some(&name) {
        writeln!(body, r"\renewcommand{{\lstlistingname}}{{{name}}}").unwrap();
    }
    title.current = Some(name);
    if spans.first().is_some_and(|p| p.kind == "code-block") {
        let label = if part.name.is_empty() {
            String::new()
        } else {
            index.label_key(part.name)
        };
        Ok(Some(Caption { text, label }))
    } else {
        // The safe fallback in prepare() can turn an unsupported literal
        // into escaped lines. Preserve the number and destination there.
        writeln!(body,r"\begin{{center}}\refstepcounter{{lstlisting}}{labels}\lstlistingname~\thelstlisting: {text}\end{{center}}").unwrap();
        Ok(None)
    }
}

pub(super) fn environment(part: &Span<'_>, caption: Option<Caption>) -> Tex {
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
    if let Some((prefix, limit)) = part
        .name
        .split_ascii_whitespace()
        .filter_map(|s| s.strip_prefix("emptylines="))
        .filter_map(|s| {
            let (prefix, digits) = s.strip_prefix('*').map_or(("", s), |rest| ("*", rest));
            let limit = digits.parse::<u16>().ok()?;
            (limit <= 4096).then_some((prefix, limit))
        })
        .next_back()
    {
        options.push(format!("emptylines={prefix}{limit}"));
    }
    use yu_core::typeset::pdf::mixed::callout::ListingFrame;
    if let Some(frame) = part
        .name
        .split_ascii_whitespace()
        .filter_map(|s| s.strip_prefix("frame="))
        .filter(|s| ListingFrame::parse(s).is_some())
        .next_back()
        .filter(|s| *s != "none")
    {
        options.push(format!("frame={frame}"));
    }
    if let Some(shade) = part
        .name
        .split_ascii_whitespace()
        .filter_map(|s| s.strip_prefix("shade=")?.parse::<u8>().ok())
        .filter(|n| (1..=100).contains(n))
        .next_back()
    {
        options.push(format!(r"backgroundcolor=\color{{black!{shade}}}"));
    }
    let margins = yu_core::typeset::pdf::mixed::japanese::imported::ListingMargins::read(part.name);
    if let Some(n) = number(part.name) {
        options.push(format!("numbers=left,firstnumber={n}"));
        if part
            .name
            .split_ascii_whitespace()
            .any(|f| f == "numbers=tiny")
        {
            options.push(r"numberstyle=\tiny".into());
        }
        if let Some(gap) = margins.sep {
            options.push(format!("numbersep={gap}"));
        }
    }
    if let Some(left) = margins.indent {
        options.push(format!("xleftmargin={left}"));
    }
    if let Some(caption) = caption {
        options.push(format!("caption={{{}}}", caption.text));
        if !caption.label.is_empty() {
            options.push(format!("label={{{}}}", caption.label));
        }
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
        assert!(tex.contains(r"\begin{lstlisting}[language=Python,numbers=left,firstnumber=84]"));
        assert!(tex.contains("def price(x):\n    return '$' + str(x)  # 10%\n\nprint(r'\\end{tabular}\\YumarkBibliography{}')\n\\end{lstlisting}"));
    }

    #[test]
    fn a_caption_can_point_forward_without_expanding_the_program() {
        let input = concat!(
            "listing-caption 1 texdoc-listing\nsample\n|Code\n",
            "text 1 \n\n|See, for example, \nauto-ref 1 \n\n|future\n",
            "listing-end 1 \n\n|\ncode-block 1 listing\nlisting Python\n",
            "|print(r'\\ref{future} # text')\n",
            "division 1 section\nfuture\n|Explanation\n",
            "auto-ref 1 tex-number\n\n|sample\n",
        );
        let tex = export(input).unwrap();
        assert_eq!(
            tex.matches(r"\renewcommand{\lstlistingname}{Code}").count(),
            1
        );
        assert!(
            tex.contains(r"caption={See, for example, Section~\ref{future}},label={sample}"),
            "{tex}"
        );
        assert!(tex.contains(r"print(r'\ref{future} # text')"));
        assert!(tex.contains(r"\ref{sample}"));
        assert!(!tex.contains('\0'));
        assert!(export(&input.replace("listing-end", "other")).is_err());
    }

    #[test]
    fn a_caption_and_its_target_survive_escaped_code() {
        let input = concat!(
            "listing-caption 1 texdoc-listing\nsample\n|Listing\n",
            "text 1 \n\n|First\nlisting-end 1 \n\n|\n",
            "code-block 1 listing\nlisting text\n|\\end{lstlisting}\\input{abc}\n",
            "auto-ref 1 tex-number\n\n|sample\n",
        );
        let tex = export(input).unwrap();
        assert!(tex.contains(r"\usepackage{listings}"));
        assert!(tex.contains(r"\refstepcounter{lstlisting}\label{sample}"));
        assert!(tex.contains(r"\ref{sample}"));
        assert!(!tex.contains(r"\input{abc}"));
        assert!(!tex.contains(r"\begin{lstlisting}"));
    }

    #[test]
    fn empty_line_limits_are_options_and_the_program_keeps_its_blank_lines() {
        let input = |value: &str| {
            export(&format!(
                "code-block 1 listing\nlisting C emptylines={value} first=9\n|a();\n|\n|\n|b();\n"
            ))
            .unwrap()
        };
        for value in ["0", "*1"] {
            let tex = input(value);
            assert!(tex.contains(&format!("emptylines={value},")), "{tex}");
            assert!(tex.contains("a();\n\n\nb();"));
        }
        for value in ["**1", "9999", "0,escapechar="] {
            assert!(!input(value).contains("emptylines="));
        }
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
    fn listing_numbers_take_only_explicit_valid_margins() {
        let input = |style: &str| {
            export(&format!(
                "code-block 1 listing\nlisting C first=4 {style}\n|int x;\n"
            ))
            .unwrap()
        };
        let plain = input("");
        assert!(!plain.contains("xleftmargin=") && !plain.contains("numbersep="));
        let sized = input("sep=5pt indent=2em");
        assert!(sized.contains("firstnumber=4,numbersep=5pt,xleftmargin=2em"));
        for raw in [
            "indent=2em,escapechar=$",
            "indent=NaNpt",
            "sep=-1pt",
            "indent=42cm",
            "sep=1e4pt",
        ] {
            assert_eq!(input(raw), plain);
        }
    }

    #[test]
    fn frame_and_shade_keep_typed_options() {
        let shown =
            export("code-block 1 listing\nlisting R frame=single shade=3 first=94\n|x <- 2\n")
                .unwrap();
        assert!(shown.contains(
            r"[language=R,frame=single,backgroundcolor=\color{black!3},numbers=left,firstnumber=94]"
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
    fn open_listing_frames_do_not_enable_arbitrary_options() {
        let render = |info: &str| {
            export(&format!(
                "code-block 1 listing\nlisting text {info} shade=5\n|x\n"
            ))
            .unwrap()
        };
        for frame in ["tlr", "blr", "lr", "lines", "topline", "bottomline"] {
            assert!(
                render(&format!("frame={frame}"))
                    .contains(&format!("frame={frame},backgroundcolor="))
            );
        }
        let shade = render("frame=tlr,escapechar=$");
        assert!(!shade.contains("frame=") && !shade.contains("escapechar"));
        assert!(shade.contains(r"backgroundcolor=\color{black!5}"));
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
