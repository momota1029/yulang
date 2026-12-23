use super::{Element, Tex, children, render};

pub(super) fn typeset(n: Element<'_>, items: &[Element<'_>]) -> Tex {
    if let Some(level @ ("1" | "2")) = n.attribute("scriptlevel") {
        let style = if level == "1" {
            "scriptstyle"
        } else {
            "scriptscriptstyle"
        };
        return Ok(format!(r"{{\{style} {}}}", fenced(items)?));
    }
    let prefix = match n.attribute("displaystyle") {
        Some("true") => "d",
        Some("false") => "t",
        _ => "",
    };
    match items {
        [frac] if frac.has_tag_name("mfrac") && frac.attribute("linethickness").is_none() => {
            return fraction(*frac, prefix, false);
        }
        [left, frac, right]
            if fence(*left) == "("
                && fence(*right) == ")"
                && frac.has_tag_name("mfrac")
                && frac.attribute("linethickness") == Some("0") =>
        {
            return fraction(*frac, prefix, true);
        }
        _ => (),
    }
    let value = fenced(items)?;
    Ok(match prefix {
        "d" => format!("{{\\displaystyle {value}}}"),
        "t" => format!("{{\\textstyle {value}}}"),
        _ => value,
    })
}

pub(super) fn fraction(n: Element<'_>, style: &str, choose: bool) -> Tex {
    let parts = children(n);
    let name = if choose {
        "binom"
    } else if n.attribute("linethickness") == Some("0") {
        "genfrac{}{}{0pt}{}"
    } else {
        "frac"
    };
    Ok(format!(
        "\\{style}{name}{{{}}}{{{}}}",
        render(parts[0])?,
        render(parts[1])?
    ))
}

// Spaces between MathML atoms terminate control words without introducing
// extra ordinary atoms (which would change binary and relation spacing).
pub(super) fn sequence(items: &[Element<'_>]) -> Tex {
    let mut out = String::new();
    for (i, &item) in items.iter().enumerate() {
        let value = render(item)?;
        let argument = i > 0 && items[i - 1].has_tag_name("mi") && item.has_tag_name("mrow");
        if !out.is_empty() && !(argument && value.starts_with('(')) {
            out.push(' ');
        }
        // A \left ... \right pair is Inner. At a function call this
        // inserts a thin space that was absent in f(x). Keep the original
        // scaling and the following scripts on the pair itself.
        if argument && value.starts_with(r"\left(") {
            out.push_str(r"\mathopen{}");
        }
        out.push_str(&value);
    }
    Ok(out)
}

fn fence(n: Element<'_>) -> &str {
    if n.has_tag_name("mo") && !n.has_attribute("form") && !n.has_attribute("minsize") {
        n.text().unwrap_or("")
    } else {
        ""
    }
}

// \left ... \right makes the entire expression unbreakable in inline
// math. Keep normal fence atoms for ordinary function calls and sets.
// Explicit sizes, fractions, vertical stacks and large operators still
// require scalable delimiters, including when nested in a subexpression.
// An ordinary accent on a variable does not require larger surrounding
// fences. The accent itself may stretch horizontally to fit its base.
fn ordinary_accent(n: Element<'_>) -> bool {
    n.has_tag_name("mover")
        && n.attribute("accent") == Some("true")
        && n.last_element_child().is_some_and(|a| {
            matches!(
                a.text(),
                Some("\u{302}" | "\u{303}" | "‾" | "¯" | "˙" | "¨")
            )
        })
}

fn needs_height(n: Element<'_>) -> bool {
    n.descendants()
        .filter(Element::is_element)
        .filter(|part| {
            !ordinary_accent(*part)
                && !(part.has_tag_name("mo")
                    && part.parent_element().is_some_and(|n| {
                        ordinary_accent(n) && n.last_element_child() == Some(*part)
                    }))
        })
        .any(|part| match part.tag_name().name() {
            "mtable" | "mroot" | "msqrt" | "mfrac" | "munder" | "mover" | "munderover"
            | "menclose" => true,
            "mo" => {
                part.has_attribute("minsize")
                    || part.attribute("stretchy") == Some("true")
                    || matches!(
                        part.text().unwrap_or(""),
                        "∫" | "∬"
                            | "∭"
                            | "∮"
                            | "∯"
                            | "∰"
                            | "∑"
                            | "∏"
                            | "∐"
                            | "⋀"
                            | "⋁"
                            | "⋂"
                            | "⋃"
                            | "⨀"
                            | "⨁"
                            | "⨂"
                            | "⨄"
                            | "⨆"
                    )
            }
            _ => false,
        })
}

fn fenced(items: &[Element<'_>]) -> Tex {
    if let [left, table] = items
        && fence(*left) == "{"
        && table.has_tag_name("mtable")
        && table.attribute("columnalign") == Some("left")
    {
        return matrix(*table, "cases", None);
    }
    let [left, middle @ .., right] = items else {
        return sequence(items);
    };
    let (l, r, env) = match (fence(*left), fence(*right)) {
        ("(", ")") => ("(", ")", "pmatrix"),
        ("[", "]") => ("[", "]", "bmatrix"),
        ("[", ")") => ("[", ")", ""),
        ("(", "]") => ("(", "]", ""),
        ("{", "}") => ("\\{", "\\}", "Bmatrix"),
        ("|", "|") => ("|", "|", "vmatrix"),
        ("‖", "‖") => ("\\Vert", "\\Vert", "Vmatrix"),
        ("⟨", "⟩") => ("\\langle", "\\rangle", ""),
        ("⌈", "⌉") => ("\\lceil", "\\rceil", ""),
        ("⌊", "⌋") => ("\\lfloor", "\\rfloor", ""),
        _ => return sequence(items),
    };
    if let [table] = middle
        && !env.is_empty()
        && table.has_tag_name("mtable")
        && !table.has_attribute("columnalign")
    {
        return matrix(*table, env, Some((l, r)));
    }
    let body = sequence(middle)?;
    if [*left, *right]
        .into_iter()
        .any(|n| n.attribute("stretchy") == Some("true"))
        || middle.iter().copied().any(needs_height)
    {
        return Ok(format!("\\left{l} {body} \\right{r}"));
    }
    let (l, r) = match l {
        "|" => (r"\lvert", r"\rvert"),
        "\\Vert" => (r"\lVert", r"\rVert"),
        _ => (l, r),
    };
    let gap = if l.ends_with(|c: char| c.is_ascii_alphabetic())
        && body.starts_with(|c: char| c.is_ascii_alphabetic())
    {
        " "
    } else {
        ""
    };
    Ok(format!("{l}{gap}{body}{r}"))
}

pub(super) fn matrix(n: Element<'_>, env: &str, fences: Option<(&str, &str)>) -> Tex {
    let mut rows = Vec::new();
    let mut width = None;
    for row in children(n) {
        if !row.has_tag_name("mtr") {
            return Err("expected matrix row in <mtable>".into());
        }
        let cells = children(row);
        if cells.is_empty() || *width.get_or_insert(cells.len()) != cells.len() {
            return Err("empty or unequal matrix row lengths".into());
        }
        let mut values = Vec::new();
        for cell in cells {
            if !cell.has_tag_name("mtd") {
                return Err("expected matrix cell in <mtr>".into());
            }
            // A leading '[' must not become a row-spacing argument to \\.
            values.push(format!("{{{}}}", sequence(&children(cell))?));
        }
        rows.push(values.join(" & "));
    }
    let width = width.ok_or("empty MathML matrix")?;
    let body = rows.join(" \\\\ ");
    if env == "cases" {
        if width > 2 {
            return Err("cases requires one or two columns".into());
        }
    } else if n.attribute("columnalign") == Some("center") {
        if width != 1 {
            return Err("gathered requires a single column".into());
        }
        return Ok(format!("\\begin{{gathered}}{body}\\end{{gathered}}"));
    } else if n.has_attribute("columnalign") {
        return Ok(format!(
            "\\begin{{array}}{{{}}}{body}\\end{{array}}",
            "l".repeat(width)
        ));
    }
    // The amsmath matrix environments default to ten columns. Use
    // explicit array columns beyond that without changing document state.
    if width > 10 {
        let array = format!(
            "\\begin{{array}}{{@{{}}{}@{{}}}}{body}\\end{{array}}",
            "c".repeat(width)
        );
        return Ok(match fences {
            Some((l, r)) => format!("\\left{l} {array} \\right{r}"),
            None => array,
        });
    }
    Ok(format!("\\begin{{{env}}}{body}\\end{{{env}}}"))
}
