use super::{Element, Tex, children, render};

// Recover an amsmath command only from the complete shape emitted by
// modulus(). A normal literal 'mod' or a manually spaced row stays intact.
fn modulus<'a>(items: &[Element<'a>]) -> Option<(&'static str, Element<'a>)> {
    let (first, tail) = items.split_first()?;
    if !first.has_tag_name("mspace") {
        return None;
    }
    let fence = |n: Element<'_>, c: &str| {
        n.has_tag_name("mo") && n.attribute("stretchy") == Some("false") && n.text() == Some(c)
    };
    let group;
    let (parens, tail) = match (first.attribute("width"), tail) {
        (Some("0.444444em"), [row]) if row.has_tag_name("mrow") && row.attributes().len() == 0 => {
            group = children(*row);
            match group.as_slice() {
                [l, body @ .., r] if fence(*l, "(") && fence(*r, ")") => (true, body),
                _ => return None,
            }
        }
        (Some("0.666667em"), body) => (false, body),
        _ => return None,
    };
    let (command, arg) = match tail {
        [n] if parens => ("pod", n),
        [name, gap, n]
            if name.has_tag_name("mtext")
                && name.attributes().len() == 0
                && name.text() == Some("mod")
                && gap.has_tag_name("mspace")
                && gap.attribute("width") == Some("0.333333em") =>
        {
            (if parens { "pmod" } else { "mod" }, n)
        }
        _ => return None,
    };
    arg.has_tag_name("mrow").then_some((command, *arg))
}

pub(super) fn typeset(n: Element<'_>, items: &[Element<'_>]) -> Tex {
    // Explicit groups turn a relation into an ordinary nucleus, e.g.
    // x{:}T or a quotient X/{\sim_i}. Keep the group only where a
    // sibling can see its spacing. A script's own row is not a group.
    if let [atom] = items
        && n.has_tag_name("mrow")
        && n.attributes().len() == 0
        && n.parent_element().is_some_and(|p| p.has_tag_name("mrow"))
        && (n.prev_sibling_element().is_some() || n.next_sibling_element().is_some())
    {
        if atom.has_tag_name("mo")
            && atom.text() == Some(":")
            && atom.attribute("form") == Some("infix")
        {
            return Ok("{:}".into());
        }
        let mut base = *atom;
        while matches!(base.tag_name().name(), "msub" | "msup" | "msubsup") {
            let Some(child) = base.first_element_child() else {
                break;
            };
            base = child;
        }
        if base.has_tag_name("mo") && base.text() == Some("∼") {
            return Ok(format!("{{{}}}", render(*atom)?));
        }
    }
    if n.attributes().len() == 0
        && let Some((command, arg)) = modulus(items)
    {
        return Ok(format!(r"\{command}{{{}}}", render(arg)?));
    }
    if items.len() > 1
        && alphabet_group(n)
        && let Some(word) = super::symbols::alphabet(items)
    {
        return Ok(word);
    }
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
        [left, frac, right]
            if fence(*left) == "["
                && fence(*right) == "]"
                && frac.has_tag_name("mfrac")
                && frac.attribute("linethickness") == Some("0") =>
        {
            let args = children(*frac);
            let style = match prefix {
                "d" => "0",
                "t" => "1",
                _ => "",
            };
            return Ok(format!(
                r"\genfrac{{[}}{{]}}{{0pt}}{{{style}}}{{{}}}{{{}}}",
                render(args[0])?,
                render(args[1])?,
            ));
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

// A formula, fraction operand or fenced expression already supplies a
// row of its own. Keep separate variables in those rows separate. A
// scripted nucleus, on the other hand, is the atom before the script.
fn alphabet_group(n: Element<'_>) -> bool {
    if !n.has_tag_name("mrow") || n.attributes().len() != 0 {
        return false;
    }
    let Some(parent) = n.parent_element() else {
        return false;
    };
    match parent.tag_name().name() {
        "mrow" => !matches!((n.prev_sibling_element(), n.next_sibling_element()),
            (Some(left), Some(right)) if delimiters(left, right).is_some()),
        "msub" | "msup" | "msubsup" => n.prev_sibling_element().is_none(),
        _ => false,
    }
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
        let argument = i > 0
            && item.has_tag_name("mrow")
            && matches!(
                items[i - 1].tag_name().name(),
                "mi" | "msub" | "msup" | "msubsup"
            );
        // Punctuation already terminates a TeX control word. Preserve
        // its atom class, but write f(x, y) and 1.25 as ordinary source.
        let punctuation = item.has_tag_name("mo") && matches!(value.as_str(), "," | ";" | ".");
        let digits = i > 0
            && item.has_tag_name("mn")
            && (items[i - 1].has_tag_name("mn")
                || i >= 2 && fence(items[i - 1]) == "." && items[i - 2].has_tag_name("mn"));
        if !out.is_empty()
            && !out.ends_with(' ')
            && !punctuation
            && !digits
            && !(argument && value.starts_with('('))
        {
            out.push(' ');
        }
        // A \left ... \right pair is Inner. At a function call this
        // inserts a thin space that was absent in f(x). Keep the original
        // scaling and the following scripts on the pair itself.
        if argument && value.starts_with(r"\left(") && !item.children().any(explicit_fence) {
            out.push_str(r"\mathopen{}");
        }
        out.push_str(&value);
    }
    Ok(out)
}

fn fence(n: Element<'_>) -> &str {
    if n.has_tag_name("mo")
        && !n.has_attribute("form")
        && !n.has_attribute("minsize")
        && n.attribute("fence") != Some("false")
    {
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
// An overline adds rule thickness and clearance above the whole box.
fn ordinary_accent(n: Element<'_>) -> bool {
    n.has_tag_name("mover")
        && n.attribute("accent") == Some("true")
        && n.last_element_child().is_some_and(|a| {
            matches!(
                a.text(),
                Some(
                    "\u{302}"
                        | "\u{303}"
                        | "\u{304}"
                        | "\u{20d7}"
                        | "¯"
                        | "˙"
                        | "¨"
                        | "\u{30c}"
                        | "\u{301}"
                        | "\u{300}"
                        | "\u{307}"
                        | "\u{308}"
                        | "\u{20db}"
                        | "\u{20dc}"
                        | "\u{306}"
                        | "\u{30a}"
                )
            )
        })
}

fn needs_height(items: &[Element<'_>]) -> bool {
    let mut powers = 0;
    let mut compound = false;
    items
        .iter()
        .flat_map(|n| n.descendants())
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
            // The TeX importer already wraps ordinary marks in fixed()
            // around iterated powers and products with compound powers.
            // Their unmarked counterparts must retain the scalable pair.
            // A single f(x^2) or a sum of squares stays a short call.
            "msup" | "msubsup" => {
                // A prime is punctuation on the base, not a second
                // power. In M(Gamma_0^{...}(K')) it must not promote
                // the outer parentheses to \left ... \right.
                if part.last_element_child().is_some_and(|s| {
                    s.has_tag_name("mo") && matches!(s.text(), Some("′" | "″" | "'"))
                }) {
                    return false;
                }
                powers += 1;
                compound |= part.last_element_child().is_some_and(|n| {
                    n.has_tag_name("msup")
                        || n.has_tag_name("msubsup")
                        || n.has_tag_name("mrow")
                            && n.children().filter(Element::is_element).nth(1).is_some()
                });
                compound && powers > 1
            }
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

fn delimiters(
    left: Element<'_>,
    right: Element<'_>,
) -> Option<(&'static str, &'static str, &'static str)> {
    Some(match (fence(left), fence(right)) {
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
        _ => return None,
    })
}

// A closing delimiter is an ordinary script nucleus. Grouping the
// complete norm or interval would raise scripts above all its contents.
// A subformula with no such delimiter still needs its braces.
fn fixed(left: Element<'_>, right: Element<'_>) -> bool {
    [left, right]
        .iter()
        .all(|n| n.attribute("stretchy") == Some("false"))
}

fn evaluation_bar(body: Element<'_>, right: Element<'_>) -> bool {
    body.has_tag_name("mrow") && fence(right) == "|" && right.attribute("stretchy") == Some("true")
}

fn scalable_norm(left: Element<'_>, right: Element<'_>) -> bool {
    [left, right]
        .iter()
        .all(|&n| fence(n) == "‖" && n.attribute("stretchy") == Some("true"))
}

fn explicit_fence(n: Element<'_>) -> bool {
    n.has_tag_name("mo")
        && n.attribute("fence") == Some("true")
        && n.attribute("stretchy") == Some("true")
}

pub(super) fn validate_divider(n: Element<'_>) -> Result<(), String> {
    if let Some(row) = n.parent_element().filter(|row| row.has_tag_name("mrow"))
        && let (Some(l), Some(r)) = (row.first_element_child(), row.last_element_child())
        && explicit_fence(l)
        && explicit_fence(r)
        && delimiters(l, r).is_some()
    {
        if n == l || n == r {
            if n.attributes().len() == 2 {
                return Ok(());
            }
        } else if n.text() == Some("|")
            && n.attributes().len() == 4
            && n.attribute("separator") == Some("true")
            && n.attribute("stretchy") == Some("true")
            && n.attribute("lspace") == Some("0em")
            && n.attribute("rspace") == Some("0em")
        {
            return Ok(());
        }
    }
    Err("invalid MathML delimiter group".into())
}

pub(super) fn plain_fences(base: Element<'_>) -> bool {
    // mathtools supplies a mathopen and a mathclose. Wrapping the pair
    // before adding a script would insert a thin space after e.g. \sin.
    if base.attribute("class") == Some("paired") {
        return true;
    }
    if !base.has_tag_name("mrow") || base.attributes().len() != 0 {
        return false;
    }
    let items = children(base);
    match items.as_slice() {
        [child] => plain_fences(*child),
        [body, right] if evaluation_bar(*body, *right) => true,
        [left, middle @ .., right] => {
            // An explicit \left ... \right pair already forms its own
            // nucleus. Extra braces would change Inner to Ord.
            scalable_norm(*left, *right)
                || delimiters(*left, *right).is_some()
                    && (explicit_fence(*left) && explicit_fence(*right)
                        || fixed(*left, *right)
                        || !needs_height(middle))
        }
        _ => false,
    }
}

// Literal bars may be siblings in a flat row. In |x| ≤ √n |y| the root
// belongs to neither pair. Treating the outermost bars as a single fence
// would stretch them and prevent TeX from breaking at the relation.
fn separate_bars(items: &[Element<'_>], bar: &str) -> Option<Vec<(usize, usize)>> {
    // In a flat row the script belongs to the closing bar, as in
    // ‖S‖_p = √p ‖T‖. Look through that script only, never into a
    // grouped expression or its index. Keep the whole node for output.
    let mut bars = items.iter().enumerate().filter_map(|(i, &item)| {
        let scripted = matches!(item.tag_name().name(), "msub" | "msup" | "msubsup");
        let base = if scripted {
            item.first_element_child()?
        } else {
            item
        };
        (fence(base) == bar && !base.has_attribute("stretchy")).then_some((i, scripted))
    });
    if bars.next()? != (0, false) {
        return None;
    }
    let mut start = 0;
    let mut parts = Vec::new();
    loop {
        let (end, _) = bars.next()?;
        if end <= start + 1 {
            return None;
        }
        if end + 1 == items.len() {
            if parts.is_empty() {
                return None;
            }
            parts.push((start, end));
            return Some(parts);
        }
        let (next, false) = bars.next()? else {
            return None;
        };
        // A bar inside a set or nested absolute value need not close
        // the surrounding pair. Only split at unambiguous separators.
        if next > end + 1
            && !matches!(
                fence(items[end + 1]),
                "=" | "≤" | "≥" | "<" | ">" | "≠" | "≈" | "+" | "−" | "-" | "·" | "×" | ","
            )
        {
            return None;
        }
        parts.push((start, end));
        start = next;
    }
}

// A literal bar has class Ord in TeX. Keep the thin space before a
// named operator, just like bar_before_operator in direct PDF layout.
fn starts_with_operator(items: &[Element<'_>]) -> bool {
    let Some(&first) = items.first() else {
        return false;
    };
    let mut base = first;
    while matches!(base.tag_name().name(), "msub" | "msup" | "msubsup") {
        let Some(child) = base.first_element_child() else {
            return false;
        };
        base = child;
    }
    base.has_tag_name("mo") && base.attribute("form") == Some("prefix")
}

fn fenced(items: &[Element<'_>]) -> Tex {
    if let [body, right] = items
        && evaluation_bar(*body, *right)
    {
        return Ok(format!(r"\left.{}\right|", render(*body)?));
    }
    if let [table, right] = items
        && table.has_tag_name("mtable")
        && matches!(table.attribute("columnalign"), Some("right left" | "left"))
        && fence(*right) == "}"
        && right.attribute("stretchy") != Some("false")
    {
        let content = matrix(*table, "matrix", None)?;
        return Ok(format!(r"\left.{content}\right\}}"));
    }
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
    let Some((l, r, env)) = delimiters(*left, *right) else {
        return sequence(items);
    };
    if explicit_fence(*left) && explicit_fence(*right) {
        if let [body] = middle
            && body.has_tag_name("mrow")
        {
            match (l, r) {
                ("(", ")") | ("|", "|") | (r"\{", r"\}") => {
                    return Ok(format!(r"\left{l}{}\right{r}", render(*body)?));
                }
                ("[", "]") => return Ok(format!(r"\left[ {} \right]", render(*body)?)),
                _ => (),
            }
        }
        // Only emit \middle inside its own \left...\right group.
        // Nested rows own any further separators and their scripts.
        let mut parts = Vec::new();
        for (i, &item) in middle.iter().enumerate() {
            if i % 2 == 0 && item.has_tag_name("mrow") {
                parts.push(render(item)?);
            } else if i % 2 != 1
                || fence(item) != "|"
                || item.attribute("separator") != Some("true")
                || item.attribute("stretchy") != Some("true")
            {
                return Err("invalid middle delimiter".into());
            }
        }
        if parts.len() < 2 || middle.len() % 2 == 0 {
            return Err("missing middle operand".into());
        }
        let (l, r) = if l == r"\Vert" {
            (r"\|", r"\|")
        } else {
            (l, r)
        };
        let body = parts.join(r" \middle| ");
        return Ok(format!(r"\left{l} {body} \right{r}"));
    }
    if scalable_norm(*left, *right) {
        return Ok(format!(r"\left\|{}\right\|", sequence(middle)?));
    }
    if matches!(fence(*left), "|" | "‖")
        && let Some(parts) = separate_bars(items, fence(*left))
    {
        let mut out = Vec::new();
        let mut cursor = 0;
        for (start, end) in parts {
            if start > cursor {
                out.push(sequence(&items[cursor..start])?);
            }
            out.push(fenced(&items[start..=end])?);
            cursor = end + 1;
        }
        return Ok(out.join(" "));
    }
    if let [table] = middle
        && !env.is_empty()
        && table.has_tag_name("mtable")
        && !table.has_attribute("columnalign")
        && !table.has_attribute("data-array")
        && !table.has_attribute("data-smallmatrix")
    {
        return matrix(*table, env, Some((l, r)));
    }
    let body = sequence(middle)?;
    if [*left, *right]
        .into_iter()
        .any(|n| n.attribute("stretchy") == Some("true"))
        || !fixed(*left, *right) && needs_height(middle)
    {
        return Ok(format!("\\left{l} {body} \\right{r}"));
    }
    let (l, r) = match l {
        "|" | "\\Vert"
            if !left.has_attribute("stretchy")
                && !right.has_attribute("stretchy")
                && starts_with_operator(middle) =>
        {
            (l, r)
        }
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

pub(super) fn paired_matrix(items: &[Element<'_>]) -> Tex {
    if let [row] = items
        && row.has_tag_name("mrow")
        && row.attributes().len() == 0
        && let [left, table, right] = children(*row).as_slice()
        && explicit_fence(*left)
        && explicit_fence(*right)
        && let Some((_, _, env)) = delimiters(*left, *right)
        && !env.is_empty()
        && table.has_tag_name("mtable")
        && table.attribute("data-smallmatrix") == Some("true")
    {
        return matrix(*table, env, None);
    }
    Err("invalid paired small matrix".into())
}

pub(super) fn matrix(n: Element<'_>, env: &str, fences: Option<(&str, &str)>) -> Tex {
    let split = n.has_attribute("data-ams-split");
    if split && n.document().root_element().attribute("display") != Some("block") {
        return Err("split requires a displayed equation".into());
    }
    let mut rows = Vec::new();
    let mut gaps = Vec::new();
    let mut width = None;
    for row in children(n) {
        if !row.has_tag_name("mtr") {
            return Err("expected matrix row in <mtable>".into());
        }
        let gap = row
            .attribute("data-rowgap")
            .map(|value| {
                super::super::super::scene::array::row_gap(value)
                    .filter(|_| n.has_attribute("columnalign") && !n.has_attribute("scriptlevel"))
                    .ok_or("invalid row gap")
            })
            .transpose()?;
        gaps.push(gap);
        let cells = children(row);
        let mut columns = 0;
        let mut values = Vec::new();
        for cell in cells {
            if !cell.has_tag_name("mtd") {
                return Err("expected matrix cell in <mtr>".into());
            }
            // A leading '[' must not become a row-spacing argument to \\.
            let content = children(cell);
            let text = if content.is_empty() && n.has_attribute("data-array") {
                String::new()
            } else {
                sequence(&content)?
            };
            if n.attribute("columnalign") == Some("right left") {
                if (text.is_empty() && columns != 0 && !split) || cell.has_attribute("columnspan") {
                    return Err("invalid aligned cell".into());
                }
                // The relation in the right cell needs to retain its class.
                // Empty braces guard only an optional argument after \\.
                columns += 1;
                values.push(if text.starts_with('[') {
                    format!("{{}}{text}")
                } else {
                    text
                });
            } else if let Some(count) = cell.attribute("columnspan") {
                let span = yu_syntax::yumark_array::span(count)
                    .filter(|_| n.has_attribute("data-array") && !text.is_empty())
                    .ok_or("invalid spanning cell")?;
                columns += span;
                values.push(format!(r"\multicolumn{{{span}}}{{c}}{{{text}}}"));
            } else {
                columns += 1;
                values.push(format!("{{{text}}}"));
            }
        }
        if columns == 0 || *width.get_or_insert(columns) != columns {
            return Err("empty or unequal matrix row lengths".into());
        }
        rows.push(if split && values.len() == 2 && values[1].is_empty() {
            if values[0].is_empty() {
                return Err("empty split row".into());
            }
            values.remove(0)
        } else if values[0].is_empty() && values.len() == 2 {
            format!("& {}", values[1])
        } else {
            values.join(" & ")
        });
    }
    let width = width.ok_or("empty MathML matrix")?;
    if gaps.last().is_some_and(Option::is_some) {
        return Err("missing row after row gap".into());
    }
    if let Some(spec) = n.attribute("data-array") {
        let geometry = super::super::super::scene::array::Array::read(spec)
            .filter(|g| g.columns == width && g.edges.len() == rows.len() + 1 && env == "matrix")
            .ok_or("invalid array dimensions")?;
        let spec = geometry.spec.replace('@', "@{}");
        let mut tex = format!("\\begin{{array}}{{{spec}}}\n");
        if geometry.edges[0].1 {
            tex.push_str("\\hline\n");
        }
        for (i, row) in rows.iter().enumerate() {
            tex.push_str(row);
            let (gap, rule) = geometry.edges[i + 1];
            if i + 1 < rows.len() || gap.value != 0 || rule {
                tex.push_str(r" \\");
                if gap.value != 0 {
                    tex.push_str(&format!("[{}]", gap.length(true)));
                }
            }
            if rule {
                tex.push_str(r" \hline");
            }
            tex.push('\n');
        }
        tex.push_str(r"\end{array}");
        return Ok(tex);
    }
    if n.attribute("scriptlevel") == Some("1") {
        let body = rows.join(" \\\\ ");
        if width != 1 || env == "cases" {
            return Err("substack requires a single column".into());
        }
        return match n.attribute("columnalign") {
            Some("center") => Ok(format!(r"\substack{{{body}}}")),
            Some("left") => Ok(format!(r"\begin{{subarray}}{{l}}{body}\end{{subarray}}")),
            _ => Err("invalid script alignment".into()),
        };
    }
    // Inside a display, keep the rows of each nested matrix or
    // cases environment on separate source lines. The document writer
    // applies the outer margin later. Keep prose and subscripts compact.
    let block = rows.len() > 1 && n.document().root_element().attribute("display") == Some("block");
    let mut body = String::new();
    for (i, row) in rows.iter().enumerate() {
        if i != 0 {
            body.push_str(r" \\");
            if let Some(gap) = gaps[i - 1] {
                body.push_str(&format!("[{}]", gap.length(true)));
            }
        }
        if block {
            body.push('\n');
        } else if i != 0 {
            body.push(' ');
        }
        body.push_str(row);
    }
    if block {
        body.push('\n');
    }
    if n.attribute("columnalign") == Some("right left") {
        if env != "matrix" || width != 2 {
            return Err("aligned requires two cells per row".into());
        }
        let name = if split { "split" } else { "aligned" };
        return Ok(format!(r"\begin{{{name}}}{body}\end{{{name}}}"));
    } else if env == "cases" {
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
    if n.has_attribute("data-smallmatrix") {
        let prefix = env
            .strip_suffix("matrix")
            .ok_or("invalid small matrix environment")?;
        return Ok(format!(
            r"\begin{{{prefix}smallmatrix}}{body}\end{{{prefix}smallmatrix}}"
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
