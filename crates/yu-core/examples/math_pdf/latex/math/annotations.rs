use super::{Element, Tex, children, render};

pub(super) fn typeset(node: Element<'_>, parts: &[Element<'_>]) -> Tex {
    let base = parts[0];
    let note = parts[1];
    let tag = node.tag_name().name();
    if let Some(spec) = node.attribute("data-yu") {
        return stack_on(base, note, spec);
    }
    let under = tag == "munder";
    let attr = if under { "accentunder" } else { "accent" };
    if node.attribute(attr) == Some("true") {
        if !note.has_tag_name("mo") {
            return Err("expected an <mo> accent".into());
        }
        let name = match (under, note.text().unwrap_or("")) {
            (false, "\u{302}") if note.attribute("stretchy") == Some("true") => "widehat",
            (false, "\u{303}") if note.attribute("stretchy") == Some("true") => "widetilde",
            (false, "\u{304}") => "bar",
            (false, "\u{30c}") => "check",
            (false, "\u{301}") => "acute",
            (false, "\u{300}") => "grave",
            (false, "\u{307}") => "dot",
            (false, "\u{308}") => "ddot",
            (false, "\u{20db}") => "dddot",
            (false, "\u{20dc}") => "ddddot",
            (false, "\u{306}") => "breve",
            (false, "\u{30a}") => "mathring",
            (false, "\u{302}" | "^") => "hat",
            (false, "\u{303}" | "~") => "tilde",
            (false, "\u{20d7}") => "vec",
            (false, "‾") => "overline",
            (true, "_") => "underline",
            (false, "⏞") => "overbrace",
            (true, "⏟") => "underbrace",
            _ => return Err("unsupported MathML accent".into()),
        };
        return Ok(format!("\\{name}{{{}}}", render(base)?));
    }
    if node.attribute(attr) == Some("false") {
        if under && base.has_tag_name("mover") && base.attribute("accent") == Some("false") {
            let upper = children(base);
            if let Some(arrow) = arrow(upper[0]) {
                return Ok(format!(
                    "\\{arrow}[{{{}}}]{{{}}}",
                    render(note)?,
                    render(upper[1])?
                ));
            }
        } else if under && let Some(arrow) = arrow(base) {
            return Ok(format!("\\{arrow}[{{{}}}]{{}}", render(note)?));
        } else if !under && let Some(arrow) = arrow(base) {
            return Ok(format!("\\{arrow}{{{}}}", render(note)?));
        }
        if base.has_tag_name(tag)
            && base.attribute(attr) == Some("true")
            && children(base)[1].text() == Some(if under { "⏟" } else { "⏞" })
        {
            let sign = if under { '_' } else { '^' };
            return Ok(format!("{}{sign}{{{}}}", render(base)?, render(note)?));
        }
        let name = if under { "underset" } else { "overset" };
        return Ok(format!(
            "\\{name}{{{}}}{{{}}}",
            render(note)?,
            render(base)?
        ));
    }
    // A quoted math value contributes its own row. If that row contains
    // just one scripted nucleus the other script shares its base, as in
    // \newcommand{\pb}{\partial_b} followed by \pb^j. Keep an explicit
    // fence, a forced style, a sum or a repeated script grouped.
    if matches!(tag, "msub" | "msup")
        && base.has_tag_name("mrow")
        && base.attributes().len() == 0
        && let Some(inside) = base.first_element_child()
        && inside.next_sibling_element().is_none()
    {
        if tag == "msup" && inside.has_tag_name("msub") {
            let lower = children(inside);
            return scripts(lower[0], Some(lower[1]), Some(note));
        }
        if tag == "msub" && inside.has_tag_name("msup") {
            let upper = children(inside);
            return scripts(upper[0], Some(note), Some(upper[1]));
        }
    }
    // The front end nests upper-first scripts to preserve the lexical
    // evaluation order of holes. Rejoin the two scripts for TeX spacing.
    match tag {
        "msub" if base.has_tag_name("msup") => {
            let upper = children(base);
            scripts(upper[0], Some(note), Some(upper[1]))
        }
        "munder"
            if base.has_tag_name("mover")
                && !base.has_attribute("accent")
                && !base.has_attribute("data-yu") =>
        {
            let upper = children(base);
            scripts(upper[0], Some(note), Some(upper[1]))
        }
        "msub" | "munder" => scripts(base, Some(note), None),
        "msup" | "mover" => scripts(base, None, Some(note)),
        _ => scripts(base, Some(note), Some(parts[2])),
    }
}

fn arrow(n: Element<'_>) -> Option<&'static str> {
    if n.has_tag_name("mo") && n.attribute("stretchy") == Some("true") {
        match n.text()? {
            "→" => return Some("xrightarrow"),
            "←" => return Some("xleftarrow"),
            "↦" => return Some("xmapsto"),
            _ => (),
        }
    }
    None
}

// Braces around an operator with scripts would turn it into an ordinary
// atom. A quoted math value can add one transparent row around it.
fn operator_row(base: Element<'_>) -> bool {
    if !base.has_tag_name("mrow") {
        return false;
    }
    if base.attributes().len() != 0 {
        return base.attribute("class") == Some("bin");
    }
    base.first_element_child().is_some_and(|op| {
        op.next_sibling_element().is_none()
            && (op.has_tag_name("mo")
                && op.attribute("form") == Some("prefix")
                && op.attribute("movablelimits") == Some("false")
                || op.has_tag_name("mrow") && op.attribute("class") == Some("bin"))
    })
}

fn scripts(base: Element<'_>, sub: Option<Element<'_>>, sup: Option<Element<'_>>) -> Tex {
    let mut value = render(base)?;
    // A stand-alone affiliation marker starts a fresh math list. Elsewhere
    // an empty nucleus is significant: x{}^2 is different from x^2.
    if base.has_tag_name("mtext") && value == r"\text{}" {
        let alone = base.parent_element().is_some_and(|script| {
            script
                .parent_element()
                .is_some_and(|p| p.has_tag_name("formula"))
                && script.prev_sibling_element().is_none()
                && script.next_sibling_element().is_none()
        });
        value = if alone { String::new() } else { "{}".into() };
    }
    if matches!(
        base.tag_name().name(),
        "mrow" | "msup" | "msub" | "msubsup" | "mover" | "munder" | "munderover"
    ) && !super::row::plain_fences(base)
        && !operator_row(base)
    {
        value = format!("{{{value}}}");
    }
    for (sign, part) in [('_', sub), ('^', sup)] {
        if let Some(n) = part {
            value.push_str(&format!("{sign}{{{}}}", render(n)?));
        }
    }
    Ok(value)
}

// Only the six typed fields emitted by std::mark::ams::math::stackon
// reach the TeX writer. Both operands go through normal math lowering.
fn stack_on(base: Element<'_>, note: Element<'_>, spec: &str) -> Tex {
    let bad = "invalid overscript";
    let mut fields = spec.split_ascii_whitespace();
    let mut next = || fields.next().ok_or(bad)?.parse::<u16>().map_err(|_| bad);
    let (gap, lap, colored, r, g, b) = (next()?, next()?, next()?, next()?, next()?, next()?);
    if fields.next().is_some() || gap > 4000 || lap > 1 || colored > 1 || r.max(g).max(b) > 255 {
        return Err(bad.into());
    }
    let gap = f64::from(gap) / 1000.;
    let color = if colored == 1 {
        format!(r"\color[RGB]{{{r},{g},{b}}}")
    } else {
        String::new()
    };
    let mut line = format!(r"{color}$\scriptstyle {}$", render(note)?);
    if lap == 1 {
        line = format!(r"\makebox[0pt]{{{line}}}");
    }
    let base = render(base)?;
    Ok(format!(
        r"\stackon[{gap}em]{{$\textstyle {base}$}}{{{line}}}"
    ))
}
