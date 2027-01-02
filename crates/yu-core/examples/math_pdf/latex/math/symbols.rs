use super::{Element, Tex, human_text};

pub(super) fn token(n: Element<'_>, text: &str) -> Tex {
    if text.is_empty() {
        return Err("empty MathML token".into());
    }
    if n.has_tag_name("mi") && text == "⊥" {
        return Ok(r"\bot".into());
    }
    if n.has_tag_name("mo") && n.has_attribute("lspace") && text != ":" {
        return Ok(match text {
            "mod" => r"\bmod",
            "⟺" => r"\iff",
            "⟹" => r"\implies",
            "⟸" => r"\impliedby",
            _ => return Err("unexpected operator with explicit spacing".into()),
        }
        .into());
    }
    if n.has_tag_name("mo") && text == ":" {
        if n.attribute("form") == Some("infix") {
            return Ok(":".into());
        }
        if n.has_attribute("lspace") {
            return Ok(r"\colon".into());
        }
        // Unmarked colons from other document classes keep their
        // contextual spacing.
        // In a set comprehension TeX's plain colon has relation spacing.
        // fixed(...) adds a single mrow inside the paired delimiters.
        let braced = |row: Element<'_>| {
            row.has_tag_name("mrow")
                && row
                    .first_element_child()
                    .is_some_and(|v| v.has_tag_name("mo") && v.text() == Some("{"))
                && row
                    .last_element_child()
                    .is_some_and(|v| v.has_tag_name("mo") && v.text() == Some("}"))
        };
        if n.parent_element().is_some_and(|row| {
            braced(row) || row.has_tag_name("mrow") && row.parent_element().is_some_and(braced)
        }) {
            return Ok(":".into());
        }
        // \colon has explicit skips even in a subscript. Leave index
        // ranges like U_{1:k} to TeX's compact script spacing.
        for child in n.ancestors() {
            if let Some(level) = child.attribute("scriptlevel") {
                return Ok(if level == "0" { r"\colon" } else { ":" }.into());
            }
            if child.parent_element().is_some_and(|p| {
                matches!(
                    p.tag_name().name(),
                    "msub" | "msup" | "msubsup" | "munder" | "mover" | "munderover" | "mroot"
                ) && child.prev_sibling_element().is_some()
            }) {
                return Ok(":".into());
            }
        }
        return Ok(r"\colon".into());
    }
    if n.attribute("form") == Some("prefix") {
        if text == "∫" && n.attribute("movablelimits") == Some("true") {
            return Ok(r"\intop".into());
        }
        let star = if n.attribute("movablelimits") == Some("true") {
            "*"
        } else {
            ""
        };
        if star == "*" && matches!(text, "lim inf" | "lim sup" | "inj lim" | "proj lim") {
            return Ok(format!("\\{}", text.replace(' ', "")));
        }
        if text.contains(' ')
            && text
                .split(' ')
                .all(|s| !s.is_empty() && s.bytes().all(|b| b.is_ascii_alphabetic()))
        {
            let name = text.replace(' ', r"\,");
            return Ok(format!(r"\operatorname{star}{{{name}}}"));
        }
        if text.bytes().all(|b| b.is_ascii_alphabetic()) {
            let standard = if star.is_empty() {
                matches!(
                    text,
                    "sin"
                        | "cos"
                        | "tan"
                        | "arcsin"
                        | "arccos"
                        | "arctan"
                        | "sinh"
                        | "cosh"
                        | "tanh"
                        | "cot"
                        | "coth"
                        | "csc"
                        | "sec"
                        | "exp"
                        | "log"
                        | "ln"
                        | "lg"
                        | "arg"
                        | "deg"
                        | "dim"
                        | "hom"
                        | "ker"
                )
            } else {
                matches!(
                    text,
                    "lim" | "min" | "max" | "sup" | "inf" | "det" | "gcd" | "Pr"
                )
            };
            return Ok(if standard {
                format!("\\{text}")
            } else {
                format!("\\operatorname{star}{{{text}}}")
            });
        }
        return Ok(format!(
            "\\operatorname{star}{{\\text{{{}}}}}",
            human_text(text)?
        ));
    }
    if n.has_tag_name("mn") {
        return if text.chars().all(|c| c.is_ascii_digit() || c == '.') {
            Ok(text.into())
        } else {
            Err("unsupported MathML number".into())
        };
    }
    if n.has_tag_name("mi") && text.len() > 1 && text.bytes().all(|c| c.is_ascii_alphabetic()) {
        return Ok(match text {
            "sin" | "cos" | "tan" | "log" | "exp" | "lim" | "min" | "max" => format!("\\{text}"),
            _ => format!("\\mathrm{{{text}}}"),
        });
    }
    let mut chars = text.chars();
    let first = chars.next().unwrap();
    if n.has_tag_name("mo") && matches!(first, '⟵'..='⟺') && chars.as_str() == "\u{338}" {
        return Ok(format!(r"\not{}", symbol(first)?));
    }
    if chars.next().is_some() {
        return Err("expected one MathML symbol".into());
    }
    if n.has_tag_name("mi")
        && (matches!(first, '𝖠'..='𝗓' | '𝟢'..='𝟫') || n.attribute("class") == Some("normal"))
        && in_sans(n)
    {
        // The outer row emits one \mathsf command. Bare letters left
        // by normal(x) must still opt out of that family in TeX.
        if let Some(("mathsf", base)) = yu_core::typeset::alphabet::unstyled(first) {
            return Ok(base.to_string());
        }
        if n.attribute("class") == Some("normal") && first.is_ascii_alphanumeric() {
            return Ok(format!(r"\mathnormal{{{first}}}"));
        }
    }
    symbol(first)
}

fn in_sans(n: Element<'_>) -> bool {
    n.ancestors()
        .any(|p| p.has_tag_name("mrow") && p.attribute("class") == Some("sans"))
}

// A multi-letter alphabet call has its own row of single-character
// identifiers. A Greek command, separator or change of face ends the
// match. Never combine neighbouring TeX commands after rendering.
pub(super) fn alphabet(items: &[Element<'_>]) -> Option<String> {
    fn letter(n: Element<'_>) -> Option<(&'static str, char)> {
        if !n.has_tag_name("mi") {
            return None;
        }
        let mut chars = n.text()?.chars();
        let c = chars.next()?;
        if chars.next().is_some() {
            return None;
        }
        if n.attribute("mathvariant") == Some("script") {
            return c.is_ascii_uppercase().then_some(("mathscr", c));
        }
        if c.is_ascii() {
            return (n.attribute("class") == Some("normal")
                && c.is_ascii_alphanumeric()
                && in_sans(n))
            .then_some(("mathnormal", c));
        }
        let (family, base) = yu_core::typeset::alphabet::unstyled(c)?;
        base.is_ascii_alphanumeric().then_some((family, base))
    }

    let (first, rest) = items.split_first()?;
    let (name, c) = letter(*first)?;
    let mut value = c.to_string();
    for &item in rest {
        let (other, c) = letter(item)?;
        if name != other {
            return None;
        }
        value.push(c);
    }
    if name == "mathsf" && in_sans(*first) {
        Some(value)
    } else {
        Some(format!("\\{name}{{{value}}}"))
    }
}

pub(super) fn symbol(c: char) -> Tex {
    if c.is_ascii_alphanumeric() || "+-=()[].,;:!?/<>|*".contains(c) {
        return Ok(c.to_string());
    }
    if let Some(i) = "𝛼𝛽𝛾𝛿𝜀𝜁𝜂𝜃𝜄𝜅𝜆𝜇𝜈𝜉𝜊𝜋𝜌𝜍𝜎𝜏𝜐𝜑𝜒𝜓𝜔𝜕𝜖𝜗𝜙𝜚𝜛"
        .chars()
        .position(|ch| ch == c)
    {
        if c == '𝜊' {
            return Ok("o".into());
        }
        return symbol("αβγδεζηθικλμνξοπρςστυφχψω∂ϵϑϕϱϖ".chars().nth(i).unwrap());
    }
    if let Some((style, plain)) = yu_core::typeset::alphabet::unstyled(c) {
        return Ok(format!("\\{style}{{{}}}", symbol(plain)?));
    }
    let name = match c {
        '⋐' => "Subset",
        '⋑' => "Supset",
        '⊊' => "subsetneq",
        '⊋' => "supsetneq",
        '∐' => "coprod",
        '⊄' => r"not\subset",
        '⊅' => r"not\supset",
        '⊈' => "nsubseteq",
        '⊉' => "nsupseteq",
        '⩽' => "leqslant",
        '⩾' => "geqslant",
        '≲' => "lesssim",
        '≳' => "gtrsim",
        '≰' => "nleq",
        '≇' => "ncong",
        '≁' => "nsim",
        '≄' => r"not\simeq",
        '≉' => r"not\approx",
        '≮' => "nless",
        '≯' => "ngtr",
        '⋠' => "npreceq",
        '⋡' => "nsucceq",
        '⊀' => "nprec",
        '⊁' => "nsucc",
        '⟷' => "longleftrightarrow",
        '≱' => "ngeq",
        '♯' => "sharp",
        '♭' => "flat",
        '♮' => "natural",
        '⊠' => "boxtimes",
        '⊞' => "boxplus",
        '⊟' => "boxminus",
        '⊡' => "boxdot",
        '≢' => r"not\equiv",
        '≶' => "lessgtr",
        '≷' => "gtrless",
        '⋆' => "star",
        '≪' => "ll",
        '≫' => "gg",
        '≍' => "asymp",
        '≒' => "fallingdotseq",
        '∋' => "ni",
        '⊔' => "sqcup",
        '⊓' => "sqcap",
        '⨆' => "bigsqcup",
        '⊑' => "sqsubseteq",
        '⊒' => "sqsupseteq",
        '⇝' => "rightsquigarrow",
        '⇜' => r"mathrel{\reflectbox{$\rightsquigarrow$}}",
        '⇓' => "Downarrow",
        '⇑' => "Uparrow",
        '⇕' => "Updownarrow",
        '↕' => "updownarrow",
        '↛' => "nrightarrow",
        '§' => "S",
        '⌞' => "llcorner",
        '⌟' => "lrcorner",
        '⌜' => "ulcorner",
        '⌝' => "urcorner",
        '⊳' => "rhd",
        '⊲' => "lhd",
        '⊵' => "unrhd",
        '⊴' => "unlhd",
        '⇀' => "rightharpoonup",
        '⇁' => "rightharpoondown",
        '↼' => "leftharpoonup",
        '↽' => "leftharpoondown",
        '⇌' => "rightleftharpoons",
        '⇆' => "leftrightarrows",
        '⇄' => "rightleftarrows",
        '⇇' => "leftleftarrows",
        '⇉' => "rightrightarrows",
        '⇍' => "nLeftarrow",
        '⇏' => "nRightarrow",
        '⇎' => "nLeftrightarrow",
        '↪' => "hookrightarrow",
        '↩' => "hookleftarrow",
        '↠' => "twoheadrightarrow",
        '↞' => "twoheadleftarrow",
        '↗' => "nearrow",
        '↘' => "searrow",
        '↖' => "nwarrow",
        '↙' => "swarrow",
        '⨁' => "bigoplus",
        '⨂' => "bigotimes",
        '⨀' => "bigodot",
        '⋁' => "bigvee",
        '⋀' => "bigwedge",
        '⨄' => "biguplus",
        '⊎' => "uplus",
        '⊖' => "ominus",
        '⊘' => "oslash",
        '•' => "bullet",
        '≀' => "wr",
        '⋉' => "ltimes",
        '◁' => "triangleleft",
        '▷' => "triangleright",
        '∤' => "nmid",
        '∦' => "nparallel",
        '⊨' => "models",
        '⊢' => "vdash",
        '⊩' => "Vdash",
        '⊬' => "nvdash",
        '∄' => "nexists",
        'ℵ' => "aleph",
        'ℶ' => "beth",
        'ℷ' => "gimel",
        'ℸ' => "daleth",
        '↾' => "upharpoonright",
        '↿' => "upharpoonleft",
        '⇂' => "downharpoonright",
        '⇃' => "downharpoonleft",
        '∁' => "complement",
        '⊛' => "circledast",
        '⨿' => "amalg",
        'ℏ' => "hbar",
        'ı' => "imath",
        'ȷ' => "jmath",
        'ℜ' => "Re",
        'ℑ' => "Im",
        '℘' => "wp",
        '∠' => "angle",
        '∡' => "measuredangle",
        '∵' => "because",
        '∴' => "therefore",
        '✓' => "checkmark",
        '▲' | '▴' => "blacktriangle",
        '◀' => "blacktriangleleft",
        '▶' => "blacktriangleright",
        '▼' | '▾' => "blacktriangledown",
        '▪' => "blacksquare",
        '◇' => "Diamond",
        '◊' => "lozenge",
        '⨌' => "iiiint",
        '∭' => "iiint",
        '∮' => "oint",
        'ϰ' => "varkappa",
        '↓' => "downarrow",
        '△' => "triangle",
        '↑' => "uparrow",
        '⟼' => "longmapsto",
        '⟹' => "Longrightarrow",
        '⟸' => "Longleftarrow",
        '⋊' => "rtimes",
        '⊙' => "odot",
        '⋄' => "diamond",
        '⊣' => "dashv",
        'α' => "alpha",
        'β' => "beta",
        'γ' => "gamma",
        'δ' => "delta",
        'ε' => "varepsilon",
        'ζ' => "zeta",
        'η' => "eta",
        'θ' => "theta",
        'ι' => "iota",
        'κ' => "kappa",
        'λ' => "lambda",
        'μ' => "mu",
        'ν' => "nu",
        'ξ' => "xi",
        'ο' => return Ok("o".into()),
        'π' => "pi",
        'ρ' => "rho",
        'σ' => "sigma",
        'τ' => "tau",
        'υ' => "upsilon",
        'φ' => "varphi",
        'χ' => "chi",
        'ψ' => "psi",
        'ω' => "omega",
        // Computer Modern uses the upright Roman glyph for these capitals.
        'Α' => "mathrm{A}",
        'Β' => "mathrm{B}",
        'Ε' => "mathrm{E}",
        'Ζ' => "mathrm{Z}",
        'Η' => "mathrm{H}",
        'Ι' => "mathrm{I}",
        'Κ' => "mathrm{K}",
        'Μ' => "mathrm{M}",
        'Ν' => "mathrm{N}",
        'Ο' => "mathrm{O}",
        'Ρ' => "mathrm{P}",
        'Τ' => "mathrm{T}",
        'Χ' => "mathrm{X}",
        'Γ' => "Gamma",
        'Δ' => "Delta",
        'Θ' => "Theta",
        'Λ' => "Lambda",
        'Ξ' => "Xi",
        'Π' => "Pi",
        'Σ' => "Sigma",
        'Υ' => "Upsilon",
        'Φ' => "Phi",
        'Ψ' => "Psi",
        'Ω' => "Omega",
        'ϵ' => "epsilon",
        'ϑ' => "vartheta",
        'ϕ' => "phi",
        'ϖ' => "varpi",
        'ϱ' => "varrho",
        'ς' => "varsigma",
        'ℓ' => "ell",
        '−' => return Ok("-".into()),
        '×' => "times",
        '÷' => "div",
        '⋅' => "cdot",
        '±' => "pm",
        '∓' => "mp",
        '∗' => "ast",
        '∘' => "circ",
        '≤' => "leq",
        '≥' => "geq",
        '≠' => "neq",
        '≈' => "approx",
        '∼' => "sim",
        '≡' => "equiv",
        '∈' => "in",
        '∉' => "notin",
        '⊂' => "subset",
        '⊃' => "supset",
        '⊆' => "subseteq",
        '⊇' => "supseteq",
        '∩' => "cap",
        '∪' => "cup",
        '∅' => "emptyset",
        '∀' => "forall",
        '∃' => "exists",
        '∧' => "wedge",
        '∨' => "vee",
        '¬' => "neg",
        '→' => "to",
        '≐' => "doteq",
        '↦' => "mapsto",
        '←' => "leftarrow",
        '↔' => "leftrightarrow",
        '⇒' => "Rightarrow",
        '⇐' => "Leftarrow",
        '⇔' => "Leftrightarrow",
        '∑' => "sum",
        '∏' => "prod",
        '∫' => "int",
        '∬' => "iint",
        '⋃' => "bigcup",
        '⋂' => "bigcap",
        '∞' => "infty",
        '∂' => "partial",
        '∇' => "nabla",
        '√' => "surd",
        '⋯' => "cdots",
        '…' => "ldots",
        '⋮' => "vdots",
        '⋱' => "ddots",
        '≔' => "coloneqq",
        '≕' => "eqqcolon",
        '⟨' => "langle",
        '⟩' => "rangle",
        '⟶' => "longrightarrow",
        '⟵' => "longleftarrow",
        '⟺' => "Longleftrightarrow",
        '≺' => "prec",
        '≻' => "succ",
        '⪯' => "preceq",
        '⪰' => "succeq",
        '≼' => "preccurlyeq",
        '≽' => "succcurlyeq",
        '∣' => "mid",
        '∥' => "parallel",
        '‖' => "Vert",
        '□' => "square",
        '⌊' => "lfloor",
        '⌋' => "rfloor",
        '⌈' => "lceil",
        '⌉' => "rceil",
        '′' | '\'' => "prime",
        '″' => "prime\\prime",
        '∝' => "propto",
        '≃' => "simeq",
        '≅' => "cong",
        '⊥' => "perp",
        '⊕' => "oplus",
        '⊗' => "otimes",
        '⊤' => "top",
        '∖' | '\\' => "setminus",
        '°' => return Ok("{}^{\\circ}".into()),
        '†' => "dagger",
        '‡' => "ddagger",
        '–' => "text{--}",
        '—' => "text{---}",
        '&' | '%' | '$' | '#' | '_' | '{' | '}' => return Ok(format!("\\{c}")),
        _ => return Err(format!("unsupported MathML symbol U+{:04X}", c as u32)),
    };
    Ok(format!("\\{name}"))
}
