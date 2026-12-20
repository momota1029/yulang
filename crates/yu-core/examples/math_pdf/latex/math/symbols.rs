use super::{Element, Tex, human_text};

pub(super) fn token(n: Element<'_>, text: &str) -> Tex {
    if text.is_empty() {
        return Err("empty MathML token".into());
    }
    if n.attribute("form") == Some("prefix") {
        let star = if n.attribute("movablelimits") == Some("true") {
            "*"
        } else {
            ""
        };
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
    if chars.next().is_some() {
        return Err("expected one MathML symbol".into());
    }
    symbol(first)
}

pub(super) fn symbol(c: char) -> Tex {
    if c.is_ascii_alphanumeric() || "+-=()[].,;:!?/<>|*".contains(c) {
        return Ok(c.to_string());
    }
    for (letters, start, style) in [
        ("𝑎𝑏𝑐𝑑𝑒𝑓𝑔ℎ𝑖𝑗𝑘𝑙𝑚𝑛𝑜𝑝𝑞𝑟𝑠𝑡𝑢𝑣𝑤𝑥𝑦𝑧", b'a', "mathit"),
        ("𝒜ℬ𝒞𝒟ℰℱ𝒢ℋℐ𝒥𝒦ℒℳ𝒩𝒪𝒫𝒬ℛ𝒮𝒯𝒰𝒱𝒲𝒳𝒴𝒵", b'A', "mathcal"),
        ("𝔸𝔹ℂ𝔻𝔼𝔽𝔾ℍ𝕀𝕁𝕂𝕃𝕄ℕ𝕆ℙℚℝ𝕊𝕋𝕌𝕍𝕎𝕏𝕐ℤ", b'A', "mathbb"),
        ("𝖠𝖡𝖢𝖣𝖤𝖥𝖦𝖧𝖨𝖩𝖪𝖫𝖬𝖭𝖮𝖯𝖰𝖱𝖲𝖳𝖴𝖵𝖶𝖷𝖸𝖹", b'A', "mathsf"),
    ] {
        if let Some(i) = letters.chars().position(|ch| ch == c) {
            return Ok(format!("\\{style}{{{}}}", char::from(start + i as u8)));
        }
    }
    if let Some((style, plain)) = yu_core::typeset::alphabet::unstyled(c) {
        return Ok(format!("\\{style}{{{}}}", symbol(plain)?));
    }
    let name = match c {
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
        '⊥' => "bot",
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
