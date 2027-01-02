//! Single-glyph names shared by the math scanner and the formula renderer.
//! Only a listed dotted token is atomic. Keep unknown suffixes, punctuation
//! and the ranges of every source token available for editing.

/// A name followed by parentheses stays in math notation instead of
/// invoking a user function. Importers must avoid shadowing these names.
pub fn yumark_math_builtin(name: &str) -> bool {
    matches!(
        name,
        "frac"
            | "sqrt"
            | "root"
            | "mathcal"
            | "mathbb"
            | "mathsf"
            | "mathtt"
            | "cancel"
            | "boxed"
            | "bin"
            | "hat"
            | "widehat"
            | "widetilde"
            | "bar"
            | "scr"
            | "frak"
            | "bb"
            | "cal"
            | "mono"
            | "sans"
            | "italic"
            | "normal"
            | "upright"
            | "bold"
            | "tilde"
            | "arrow"
            | "overline"
            | "underline"
            | "abs"
            | "lr"
            | "middle"
            | "fixed"
            | "big"
            | "Big"
            | "bigg"
            | "Bigg"
            | "mat"
            | "bmat"
            | "Bmat"
            | "vmat"
            | "Vmat"
            | "matrix"
            | "smallmatrix"
            | "psmallmatrix"
            | "bsmallmatrix"
            | "Bsmallmatrix"
            | "vsmallmatrix"
            | "Vsmallmatrix"
            | "infer"
            | "premises"
            | "array"
            | "hspace"
            | "rowgap"
            | "colspan"
            | "cases"
            | "rcases"
            | "aligned"
            | "split"
            | "stack"
            | "substack"
            | "subarray"
            | "gathered"
            | "multline"
            | "gather"
            | "underbrace"
            | "overbrace"
            | "xrightarrow"
            | "xleftarrow"
            | "xmapsto"
            | "op"
            | "limits"
            | "sin"
            | "cos"
            | "tan"
            | "log"
            | "lim"
            | "varprojlim"
            | "varinjlim"
            | "varlimsup"
            | "varliminf"
            | "exp"
            | "max"
            | "min"
    )
}

/// Look up a native Yumark math symbol. Function calls and author-provided
/// values have their own typed syntax.
pub fn yumark_math_symbol(name: &str) -> Option<char> {
    Some(match name {
        "*" => '∗',
        "<->" => '↔',
        "<=>" => '⇔',
        "Alpha" => 'Α',
        "Beta" => 'Β',
        "CC" => 'ℂ',
        "Chi" => 'Χ',
        "Delta" => 'Δ',
        "EE" => '𝔼',
        "Epsilon" => 'Ε',
        "Eta" => 'Η',
        "Gamma" => 'Γ',
        "Im" => 'ℑ',
        "Iota" => 'Ι',
        "Kappa" => 'Κ',
        "Lambda" => 'Λ',
        "Mu" => 'Μ',
        "NN" => 'ℕ',
        "Nu" => 'Ν',
        "Omega" => 'Ω',
        "Omicron" => 'Ο',
        "PP" => 'ℙ',
        "Phi" => 'Φ',
        "Pi" => 'Π',
        "Psi" => 'Ψ',
        "QQ" => 'ℚ',
        "RR" => 'ℝ',
        "Re" => 'ℜ',
        "Rho" => 'Ρ',
        "Sigma" => 'Σ',
        "Tau" => 'Τ',
        "Theta" => 'Θ',
        "Upsilon" => 'Υ',
        "Xi" => 'Ξ',
        "ZZ" => 'ℤ',
        "Zeta" => 'Ζ',
        "aleph" => 'ℵ',
        "alpha" => 'α',
        "amalg" => '⨿',
        "and" => '∧',
        "and.big" => '⋀',
        "angle" => '∠',
        "angle.arc" => '∡',
        "angle.l" => '⟨',
        "angle.r" => '⟩',
        "approx" => '≈',
        "approx.not" => '≉',
        "arrow.b" => '↓',
        "arrow.b.double" => '⇓',
        "arrow.bl" => '↙',
        "arrow.br" => '↘',
        "arrow.l" => '←',
        "arrow.l.double" => '⇐',
        "arrow.l.double.long" | "impliedby" => '⟸',
        "arrow.l.double.not" => '⇍',
        "arrow.l.hook" => '↩',
        "arrow.l.long" => '⟵',
        "arrow.l.r" => '↔',
        "arrow.l.r.double" => '⇔',
        "arrow.l.r.double.long" | "iff" => '⟺',
        "arrow.l.r.double.not" => '⇎',
        "arrow.l.r.long" => '⟷',
        "arrow.l.squiggly" => '⇜',
        "arrow.l.twohead" => '↞',
        "arrow.r" => '→',
        "arrow.r.bar.long" => '⟼',
        "arrow.r.double" => '⇒',
        "arrow.r.double.long" | "implies" => '⟹',
        "arrow.r.double.not" => '⇏',
        "arrow.r.hook" => '↪',
        "arrow.r.long" => '⟶',
        "arrow.r.not" => '↛',
        "arrow.r.squiggly" => '⇝',
        "arrow.r.twohead" => '↠',
        "arrow.t" => '↑',
        "arrow.t.b" => '↕',
        "arrow.t.b.double" => '⇕',
        "arrow.t.double" => '⇑',
        "arrow.tl" => '↖',
        "arrow.tr" => '↗',
        "arrows.ll" => '⇇',
        "arrows.lr" => '⇆',
        "arrows.rl" => '⇄',
        "arrows.rr" => '⇉',
        "ast" => '∗',
        "ast.op.o" => '⊛',
        "asymp" => '≍',
        "bar.v" => '∣',
        "bar.v.double" => '‖',
        "because" => '∵',
        "beta" => 'β',
        "beth" => 'ℶ',
        "bot" => '⊥',
        "brace.l" => '{',
        "brace.r" => '}',
        "bracket.l" => '[',
        "bracket.r" => ']',
        "bullet" => '•',
        "ceil.l" => '⌈',
        "ceil.r" => '⌉',
        "checkmark" => '✓',
        "chi" => 'χ',
        "colon.eq" => '≔',
        "comma" => ',',
        "complement" => '∁',
        "compose" => '∘',
        "corner.l.b" => '⌞',
        "corner.l.t" => '⌜',
        "corner.r.b" => '⌟',
        "corner.r.t" => '⌝',
        "dagger" => '†',
        "dagger.double" => '‡',
        "daleth" => 'ℸ',
        "delta" => 'δ',
        "diamond.stroked" => '◇',
        "diamond.stroked.small" => '⋄',
        "divide" => '÷',
        "divides.not" => '∤',
        "dot" => '⋅',
        "dot.circle" => '⊙',
        "dot.o.big" => '⨀',
        "dot.square" => '⊡',
        "dotless.i" => 'ı',
        "dotless.j" => 'ȷ',
        "dots.down" => '⋱',
        "dots" | "dots.h" => '…',
        "dots.h.c" => '⋯',
        "dots.v" => '⋮',
        "ell" => 'ℓ',
        "emptyset" | "emptyset.alt" => '∅',
        "epsilon" => 'ε',
        "epsilon.alt" => 'ϵ',
        "eq.colon" => '≕',
        "eq.dot" => '≐',
        "eq.dots.down" => '≒',
        "equiv" => '≡',
        "equiv.not" => '≢',
        "eta" => 'η',
        "exists" => '∃',
        "exists.not" => '∄',
        "flat" => '♭',
        "floor.l" => '⌊',
        "floor.r" => '⌋',
        "forall" => '∀',
        "forces" => '⊩',
        "gamma" => 'γ',
        "ge" => '≥',
        "ge.not" => '≱',
        "gimel" => 'ℷ',
        "gt.closed" => '⊳',
        "gt.closed.eq" => '⊵',
        "gt.double" => '≫',
        "gt.eq.not" => '≱',
        "gt.eq.slant" => '⩾',
        "gt.lt" => '≷',
        "gt.not" => '≯',
        "gt.tilde" => '≳',
        "harpoon.bl" => '⇃',
        "harpoon.br" => '⇂',
        "harpoon.lb" => '↽',
        "harpoon.lt" => '↼',
        "harpoon.rb" => '⇁',
        "harpoon.rt" => '⇀',
        "harpoon.tl" => '↿',
        "harpoon.tr" => '↾',
        "hash" => '#',
        "harpoons.rtlb" => '⇌',
        "in" => '∈',
        "in.not" => '∉',
        "in.rev" => '∋',
        "infinity" => '∞',
        "integral.cont" => '∮',
        "integral.double" => '∬',
        "integral.quad" => '⨌',
        "integral.triple" => '∭',
        "inter" => '∩',
        "inter.big" => '⋂',
        "inter.sq" => '⊓',
        "iota" => 'ι',
        "kappa" => 'κ',
        "kappa.alt" => 'ϰ',
        "lambda" => 'λ',
        "le" => '≤',
        "le.not" => '≰',
        "lozenge.stroked" => '◊',
        "lt.closed" => '⊲',
        "lt.closed.eq" => '⊴',
        "lt.double" => '≪',
        "lt.eq.not" => '≰',
        "lt.eq.slant" => '⩽',
        "lt.gt" => '≶',
        "lt.not" => '≮',
        "lt.tilde" => '≲',
        "minus.o" => '⊖',
        "minus.plus" => '∓',
        "minus.square" => '⊟',
        "models" => '⊨',
        "mu" => 'μ',
        "nabla" => '∇',
        "natural" => '♮',
        "neq" => '≠',
        "not" => '¬',
        "notin" => '∉',
        "nu" => 'ν',
        "omega" => 'ω',
        "omicron" => 'ο',
        "oo" => '∞',
        "or" => '∨',
        "or.big" => '⋁',
        "parallel" => '∥',
        "parallel.not" => '∦',
        "paren.l" => '(',
        "paren.r" => ')',
        "partial" => '∂',
        "pee" => '℘',
        "perp" => '⊥',
        "phi" => 'φ',
        "phi.alt" => 'ϕ',
        "pi" => 'π',
        "pi.alt" => 'ϖ',
        "planck" => 'ℏ',
        "plus.circle" => '⊕',
        "plus.minus" => '±',
        "plus.o.big" => '⨁',
        "plus.square" => '⊞',
        "prec" => '≺',
        "prec.curly.eq" => '≼',
        "prec.curly.eq.not" => '⋠',
        "prec.eq" => '⪯',
        "prec.not" => '⊀',
        "prime" => '′',
        "product.co" => '∐',
        "prop" => '∝',
        "psi" => 'ψ',
        "rho" => 'ρ',
        "rho.alt" => 'ϱ',
        "section" => '§',
        "semicolon" => ';',
        "sharp" => '♯',
        "sigma" => 'σ',
        "sigma.alt" => 'ς',
        "slash.o" => '⊘',
        "square.filled.tiny" => '▪',
        "square.stroked" => '□',
        "star" => '⋆',
        "star.op" => '⋆',
        "subset" => '⊂',
        "subset.double" => '⋐',
        "subset.eq" => '⊆',
        "subset.eq.not" => '⊈',
        "subset.eq.sq" => '⊑',
        "subset.neq" => '⊊',
        "subset.not" => '⊄',
        "succ" => '≻',
        "succ.curly.eq" => '≽',
        "succ.curly.eq.not" => '⋡',
        "succ.eq" => '⪰',
        "succ.not" => '⊁',
        "supset" => '⊃',
        "supset.double" => '⋑',
        "supset.eq" => '⊇',
        "supset.eq.not" => '⊉',
        "supset.eq.sq" => '⊒',
        "supset.neq" => '⊋',
        "supset.not" => '⊅',
        "surd" => '√',
        "tack.l" => '⊣',
        "tack.r" => '⊢',
        "tack.r.not" => '⊬',
        "tau" => 'τ',
        "therefore" => '∴',
        "theta" => 'θ',
        "theta.alt" => 'ϑ',
        "tilde.eq" => '≃',
        "tilde.eq.not" => '≄',
        "tilde.equiv" => '≅',
        "tilde.equiv.not" => '≇',
        "tilde.not" => '≁',
        "tilde.op" => '∼',
        "times" => '×',
        "times.circle" => '⊗',
        "times.l" => '⋉',
        "times.o.big" => '⨂',
        "times.r" => '⋊',
        "times.square" => '⊠',
        "top" => '⊤',
        "triangle.filled.b" => '▼',
        "triangle.filled.l" => '◀',
        "triangle.filled.r" => '▶',
        "triangle.filled.t" => '▲',
        "triangle.stroked.l" => '◁',
        "triangle.stroked.r" => '▷',
        "triangle.t" => '△',
        "union" => '∪',
        "union.big" => '⋃',
        "union.plus" => '⊎',
        "union.plus.big" => '⨄',
        "union.sq" => '⊔',
        "union.sq.big" => '⨆',
        "upsilon" => 'υ',
        "without" => '∖',
        "wreath" => '≀',
        "xi" => 'ξ',
        "zeta" => 'ζ',
        _ => return None,
    })
}

/// A long negative arrow has no single codepoint. Keep the original
/// relation and a combining long solidus overlay in one operator token.
pub fn yumark_negated_arrow(name: &str) -> Option<char> {
    let base = name.strip_suffix(".long.not")?;
    if !base.starts_with("arrow.") {
        return None;
    }
    yumark_math_symbol(name.strip_suffix(".not")?).filter(|c| matches!(c, '⟵'..='⟺'))
}

// Match a complete modifier at a word boundary. The fixed bound exceeds
// every registered spelling and avoids scanning long prose-like chains.
pub(super) fn dotted(s: &str, first: usize) -> Option<usize> {
    if first >= 32 || !s[first..].starts_with('.') {
        return None;
    }
    let mut best = None;
    let mut end = first;
    while end < 32 && s[end..].starts_with('.') {
        end += 1;
        let start = end;
        while end < 32 && s.as_bytes().get(end).is_some_and(u8::is_ascii_alphabetic) {
            end += 1;
        }
        if end == start || s[end..].starts_with(char::is_alphanumeric) {
            break;
        }
        if yumark_math_symbol(&s[..end]).is_some() || yumark_negated_arrow(&s[..end]).is_some() {
            best = Some(end);
        }
    }
    best
}
