//! Identifiers, symbols, grouped scripts and alphabet changes in titles.
//! Emit the same MathML atoms used by inline Yumark formulas. Accept a
//! formula only in full, without substituting macros from the manuscript.
use crate::typeset::{
    alphabet::styled,
    tex_symbols::{atom, family},
};

pub(super) fn parse(s: &str) -> Option<String> {
    if s.len() > 1024 {
        return None;
    }
    let mut input = Input(s.trim());
    let result = input.row(0)?;
    input.0.is_empty().then_some(result)
}

struct Input<'a>(&'a str);

impl Input<'_> {
    fn row(&mut self, depth: u8) -> Option<String> {
        let mut terms = Vec::new();
        while !self.0.is_empty() && !self.0.starts_with('}') {
            // A script consumes a single token unless it has braces.
            // Only combine digits at row level, never in x^12.
            if let Some(number) = self.number() {
                terms.push(number);
                continue;
            }
            let mut base = self.primary(depth)?;
            let mut sub = None;
            let mut sup = None;
            for _ in 0..2 {
                if sub.is_none() && self.take('_') {
                    sub = Some(self.primary(depth + 1)?);
                } else if sup.is_none() && self.take('^') {
                    sup = Some(self.primary(depth + 1)?);
                } else {
                    break;
                }
            }
            base = match (sub, sup) {
                (Some(a), Some(b)) => format!("<msubsup>{base}{a}{b}</msubsup>"),
                (Some(a), None) => format!("<msub>{base}{a}</msub>"),
                (None, Some(b)) => format!("<msup>{base}{b}</msup>"),
                _ => base,
            };
            terms.push(base);
        }
        match terms.len() {
            0 => None,
            1 => terms.pop(),
            _ => Some(format!("<mrow>{}</mrow>", terms.concat())),
        }
    }
    fn number(&mut self) -> Option<String> {
        let mut rest = self.0.trim_start_matches(|c: char| c.is_ascii_digit());
        if rest.len() == self.0.len() {
            return None;
        }
        if let Some(decimal) = rest.strip_prefix('.')
            && decimal.starts_with(|c: char| c.is_ascii_digit())
        {
            rest = decimal.trim_start_matches(|c: char| c.is_ascii_digit());
        }
        let value = &self.0[..self.0.len() - rest.len()];
        if value.len() < 2 || rest.trim_start().starts_with(['_', '^']) {
            return None;
        }
        self.0 = rest.trim_start();
        Some(format!("<mn>{value}</mn>"))
    }

    fn letters(&mut self, font: &str) -> Option<String> {
        let braced = self.take('{');
        let mut body = String::new();
        let mut count = 0;
        loop {
            let c = self.0.chars().next()?;
            if !c.is_ascii_alphanumeric() || !self.take(c) {
                return None;
            }
            if font == "scr" && c.is_ascii_uppercase() {
                body.push_str(&format!("<mi mathvariant='script'>{c}</mi>"));
            } else {
                let glyph = styled(font, c as u8)?;
                body.push_str(&format!("<mi>{glyph}</mi>"));
            }
            count += 1;
            if !braced || self.take('}') {
                return Some(if count == 1 {
                    body
                } else {
                    format!("<mrow>{body}</mrow>")
                });
            }
        }
    }
    fn take(&mut self, c: char) -> bool {
        if let Some(s) = self.0.strip_prefix(c) {
            self.0 = s.trim_start();
            true
        } else {
            false
        }
    }
    fn primary(&mut self, depth: u8) -> Option<String> {
        if depth > 12 {
            return None;
        }
        if self.take('{') {
            let body = self.row(depth + 1)?;
            return self.take('}').then_some(body);
        }
        let c = if self.take('\\') {
            let rest = self.0.trim_start_matches(|c: char| c.is_ascii_alphabetic());
            let name = &self.0[..self.0.len() - rest.len()];
            self.0 = rest.trim_start();
            if matches!(name, "underline" | "overline") {
                let base = self.primary(depth + 1)?;
                return Some(if name == "underline" {
                    format!("<munder accentunder='true'>{base}<mo stretchy='true'>_</mo></munder>")
                } else {
                    format!("<mover accent='true'>{base}<mo stretchy='true'>‾</mo></mover>")
                });
            }
            if let Some(font) = family(name) {
                return self.letters(font);
            }
            let mut spelling = atom(name)?.chars();
            let c = spelling.next()?;
            // The hollow diamond is a text atom in Yumark. Its font
            // metrics are not available for a dynamically loaded title.
            if spelling.next().is_some() || c == '◇' {
                return None;
            }
            c
        } else {
            let c = self.0.chars().next()?;
            self.take(c);
            if !c.is_ascii_alphanumeric() && !"+-(),.:=[]/|!".contains(c) {
                return None;
            }
            if c == '-' { '−' } else { c }
        };
        if c.is_control() || "<>&".contains(c) {
            return None;
        }
        let tag = if c.is_ascii_digit() {
            "mn"
        } else if c.is_alphabetic() || c == '∞' {
            "mi"
        } else {
            "mo"
        };
        Some(format!("<{tag}>{c}</{tag}>"))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn scripts_and_latex_symbols_are_data_not_executable_input() {
        assert_eq!(parse("l_p").unwrap(), "<msub><mi>l</mi><mi>p</mi></msub>");
        assert_eq!(
            parse(r"\mathbb{R}^{2}").unwrap(),
            "<msup><mi>ℝ</mi><mn>2</mn></msup>"
        );
        assert_eq!(
            parse(r"\underline{\Box}_\lambda").unwrap(),
            "<msub><munder accentunder='true'><mo>□</mo><mo stretchy='true'>_</mo></munder><mi>λ</mi></msub>"
        );
        assert_eq!(parse("5.23").unwrap(), "<mn>5.23</mn>");
        assert!(
            parse(r"3/16-\varepsilon")
                .unwrap()
                .contains("<mn>16</mn><mo>−</mo>")
        );
        assert!(
            parse(r"\mathfrak{g}+\mathcal{AB}+\mathbf{B}")
                .unwrap()
                .contains("<mi>𝒜</mi><mi>ℬ</mi>")
        );
        assert!(
            parse("x^12")
                .unwrap()
                .contains("<mn>1</mn></msup><mn>2</mn>")
        );
        assert!(parse("x^i_j").unwrap().contains("<msubsup>"));
        for s in [
            "",
            r"\input{x}",
            r"\Diamond",
            r"\mathbb{R",
            "x_1_2",
            "x^{3",
            "x}",
            "<mo>",
            "{}",
            "x_",
            "{{{{{{{{{{{{{x}}}}}}}}}}}}}",
        ] {
            assert_eq!(parse(s), None, "{s}");
        }
    }
}
