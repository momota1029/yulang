use super::{End, Formula, symbols};

impl Formula<'_, '_> {
    // Keep a literal \mathsf{Cov} together. A compound argument instead
    // follows the ordinary formula grammar, including scripts and macros.
    pub(super) fn simple_argument(
        &mut self,
        name: &str,
        command: &str,
        depth: usize,
    ) -> Result<(), String> {
        self.space();
        let invalid = || format!("invalid argument: {command}");
        if name == "mathsf" {
            let compound = self
                .rest()
                .strip_prefix('{')
                .and_then(|s| s.split_once('}'))
                .is_some_and(|(arg, _)| !arg.bytes().all(|b| b.is_ascii_alphanumeric()));
            if compound || self.rest().starts_with('\\') {
                self.emit("sans(");
                let start = self.out.text.len();
                let first_use = self.out.uses.len();
                if self.consume("{") {
                    // A row can contain literal commas.
                    self.row(End::Brace, depth + 1)?;
                } else {
                    self.argument(depth + 1, false, command)?;
                }
                // Keep the row only where the keyboard spelling would
                // be read as a literal word (e.g. alpha or sum). Calls
                // such as op("sin") already disambiguate themselves.
                let body = &self.out.text[start..];
                if body.chars().all(|c| c.is_alphanumeric() || c == ' ')
                    && body.split_whitespace().any(|s| s.len() > 1)
                {
                    self.out.text.insert_str(start, "lr(");
                    for usage in &mut self.out.uses[first_use..] {
                        usage.yu_start += 3;
                        usage.yu_end += 3;
                    }
                    self.emit(")");
                }
                self.emit(")");
                return Ok(());
            }
        }
        let limits = name == "operatorname" && self.consume("*");
        if limits {
            self.space();
        }
        let arg = if self.consume("{") {
            let (arg, _) = self.rest().split_once('}').ok_or_else(invalid)?;
            self.at += arg.len() + 1;
            arg
        } else if name == "boldsymbol" && self.consume("\\") {
            let n = self
                .rest()
                .bytes()
                .take_while(u8::is_ascii_alphabetic)
                .count();
            self.at += n;
            &self.s[self.at - n - 1..self.at]
        } else if self.rest().starts_with(|c: char| c.is_ascii_alphanumeric()) {
            self.at += 1;
            &self.s[self.at - 1..self.at]
        } else {
            return Err(invalid());
        };
        if name == "boldsymbol"
            && let Some(greek) = arg.strip_prefix('\\')
        {
            if greek.is_empty()
                || !greek.bytes().all(|b| b.is_ascii_alphabetic())
                || (self.lookup)(greek)?.is_some()
            {
                return Err(invalid());
            }
            let symbol = symbols::atom(greek).ok_or_else(invalid)?;
            let c = symbol
                .chars()
                .next()
                .filter(|c| c.len_utf8() == symbol.len())
                .ok_or_else(invalid)?;
            let bold = symbols::letter(name, c).ok_or_else(invalid)?;
            self.emit(&bold.to_string());
            return Ok(());
        }
        if name == "operatorname" {
            let op = if limits { "limits" } else { "op" };
            if arg.contains(r"\,") {
                if !arg
                    .split(r"\,")
                    .all(|s| !s.is_empty() && s.bytes().all(|c| c.is_ascii_alphabetic()))
                {
                    return Err(invalid());
                }
                self.emit(&format!("{op}(\"{}\")", arg.replace(r"\,", " ")));
            } else if !arg.is_empty() && arg.bytes().all(|c| c.is_ascii_alphanumeric()) {
                self.emit(&format!("{op}(\"{arg}\")"));
            } else {
                return Err(invalid());
            }
            return Ok(());
        }
        if arg.is_empty() || !arg.bytes().all(|b| b.is_ascii_alphanumeric()) {
            return Err(invalid());
        }
        if let Some(family) = symbols::family(name) {
            for c in arg.bytes() {
                if family == "scr" {
                    if !c.is_ascii_uppercase() {
                        return Err(invalid());
                    }
                } else {
                    crate::typeset::alphabet::styled(family, c).ok_or_else(invalid)?;
                }
            }
            self.emit(&format!("{family}({arg})"));
            return Ok(());
        }
        match name {
            "begin" if matches!(arg, "array" | "subarray") => self.array(arg, depth)?,
            "begin" => self.grid(arg, depth)?,
            "mathrm" => self.emit(&format!("upright({arg})")),
            _ => {
                if arg.len() > 1 {
                    self.emit("lr(");
                }
                for c in arg.chars() {
                    self.emit(&symbols::letter(name, c).ok_or_else(invalid)?.to_string());
                }
                if arg.len() > 1 {
                    self.emit(")");
                }
            }
        }
        Ok(())
    }
}
