use super::{Formula, symbols};

impl Formula<'_, '_> {
    // A font command accepts literal letters only. The sole control-word
    // form is an unshadowed Greek symbol inside \boldsymbol.
    pub(super) fn simple_argument(
        &mut self,
        name: &str,
        command: &str,
        depth: usize,
    ) -> Result<(), String> {
        self.space();
        let invalid = || format!("invalid argument: {command}");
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
        if arg.is_empty() || !arg.bytes().all(|b| b.is_ascii_alphanumeric()) {
            return Err(invalid());
        }
        match name {
            "begin" if matches!(arg, "array" | "subarray") => self.array(arg, depth)?,
            "begin" => self.grid(arg, depth)?,
            "operatorname" => self.emit(&format!("op(\"{arg}\")")),
            "mathrm" => self.emit(&format!("\"{arg}\"")),
            "mathcal" | "mathbb" | "mathfrak" | "mathbf" | "mathsf" | "mathtt" | "mathscr"
            | "mathit" | "mathnormal" => {
                let family = match name {
                    "mathcal" => "cal",
                    "mathbb" => "bb",
                    "mathfrak" => "frak",
                    "mathbf" => "bold",
                    "mathsf" => "sans",
                    "mathtt" => "mono",
                    "mathit" => "italic",
                    "mathnormal" => "normal",
                    _ => "scr",
                };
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
            }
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
