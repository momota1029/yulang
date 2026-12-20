//! Translate only whole formulas with a known meaning. No TeX expansion or
//! evaluation occurs here. The only executable names come from lookup and
//! the one parameter of an approved definition.
mod symbols;
#[cfg(test)]
mod tests;
mod text;

#[derive(Debug, Default)]
pub(super) struct Translation {
    pub text: String,
    pub uses: Vec<Usage>,
}

#[derive(Debug)]
pub(super) struct Usage {
    pub name: String,
    pub start: usize,
    pub end: usize,
    pub yu_start: usize,
    pub yu_end: usize,
}

/// Limit input to 4 KiB, with at most 16 nested groups or command arguments.
/// Each input atom emits a bounded spelling, and macro bodies are never
/// duplicated here. Usage ranges include only the names at actual call sites.
pub(super) fn translate(
    s: &str,
    parameter: bool,
    lookup: &mut dyn FnMut(&str) -> Result<Option<u8>, String>,
) -> Result<Translation, String> {
    if s.len() > 4096 {
        return Err("math limit".into());
    }
    let mut p = Formula {
        s,
        at: 0,
        parameter,
        lookup,
        out: Translation::default(),
    };
    p.row(End::Formula, 0)?;
    Ok(p.out)
}

struct Formula<'s, 'f> {
    s: &'s str,
    at: usize,
    parameter: bool,
    lookup: &'f mut dyn FnMut(&str) -> Result<Option<u8>, String>,
    out: Translation,
}

#[derive(PartialEq)]
enum End {
    Formula,
    Brace,
    Argument,
    Dollar,
    Fence { open: char, scalable: bool },
    Array,
    Paired(&'static str, bool),
}

const UNSUPPORTED: &str = "unsupported syntax";

impl<'s> Formula<'s, '_> {
    fn rest(&self) -> &'s str {
        &self.s[self.at..]
    }

    fn consume(&mut self, token: &str) -> bool {
        if self.rest().starts_with(token) {
            self.at += token.len();
            true
        } else {
            false
        }
    }

    fn space(&mut self) {
        self.at = self.s.len()
            - self
                .rest()
                .trim_start_matches([' ', '\t', '\r', '\n'])
                .len();
    }

    // Yumark joins adjacent alphanumerics into one name. Keep TeX atoms
    // separate, including two one-letter variables that could become "in".
    fn emit(&mut self, text: &str) {
        let out = &mut self.out.text;
        if out.ends_with(char::is_alphanumeric) && text.starts_with(char::is_alphanumeric)
            || out.ends_with(['<', '>', '!']) && text == "="
            || out.ends_with(['-', '=']) && text == ">"
            || out.ends_with('|') && text == "|"
        {
            out.push(' ');
        }
        out.push_str(text);
    }

    fn fence(&mut self, open: char, scalable: bool, depth: usize) -> Result<(), String> {
        // A literal parenthesis after a named symbol must not turn that
        // symbol into a function call. Generated calls emit their own '('.
        if open == '('
            && self
                .out
                .text
                .chars()
                .rev()
                .take_while(|c| c.is_alphabetic())
                .take(2)
                .count()
                > 1
        {
            self.emit(" ");
        }
        self.emit(match open {
            '{' => "lr(brace.l ",
            '[' => "[",
            _ => "(",
        });
        self.row(End::Fence { open, scalable }, depth + 1)?;
        self.emit(if open == '{' {
            " brace.r)"
        } else if self.s[..self.at].ends_with(']') {
            "]"
        } else {
            ")"
        });
        Ok(())
    }

    fn close_fence(&mut self, open: char, scalable: bool, comma: bool) -> Result<bool, String> {
        if scalable {
            if !self
                .rest()
                .strip_prefix(r"\right")
                .is_some_and(|s| !s.starts_with(|ch: char| ch.is_ascii_alphabetic()))
            {
                return Ok(false);
            }
            if (self.lookup)("right")?.is_some() {
                return Err(UNSUPPORTED.into());
            }
            self.at += r"\right".len();
            self.space();
        }
        let closed = match open {
            '{' => self.consume(r"\}"),
            _ => {
                (open == '(' || comma) && self.consume(")")
                    || (open == '[' || comma) && self.consume("]")
            }
        };
        if scalable && !closed {
            return Err(UNSUPPORTED.into());
        }
        Ok(closed)
    }

    fn paired(&mut self, name: &str, scalable: bool, depth: usize) -> Result<(), String> {
        let (close, left, right) = match name {
            "lVert" => ("rVert", "lr(|| ", " ||)"),
            "lvert" => ("rvert", "abs(", ")"),
            "langle" => ("rangle", "lr(⟨", "⟩)"),
            "lfloor" => ("rfloor", "lr(⌊", "⌋)"),
            "lceil" => ("rceil", "lr(⌈", "⌉)"),
            "Vert" if scalable => ("Vert", "lr(|| ", " ||)"),
            "vert" if scalable => ("vert", "abs(", ")"),
            _ => return Err(UNSUPPORTED.into()),
        };
        self.emit(left);
        self.row(End::Paired(close, scalable), depth + 1)?;
        self.emit(right);
        Ok(())
    }

    fn take_command(&mut self, name: &str) -> Result<bool, String> {
        if let Some(tail) = self
            .rest()
            .strip_prefix('\\')
            .and_then(|s| s.strip_prefix(name))
            && !tail.starts_with(|c: char| c.is_ascii_alphabetic())
        {
            if (self.lookup)(name)?.is_some() {
                return Err(UNSUPPORTED.into());
            }
            self.at += 1 + name.len();
            Ok(true)
        } else {
            Ok(false)
        }
    }

    fn array(&mut self, depth: usize) -> Result<(), String> {
        self.space();
        if !self.consume("{l}") || (self.lookup)("end")?.is_some() {
            return Err("unsupported environment: array".into());
        }
        self.emit("stack(");
        loop {
            self.row(End::Array, depth + 1)?;
            if self.s[..self.at].ends_with(r"\end{array}") {
                self.emit(")");
                return Ok(());
            }
            self.space();
            if self.rest().starts_with(['[', '*']) {
                return Err("unsupported array row option".into());
            }
            self.emit("; ");
        }
    }

    fn row(&mut self, end: End, depth: usize) -> Result<(), String> {
        let start = self.out.text.len();
        let mut comma = false;
        loop {
            self.space();
            let done = match end {
                End::Formula => self.rest().is_empty(),
                End::Argument | End::Brace => self.consume("}"),
                End::Dollar => self.consume("$"),
                End::Fence { open, scalable } => self.close_fence(open, scalable, comma)?,
                End::Paired(close, true) => {
                    if self.take_command("right")? {
                        self.space();
                        if !(if close == "|" {
                            self.consume("|")
                        } else {
                            self.take_command(close)?
                        }) {
                            return Err(UNSUPPORTED.into());
                        }
                        true
                    } else {
                        false
                    }
                }
                End::Paired(close, false) => self.take_command(close)?,
                End::Array => self.consume(r"\\") || self.consume(r"\end{array}"),
            };
            if done {
                return (self.out.text.len() > start)
                    .then_some(())
                    .ok_or_else(|| UNSUPPORTED.into());
            }
            if self.consume(",") {
                if end == End::Argument {
                    return Err(UNSUPPORTED.into());
                }
                comma = true;
                self.emit(",");
                continue;
            }
            if end == End::Array && self.rest().starts_with(';') {
                return Err("unsupported array separator".into());
            }
            self.atom(depth, false)?;
            let (mut lower, mut upper) = (false, false);
            loop {
                self.space();
                if !upper && self.consume("'") {
                    self.emit("^′");
                    upper = true;
                } else if !lower && self.consume("_") {
                    self.argument(depth + 1, true, "_")?;
                    lower = true;
                } else if !upper && self.consume("^") {
                    self.argument(depth + 1, true, "^")?;
                    upper = true;
                } else {
                    break;
                }
            }
        }
    }

    fn argument(&mut self, depth: usize, script: bool, owner: &str) -> Result<(), String> {
        self.space();
        if script {
            self.emit(owner);
        }
        let grouped = self.consume("{");
        self.space();
        if self.rest().is_empty() || self.rest().starts_with(['}', ')', '^', '_']) {
            return Err(format!("invalid argument: {owner}"));
        }
        if !grouped {
            return self.atom(depth, true);
        }
        if script {
            self.emit("(");
            self.row(End::Brace, depth)?;
            self.emit(")");
            Ok(())
        } else {
            self.row(End::Argument, depth)
        }
    }

    fn atom(&mut self, depth: usize, single: bool) -> Result<(), String> {
        if depth > 16 {
            return Err("math limit".into());
        }
        let s = self.rest();
        let c = s.chars().next().ok_or(UNSUPPORTED)?;
        self.at += c.len_utf8();
        match c {
            '\\' => return self.command(depth, single),
            '#' if self.parameter && self.consume("1") => self.emit(r"\arg;"),
            '(' | '[' if !single => return self.fence(c, false, depth),
            '{' if !single => {
                self.emit("lr(");
                self.row(End::Brace, depth + 1)?;
                self.emit(")");
            }
            '0'..='9' => {
                if !single {
                    self.at += self.rest().bytes().take_while(u8::is_ascii_digit).count();
                }
                self.emit(&s[..s.len() - self.rest().len()]);
            }
            'a'..='z' | 'A'..='Z' | '=' | '+' | '-' | '<' | '>' | '.' | '|' | ':' | ';' | '!' => {
                self.emit(&s[..1])
            }
            '*' => self.emit("∗"),
            '/' => self.emit("slash"),
            '，' => self.emit("\"，\""),
            _ => return Err(UNSUPPORTED.into()),
        }
        Ok(())
    }

    fn command(&mut self, depth: usize, single: bool) -> Result<(), String> {
        let start = self.at - 1;
        let s = self.rest();
        let n = s.bytes().take_while(u8::is_ascii_alphabetic).count();
        if n == 0 {
            if !single && self.consume("{") {
                return self.fence('{', false, depth);
            } else if self.consume(" ") || self.consume("\n") || self.consume("\r\n") {
                self.emit("\" \"");
            } else {
                return Err(UNSUPPORTED.into());
            }
            return Ok(());
        }
        let name = &s[..n];
        self.at += n;
        let command = &self.s[start..self.at];
        if let Some(arity) = (self.lookup)(name)? {
            if arity > 1 || single && arity != 0 {
                return Err(format!("invalid argument: {command}"));
            }
            if arity == 0 {
                self.emit("\\");
            }
            self.emit("texm");
            let yu_start = self.out.text.len() - 4;
            self.out.text.push_str(name);
            self.out.uses.push(Usage {
                name: name.into(),
                start,
                end: self.at,
                yu_start,
                yu_end: self.out.text.len(),
            });
            if arity == 0 {
                self.emit(";");
            } else {
                self.emit("(");
                self.argument(depth + 1, false, command)?;
                self.emit(")");
            }
            return Ok(());
        }
        if let Some(value) = symbols::atom(name) {
            self.emit(value);
            return Ok(());
        }
        if single {
            return Err(UNSUPPORTED.into());
        }
        match name {
            "frac" | "sqrt" | "overline" | "underline" | "hat" | "tilde" => {
                self.emit(name);
                self.emit("(");
                self.argument(depth + 1, false, command)?;
                if name == "frac" {
                    self.emit(",");
                    self.argument(depth + 1, false, command)?;
                }
                self.emit(")");
            }
            "text" => self.text(depth)?,
            "lvert" | "lVert" | "langle" | "lfloor" | "lceil" => self.paired(name, false, depth)?,
            "left" => {
                self.space();
                let open = if self.consume("(") {
                    '('
                } else if self.consume("[") {
                    '['
                } else if self.consume(r"\{") {
                    '{'
                } else if self.consume("|") {
                    self.emit("abs(");
                    self.row(End::Paired("|", true), depth + 1)?;
                    self.emit(")");
                    return Ok(());
                } else {
                    for pair in [
                        "lvert", "lVert", "vert", "Vert", "langle", "lfloor", "lceil",
                    ] {
                        if self.take_command(pair)? {
                            return self.paired(pair, true, depth);
                        }
                    }
                    return Err(format!("unsupported syntax: {command}"));
                };
                self.fence(open, true, depth)?;
            }
            "operatorname" | "mathrm" | "mathcal" | "mathbb" | "mathsf" | "begin" => {
                self.space();
                let arg = if self.consume("{") {
                    let (arg, _) = self.rest().split_once('}').ok_or(UNSUPPORTED)?;
                    self.at += arg.len() + 1;
                    arg
                } else if self.rest().starts_with(|c: char| c.is_ascii_alphabetic()) {
                    self.at += 1;
                    &self.s[self.at - 1..self.at]
                } else {
                    return Err(format!("invalid argument: {command}"));
                };
                if arg.is_empty() || !arg.bytes().all(|b| b.is_ascii_alphanumeric()) {
                    return Err(format!("invalid argument: {command}"));
                }
                match name {
                    "begin" if arg == "array" => self.array(depth)?,
                    "begin" => return Err(format!("unsupported environment: {arg}")),
                    "operatorname" => self.emit(&format!("op(\"{arg}\")")),
                    "mathrm" => self.emit(&format!("\"{arg}\"")),
                    _ => {
                        if arg.len() > 1 {
                            self.emit("lr(");
                        }
                        for i in 0..arg.len() {
                            let c = symbols::letter(name, &arg[i..=i])
                                .ok_or_else(|| format!("invalid argument: {command}"))?;
                            self.emit(&c.to_string());
                        }
                        if arg.len() > 1 {
                            self.emit(")");
                        }
                    }
                }
            }
            _ => return Err(format!("unsupported command: {command}")),
        }
        Ok(())
    }
}
