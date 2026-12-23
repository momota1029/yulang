//! Translate only whole formulas with a known meaning. No TeX expansion or
//! evaluation occurs here. The only executable names come from lookup and
//! the one parameter of an approved definition.
mod alphabet;
pub(super) mod ams;
mod fences;
mod symbols;
#[cfg(test)]
mod tests;
mod text;

#[derive(Debug, Default)]
pub(super) struct Translation {
    pub text: String,
    pub uses: Vec<Usage>,
    pub ams: std::collections::BTreeSet<&'static str>,
    pub highlight: bool,
    pub normalized_size: bool,
    pub needs_single_token: bool,
}

#[derive(Clone, Debug)]
pub(super) enum Target {
    Highlight,
    Value,
    Unary,
    Inner([usize; 2]),
    Alphabet([usize; 2], String),
    Native([usize; 2], String),
}

#[derive(Debug)]
pub(super) struct Usage {
    pub inner: Option<[usize; 2]>,
    pub alphabet: Option<[usize; 2]>,
    pub native: Option<[usize; 2]>,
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
    lookup: &mut dyn FnMut(&str) -> Result<Option<Target>, String>,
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
    lookup: &'f mut dyn FnMut(&str) -> Result<Option<Target>, String>,
    out: Translation,
}

#[derive(PartialEq)]
enum End {
    Formula,
    Brace,
    Argument,
    ArrowLabel,
    Dollar,
    Fence {
        close: &'static str,
        prefix: Option<&'static str>,
    },
    Array,
    Aligned,
    Cell,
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
            || out.ends_with(['<', '>', '!', ':']) && text.starts_with('=')
            || out.ends_with('=') && text.starts_with(':')
            || out.ends_with(['-', '=']) && text == ">"
            || out.ends_with('|') && text == "|"
        {
            out.push(' ');
        }
        out.push_str(text);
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
                End::Aligned => self.rest().is_empty() || self.rest().starts_with(r"\\"),
                End::Cell => {
                    self.rest().starts_with('&')
                        || self.rest().starts_with(r"\\")
                        || self.rest().starts_with(r"\end{")
                }
                End::Argument | End::Brace => self.consume("}"),
                End::ArrowLabel => self.consume("]"),
                End::Dollar => self.consume("$"),
                End::Fence { close, prefix } => self.close_fence(close, prefix, comma)?,
                End::Array => self.consume(r"\\") || self.consume(r"\end{array}"),
            };
            if done {
                return (self.out.text.len() > start
                    || matches!(
                        end,
                        End::Fence {
                            close: ")" | "]",
                            ..
                        }
                    ))
                .then_some(())
                .ok_or_else(|| UNSUPPORTED.into());
            }
            if end == End::Aligned && self.consume("&") {
                self.alignment_point(start)?;
                continue;
            }
            if matches!(
                end,
                End::Fence {
                    prefix: Some("right"),
                    ..
                }
            ) && self.take_command("middle")?
            {
                self.space();
                if !(self.consume("|") || self.take_command("vert")?) {
                    return Err("unsupported middle delimiter".into());
                }
                self.emit("mid");
                self.out.normalized_size = true;
                continue;
            }
            if self.consume(",") {
                if matches!(end, End::Argument | End::Cell | End::ArrowLabel) {
                    // A TeX comma in a brace-delimited argument is a
                    // literal atom, not a Yumark argument separator.
                    self.emit("\",\"");
                    continue;
                }
                comma = true;
                self.emit(",");
                continue;
            }
            if matches!(end, End::Array | End::Cell) && self.rest().starts_with(';') {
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
            '#' if self.parameter && self.consume("1") => {
                // TeX substitutes the parameter's tokens before scanning the
                // next argument or attaching a script. A bare #1 in \widehat#1
                // or #1^2 therefore cannot safely receive a row like x+y.
                self.out.needs_single_token |=
                    single || self.rest().trim_start().starts_with(['^', '_', '\'']);
                self.emit(r"\arg;");
            }
            '(' | '[' if !single => return self.fence(&s[..1], None, depth),
            '{' if !single => {
                self.emit("lr(");
                self.row(End::Brace, depth + 1)?;
                self.emit(")");
            }
            ':' if !single && self.consume("=") => self.emit(":="),
            '=' if !single && self.consume(":") => self.emit("=:"),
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
            _ => return Err(format!("unsupported syntax: {c}")),
        }
        Ok(())
    }

    fn command(&mut self, depth: usize, single: bool) -> Result<(), String> {
        let start = self.at - 1;
        let s = self.rest();
        let n = s.bytes().take_while(u8::is_ascii_alphabetic).count();
        if n == 0 {
            let c = s.chars().next().ok_or("incomplete control symbol")?;
            self.at += c.len_utf8();
            if matches!(
                c,
                '{' | '|' | ',' | ':' | '>' | ';' | '!' | '#' | '&' | '_' | '$'
            ) && (self.lookup)(&s[..1])?.is_some()
            {
                return Err(format!("unsupported macro: \\{c}"));
            }
            match c {
                '{' | '|' if !single => return self.fence(&self.s[start..self.at], None, depth),
                ',' => self.emit("thin"),
                ':' | '>' => self.emit("med"),
                ';' => self.emit("thick"),
                '!' => self.emit("negthin"),
                '#' | '&' | '_' | '$' => self.emit(&format!(r#""{c}""#)),
                ' ' | '\n' => self.emit("\" \""),
                '\r' if self.consume("\n") => self.emit("\" \""),
                _ => return Err(format!("unsupported control symbol: \\{c}")),
            }
            return Ok(());
        }
        let name = &s[..n];
        self.at += n;
        let command = &self.s[start..self.at];
        if let Some(target) = (self.lookup)(name)? {
            if let Target::Alphabet(span, atom) = target {
                self.emit(&atom);
                let yu_end = self.out.text.len();
                self.out.uses.push(Usage {
                    name: name.into(),
                    start,
                    end: self.at,
                    yu_start: yu_end - atom.len(),
                    yu_end,
                    inner: None,
                    alphabet: Some(span),
                    native: None,
                });
                return Ok(());
            }
            let mut native = None;
            let (callee, arity, inner) = match target {
                Target::Native(span, ref name) => {
                    native = Some(span);
                    (name.clone(), 1, None)
                }
                Target::Value => (super::macro_name(name, 0), 0, None),
                Target::Unary | Target::Highlight => (super::macro_name(name, 1), 1, None),
                Target::Inner(span) => ("inner".into(), 2, Some(span)),
                Target::Alphabet(..) => unreachable!(),
            };
            if single && arity != 0 {
                return Err(format!("invalid argument: {command}"));
            }
            if inner.is_some() {
                self.out.ams.insert("inner");
            }
            if arity == 0 {
                self.emit("\\");
            }
            self.emit(&callee);
            let yu_end = self.out.text.len();
            self.out.uses.push(Usage {
                name: name.into(),
                start,
                end: self.at,
                yu_start: yu_end - callee.len(),
                yu_end,
                inner,
                alphabet: None,
                native,
            });
            if arity == 0 {
                self.emit(";");
            } else {
                if matches!(target, Target::Highlight)
                    && super::scan::group(self.rest(), '{', '}')
                        .is_some_and(|(s, _)| s.contains(','))
                {
                    // A comma inside the colored box is not an argument separator.
                    self.emit("(lr(");
                    self.space();
                    self.at += 1;
                    self.row(End::Brace, depth + 1)?;
                    self.emit("))");
                } else {
                    self.arguments(arity, depth, command)?;
                }
            }
            return Ok(());
        }
        if let Some(value) = symbols::atom(name) {
            self.emit(value);
            return Ok(());
        }
        if single {
            return Err(format!("unsupported argument: {command}"));
        }
        const AMS: [&str; 7] = [
            "dfrac", "tfrac", "binom", "dbinom", "tbinom", "overset", "underset",
        ];
        if let Some(&import) = AMS.iter().find(|&&f| f == name) {
            self.out.ams.insert(import);
            return self.call(import, 2, depth, command);
        }
        match name {
            "frac" => self.call("frac", 2, depth, command)?,
            "vec" => self.call("arrow", 1, depth, command)?,
            "sqrt" | "overline" | "underline" | "hat" | "tilde" | "widehat" | "widetilde"
            | "bar" | "boxed" | "cancel" => self.call(name, 1, depth, command)?,
            "text" => self.text(depth)?,
            "lvert" | "lVert" | "langle" | "lfloor" | "lceil" => {
                self.fence(command, None, depth)?
            }
            "xrightarrow" | "xleftarrow" | "xmapsto" | "underbrace" | "overbrace" => {
                self.annotation(name, depth)?
            }
            "left" | "big" | "Big" | "bigg" | "Bigg" | "bigl" | "Bigl" | "biggl" | "Biggl" => {
                self.sized_fence(name, depth)?
            }
            "operatorname" | "mathrm" | "mathtt" | "mathcal" | "mathbb" | "mathsf" | "mathfrak"
            | "mathbf" | "boldsymbol" | "mathscr" | "mathit" | "mathnormal" | "begin" => {
                self.simple_argument(name, command, depth)?
            }
            _ => return Err(format!("unsupported command: {command}")),
        }
        Ok(())
    }

    fn call(
        &mut self,
        name: &str,
        arity: usize,
        depth: usize,
        command: &str,
    ) -> Result<(), String> {
        self.emit(name);
        self.arguments(arity, depth, command)
    }

    fn arguments(&mut self, arity: usize, depth: usize, command: &str) -> Result<(), String> {
        self.emit("(");
        for i in 0..arity {
            if i > 0 {
                self.emit(",");
            }
            self.argument(depth + 1, false, command)?;
        }
        self.emit(")");
        Ok(())
    }
}
