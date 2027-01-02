//! Translate only whole formulas with a known meaning. No TeX expansion or
//! evaluation occurs here. The only executable names come from lookup and
//! the one parameter of an approved definition.
mod alphabet;
pub(super) mod ams;
pub(super) mod branches;
mod fences;
use crate::typeset::tex_symbols as symbols;
#[cfg(test)]
mod tests;
mod text;

#[derive(Debug, Default)]
pub(super) struct Translation {
    pub text: String,
    pub references: std::collections::BTreeSet<String>,
    pub uses: Vec<Usage>,
    pub ams: std::collections::BTreeSet<&'static str>,
    pub highlight: bool,
    pub normalized_size: bool,
    pub grouped_alignment: bool,
    pub needs_single_token: bool,
    pub constant_powers: Powers,
    pub has_tall_atoms: bool,
}

// Ordinary TeX fences may need fixed() around two powers, one grouped.
// Cache just that evidence for constants, including aliases. Keep their
// spelling and the public source map independent of fence sizing.
#[derive(Clone, Copy, Debug, Default)]
pub(super) struct Powers {
    count: u8,
    grouped: bool,
}

impl Powers {
    pub(super) fn of(value: &str, uses: &[Usage]) -> Self {
        let mut powers = Self {
            count: value.matches('^').take(2).count() as u8,
            grouped: value.contains("^("),
        };
        for usage in uses {
            powers.count = (powers.count + usage.powers.count).min(2);
            powers.grouped |= usage.powers.grouped;
        }
        powers
    }

    fn needs_fixed(self) -> bool {
        self.grouped && self.count == 2
    }
}

#[derive(Clone, Debug)]
pub(super) enum Target {
    Highlight,
    Value,
    PoweredValue(Powers),
    Tall { arity: u8, powers: Powers },
    Unary,
    Inner([usize; 2]),
    Alphabet([usize; 2], String),
    Native([usize; 2], String),
    FixedAbs([usize; 2]),
    ScalableAbs([usize; 2]),
}

impl Translation {
    pub(super) fn constant_target(&self) -> Target {
        if self.constant_powers.count == 0 {
            Target::Value
        } else {
            Target::PoweredValue(self.constant_powers)
        }
    }
}

#[derive(Debug)]
pub(super) struct Usage {
    powers: Powers,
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
    // Preamble declarations have no document scope.
    translate_in(s, parameter, &super::Labels::new(), lookup)
}

pub(super) fn translate_in(
    s: &str,
    parameter: bool,
    labels: &super::Labels<'_>,
    lookup: &mut dyn FnMut(&str) -> Result<Option<Target>, String>,
) -> Result<Translation, String> {
    if s.len() > 4096 {
        return Err("math limit".into());
    }
    let mut p = Formula {
        s,
        at: 0,
        tall_operators: 0,
        inside_abs: false,
        parameter,
        labels,
        lookup,
        out: Translation::default(),
    };
    p.row(End::Formula, 0)?;
    p.out.has_tall_atoms = p.tall_operators != 0;
    Ok(p.out)
}

struct Formula<'s, 'f> {
    s: &'s str,
    at: usize,
    tall_operators: usize,
    inside_abs: bool,
    parameter: bool,
    labels: &'f super::Labels<'f>,
    lookup: &'f mut dyn FnMut(&str) -> Result<Option<Target>, String>,
    out: Translation,
}

#[derive(Default)]
struct Separators {
    comma: bool,
    middle: bool,
}

#[derive(PartialEq)]
enum End {
    Formula,
    Group,
    Brace,
    Argument,
    ArrowLabel,
    Dollar,
    Fence {
        close: &'static str,
        prefix: Option<&'static str>,
    },
    Array(&'static str),
    Aligned,
    Cell,
    ArrayCell,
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
            || (text.starts_with("arrow.")
                || matches!(
                    text,
                    "colon"
                        | "iff"
                        | "implies"
                        | "impliedby"
                        | "comma"
                        | "semicolon"
                        | "bmod"
                        | "bin"
                        | "space"
                        | "thin"
                ))
                && out.ends_with([')', ']', '′'])
            || out.ends_with(['<', '>', '!', ':']) && text.starts_with('=')
            || out.ends_with('=') && text.starts_with(':')
            || out.ends_with(['-', '=']) && text == ">"
            || out.ends_with('|') && text == "|"
        {
            out.push(' ');
        }
        out.push_str(text);
    }

    fn emit_spaced_call(&mut self, name: &str, arg: &str) {
        if self.out.text.ends_with([')', ']', '′']) {
            self.emit(" ");
        }
        self.emit(name);
        self.emit(&format!("({arg})"));
        let rest = self.rest().trim_start();
        if !rest.is_empty()
            && !rest.starts_with([')', ']', '}', ',', '^', '_', '\'', '&'])
            && ![r"\right", r"\rvert", r"\rVert", r"\\", r"\end"]
                .iter()
                .any(|s| rest.starts_with(s))
        {
            self.emit(" ");
        }
    }

    fn array(&mut self, env: &str, depth: usize) -> Result<(), String> {
        self.space();
        if (self.lookup)("end")?.is_none() {
            match env {
                "array"
                    if self.rest().starts_with("{l}")
                        && self
                            .rest()
                            .split_once(r"\end{array}")
                            .is_some_and(|(body, _)| {
                                !body.contains(r"\\[") && !body.contains(r"\hline")
                            }) =>
                {
                    self.at += 3;
                    return self.stacked_rows("stack(", r"\end{array}", depth);
                }
                "array" if self.rest().starts_with('{') => {
                    return self.tabular_math(depth);
                }
                "subarray" if self.consume("{l}") => {
                    return self.stacked_rows("subarray(", r"\end{subarray}", depth);
                }
                "subarray" if self.consume("{c}") => {
                    return self.stacked_rows("substack(", r"\end{subarray}", depth);
                }
                _ => {}
            }
        }
        Err(format!("unsupported environment: {env}"))
    }

    fn stacked_rows(
        &mut self,
        call: &str,
        close: &'static str,
        depth: usize,
    ) -> Result<(), String> {
        self.emit(call);
        loop {
            self.row(End::Array(close), depth + 1)?;
            if self.s[..self.at].ends_with(close) {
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

    // Report a separator at this level only. Commas in a script or
    // function argument do not escape when the caller unwraps a pair.
    fn row(&mut self, end: End, depth: usize) -> Result<Separators, String> {
        let start = self.out.text.len();
        let first_use = self.out.uses.len();
        let mut denominator = None;
        let mut comma = false;
        let mut middle = None;
        loop {
            self.space();
            let done = match end {
                End::Formula => self.rest().is_empty(),
                End::Aligned => self.rest().is_empty() || self.rest().starts_with(r"\\"),
                End::Cell | End::ArrayCell => {
                    self.rest().starts_with('&')
                        || self.rest().starts_with(r"\\")
                        || self.rest().starts_with(r"\end{")
                }
                End::Argument | End::Brace | End::Group => self.consume("}"),
                End::ArrowLabel => self.consume("]"),
                End::Dollar => self.consume("$"),
                End::Fence { close, prefix } => self.close_fence(close, prefix, comma)?,
                End::Array(close) => self.consume(r"\\") || self.consume(close),
            };
            if done {
                if middle == Some(self.out.text.len()) {
                    return Err("empty term after middle delimiter".into());
                }
                if let Some(at) = denominator {
                    if self.out.text.len() == at {
                        return Err("empty denominator".into());
                    }
                    if end != End::Group {
                        self.emit(")");
                    }
                    return Ok(Separators::default());
                }
                return (self.out.text.len() > start
                    || matches!(
                        end,
                        End::Fence {
                            close: ")" | "]",
                            ..
                        }
                    ))
                .then_some(Separators {
                    comma,
                    middle: middle.is_some(),
                })
                .ok_or_else(|| UNSUPPORTED.into());
            }
            // TeX's infix fraction consumes the entire enclosing math list.
            // Insert the function before the numerator already translated.
            // Source spans stay in order, only the output offsets move.
            if !matches!(end, End::Fence { .. } | End::Aligned)
                && (self.rest().starts_with(r"\over")
                    || self.rest().starts_with(r"\choose")
                    || self.rest().starts_with(r"\brack"))
            {
                let op = if self.take_command("over")? {
                    Some("frac(")
                } else if self.take_command("choose")? {
                    self.out.ams.insert("binom");
                    Some("binom(")
                } else if self.take_command("brack")? {
                    self.out.ams.insert("brack");
                    Some("brack(")
                } else {
                    None
                };
                if let Some(op) = op {
                    if denominator.is_some() || self.out.text.len() == start || comma {
                        return Err("ambiguous infix fraction".into());
                    }
                    // A standalone braced group starts with lr(. Its closing
                    // parenthesis can close the fraction directly.
                    let skip = if end == End::Group { 3 } else { 0 };
                    self.out.text.replace_range(start - skip..start, op);
                    for usage in &mut self.out.uses[first_use..] {
                        usage.yu_start += op.len() - skip;
                        usage.yu_end += op.len() - skip;
                    }
                    self.emit(",");
                    denominator = Some(self.out.text.len());
                    continue;
                }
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
                if self.out.text.len() == middle.unwrap_or(start) {
                    return Err("empty term before middle delimiter".into());
                }
                self.emit(" middle(bar) ");
                middle = Some(self.out.text.len());
                continue;
            }
            if self.consume(",") {
                if denominator.is_some()
                    || matches!(end, End::Argument | End::Cell | End::ArrowLabel)
                {
                    // A TeX comma in a brace-delimited argument is a
                    // literal atom, not a Yumark argument separator.
                    self.emit("comma");
                    continue;
                }
                comma = true;
                self.emit(",");
                continue;
            }
            if matches!(end, End::ArrayCell | End::Array(_) | End::Cell) && self.consume(";") {
                // Only the enclosing grid may emit a row separator. A
                // semicolon in a cell retains its math punctuation glue.
                self.emit("semicolon");
                continue;
            }
            // Grouping a literal pair, as in {(x)}y, must not turn it
            // into \left(x\right)y with extra thin glue. Only the sole
            // atom of a group can collide with lr((...)) or lr([...]).
            let grouped_pair = end == End::Group
                && self.out.text.len() == start
                && self.rest().starts_with(['(', '[']);
            self.atom(depth, false)?;
            if grouped_pair
                && self.can_fix_group(start - "lr(".len())
                && (self.out.text[start..].starts_with('(') && self.out.text.ends_with(')')
                    || self.out.text[start..].starts_with('[') && self.out.text.ends_with(']'))
                && self.out.text.len() > start + 2
            {
                self.fix_pair(start - "lr(".len(), first_use, "lr(");
            }
            let (mut lower, mut upper) = (false, false);
            loop {
                self.space();
                if !upper && (self.consume("'") || self.consume("′")) {
                    self.emit("^′");
                    upper = true;
                } else if !lower && self.digit_script(false) {
                    lower = true;
                } else if !upper && self.digit_script(true) {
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

    fn starts_script(rest: &str) -> bool {
        rest.trim_start()
            .starts_with(|c: char| "_^'′⁰¹²³⁴⁵⁶⁷⁸⁹₀₁₂₃₄₅₆₇₈₉".contains(c))
    }

    fn can_fix_group(&self, start: usize) -> bool {
        let Some(rest) = self.rest().trim_start().strip_prefix('}') else {
            return false;
        };
        // A following script belongs to the whole group, not just
        // its closing parenthesis. Keep the group then.
        if Self::starts_script(rest) {
            return false;
        }
        // An operator such as \sin expects the thin space before
        // a grouped argument. Only simplify after a plain variable,
        // an unambiguous separator, or at the start of a row.
        let before = self.out.text[..start].trim_end();
        before.is_empty()
            || before.ends_with(['=', '+', '-', '<', '>', '(', '[', ',', '&', ';'])
            || before
                .rsplit(|c: char| !c.is_alphanumeric())
                .next()
                .is_some_and(|s| s.len() == 1)
    }

    fn digit_script(&mut self, upper: bool) -> bool {
        let digits = if upper {
            "⁰¹²³⁴⁵⁶⁷⁸⁹"
        } else {
            "₀₁₂₃₄₅₆₇₈₉"
        };
        let mut n = 0;
        while let Some(c) = self.rest().chars().next().filter(|c| !c.is_ascii()) {
            let Some(index) = digits.chars().position(|d| c == d) else {
                break;
            };
            if n == 0 {
                self.emit(if upper { "^" } else { "_" });
            }
            self.out.text.push(char::from(b'0' + index as u8));
            self.at += c.len_utf8();
            n += 1;
        }
        n != 0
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
            self.row(End::Argument, depth).map(|_| ())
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
                self.row(End::Group, depth + 1)?;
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
            // A question mark is an upright ordinary glyph in TeX, including
            // when used as the annotation of an equality.
            '?' => self.emit(r#""?""#),
            '*' => self.emit("∗"),
            '/' => self.emit("slash"),
            '−' => self.emit("-"),
            'α'..='ω'
            | 'Α'..='Ρ'
            | 'Σ'..='Ω'
            | 'ϵ'
            | 'ϕ'
            | 'ϑ'
            | 'ϱ'
            | 'ϰ'
            | 'ϖ'
            | '≤'
            | '≥'
            | '≠'
            | '≡'
            | '→'
            | '←'
            | '↔'
            | '⇒'
            | '⇐'
            | '⇔'
            | '∞'
            | '∈'
            | '∉'
            | '∂'
            | '×'
            | '±'
            | '…'
            | '⋯'
            | '⋅'
            | '∇'
            | '⊂'
            | '⊆'
            | '⊃'
            | '⊇'
            | '∪'
            | '∩'
            | '∅'
            | '∃'
            | '∀'
            | '≈'
            | '∼'
            | '∘'
            | '∗' => self.emit(&s[..c.len_utf8()]),
            '，' => self.emit("\"，\""),
            _ => return Err(format!("unsupported syntax: {c}")),
        }
        Ok(())
    }

    // Only validated handles can become string arguments. Never copy a
    // TeX key or an expression supplied by a macro into executable source.
    fn reference(&mut self, name: &str, text: bool) -> Result<(), String> {
        let plain = name == "ref" && self.consume("*");
        let (key, tail) =
            super::scan::group(self.rest(), '{', '}').ok_or("invalid formula reference")?;
        let id = self
            .labels
            .get(key)
            .and_then(Option::as_ref)
            .ok_or("unresolved formula reference")?;
        self.at = self.s.len() - tail.len();
        self.out.references.insert(id.clone());
        let op = match name {
            "eqref" => "eqnum",
            _ if plain => "refnum_plain",
            _ => "refnum",
        };
        if self.out.text.ends_with(char::is_alphanumeric) || self.out.text.ends_with('"') {
            self.emit(" ");
        }
        let mode = if text && name == "ref" {
            "text=true, "
        } else {
            ""
        };
        self.emit(&format!(r#"\{op}({mode}"{id}")"#));
        if tail.trim_start().starts_with(char::is_alphanumeric) {
            self.emit(" ");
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
                '|' if !single && self.infix_bar(start) => self.emit("‖"),
                '{' | '|' if !single => return self.fence(&self.s[start..self.at], None, depth),
                ',' => self.emit("thin"),
                ':' | '>' => self.emit("med"),
                ';' => self.emit("thick"),
                '!' => self.emit("negthin"),
                '#' => self.emit("hash"),
                '&' | '_' | '$' => self.emit(&format!(r#""{c}""#)),
                ' ' | '\n' => self.emit("space"),
                '\r' if self.consume("\n") => self.emit("space"),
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
                    powers: Powers::default(),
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
            let mut powers = Powers::default();
            let (callee, arity, inner) = match target {
                Target::FixedAbs(span) | Target::ScalableAbs(span) => {
                    native = Some(span);
                    ("abs".into(), 1, None)
                }
                Target::Native(span, ref name) => {
                    native = Some(span);
                    (name.clone(), 1, None)
                }
                Target::Value | Target::PoweredValue(_) => {
                    if let Target::PoweredValue(summary) = target {
                        powers = summary;
                    }
                    (super::macro_name(name, 0), 0, None)
                }
                Target::Tall {
                    arity,
                    powers: summary,
                } => {
                    self.tall_operators += 1;
                    powers = summary;
                    (super::macro_name(name, arity), usize::from(arity), None)
                }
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
            let site = self.out.uses.len();
            self.out.uses.push(Usage {
                powers,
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
                    let operators = self.tall_operators;
                    let inside_abs = self.inside_abs;
                    self.inside_abs |= callee == "abs";
                    self.arguments(arity, depth, command)?;
                    self.inside_abs = inside_abs;
                    if matches!(target, Target::FixedAbs(_))
                        && self.needs_fixed(&self.out.text[yu_end + 1..], operators, true, site + 1)
                    {
                        let start = self.out.uses[site].yu_start;
                        self.fix_pair(start, site + 1, "abs(");
                        self.out.uses[site].yu_end = start + "fixed".len();
                    } else if matches!(target, Target::ScalableAbs(_)) {
                        let start = self.out.uses[site].yu_start;
                        self.wrap_pair(start, site + 1, "abs(", "lr");
                        self.out.uses[site].yu_end = start + "lr".len();
                    }
                }
            }
            return Ok(());
        }
        if !single && name == "Vert" && self.matching_bar(name) {
            return self.fence(command, None, depth);
        }
        // fontmath.ltx gives both binary triangles the same symbol slot
        // as \triangle. The ordinary triangle itself keeps its class.
        if !single && name == "mathbin" || matches!(name, "bigtriangleup" | "varbigtriangleup") {
            self.emit("bin");
            if name == "mathbin" {
                self.arguments(1, depth, command)?;
            } else {
                self.emit("(△)");
            }
            let right = self.rest().trim_start();
            if !single
                && (right.starts_with(char::is_alphanumeric) || right.starts_with(['(', '[']))
            {
                self.emit(" ");
            }
            return Ok(());
        }
        if let Some(value) = symbols::atom(name) {
            // Count large operators before converting the glyphs to
            // Yumark names. Even a single-token accent can hide one,
            // as in (\widehat\bigoplus_i E_i).
            if matches!(
                value,
                "sum"
                    | "product"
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
            ) || value == "integral"
                || value.starts_with("integral.")
                || matches!(
                    value,
                    "varprojlim" | "varinjlim" | "varlimsup" | "varliminf"
                )
                || value.starts_with("limits(") && self.rest().trim_start().starts_with(['_', '^'])
            {
                self.tall_operators += 1;
            }
            self.emit(value);
            return Ok(());
        }
        if single {
            return Err(format!("unsupported argument: {command}"));
        }
        if matches!(name, "ref" | "eqref") {
            return self.reference(name, false);
        }
        if let Some(import) = match name {
            "pmod" => Some("pmod"),
            "pod" => Some("pod"),
            "mod" => Some("modulo"),
            _ => None,
        } {
            self.out.ams.insert(import);
            return self.call(import, 1, depth, command);
        }
        const AMS: [&str; 7] = [
            "dfrac", "tfrac", "binom", "dbinom", "tbinom", "overset", "underset",
        ];
        if let Some(&import) = AMS.iter().find(|&&f| f == name) {
            self.out.ams.insert(import);
            return self.call(import, 2, depth, command);
        }
        const ACCENTS: [&str; 9] = [
            "check", "acute", "grave", "dot", "ddot", "dddot", "ddddot", "breve", "mathring",
        ];
        if let Some(&accent) = ACCENTS.iter().find(|&&f| f == name) {
            let import = if accent == "mathring" { "ring" } else { accent };
            self.out.ams.insert(import);
            return self.call(import, 1, depth, command);
        }
        match name {
            "substack" => {
                self.space();
                if !self.consume("{") {
                    return Err("expected substack rows".into());
                }
                self.stacked_rows("substack(", "}", depth)?;
            }
            "not" => self.negated_relation()?,
            "hspace" => {
                let (arg, tail) =
                    super::scan::group(self.rest(), '{', '}').ok_or("expected horizontal space")?;
                let gap = yu_syntax::yumark_array::Gap::parse_horizontal(arg)
                    .ok_or("unsupported horizontal space")?;
                self.at = self.s.len() - tail.len();
                self.emit_spaced_call("hspace", &gap.length(true));
            }
            "frac" => self.call("frac", 2, depth, command)?,
            "vec" => self.call("arrow", 1, depth, command)?,
            "sqrt" | "overline" | "underline" | "hat" | "tilde" | "widehat" | "widetilde"
            | "bar" | "boxed" | "cancel" => self.call(name, 1, depth, command)?,
            "text" => self.text(depth)?,
            "lbrace" => self.fence(r"\{", None, depth)?,
            "lvert" | "lVert" | "langle" | "lfloor" | "lceil" => {
                self.fence(command, None, depth)?
            }
            "xrightarrow" | "xleftarrow" | "xmapsto" | "underbrace" | "overbrace" => {
                self.annotation(name, depth)?
            }
            "bigm" | "Bigm" | "biggm" | "Biggm" | "mathrel" | "mathopen" | "mathclose"
            | "mathord" => self.sized_atom(name)?,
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

    fn negated_relation(&mut self) -> Result<(), String> {
        self.space();
        if self.consume("=") {
            self.emit("≠");
            return Ok(());
        }
        for (command, symbol) in [
            ("in", "∉"),
            ("Rightarrow", "⇏"),
            ("Leftarrow", "⇍"),
            ("Leftrightarrow", "⇎"),
            ("longrightarrow", "arrow.r.long.not"),
            ("longleftarrow", "arrow.l.long.not"),
            ("longleftrightarrow", "arrow.l.r.long.not"),
            ("Longrightarrow", "arrow.r.double.long.not"),
            ("Longleftarrow", "arrow.l.double.long.not"),
            ("Longleftrightarrow", "arrow.l.r.double.long.not"),
        ] {
            if self.take_command(command)? {
                self.emit(symbol);
                return Ok(());
            }
        }
        Err("unsupported negated relation".into())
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
