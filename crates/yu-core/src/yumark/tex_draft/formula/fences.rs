use super::{End, Formula, Powers};

impl Formula<'_, '_> {
    /// A single \| between two terms (e.g. D(P\|Q)) is a double bar.
    /// The next norm outside these parentheses is not its closing fence.
    /// Prefer a paired norm wherever both interpretations are possible.
    pub(super) fn infix_bar(&self, start: usize) -> bool {
        let left = self.s[..start].trim_end();
        let signed_index = ["_+", "_-", "^+", "^-", "_*", "^*"]
            .iter()
            .any(|tail| left.ends_with(tail));
        if !signed_index
            && !left.ends_with(|c: char| {
                c.is_alphanumeric() || matches!(c, ')' | ']' | '}' | '\'' | '′')
            })
        {
            return false;
        }
        let rest = self.rest().trim_start();
        if rest.is_empty() || rest.starts_with([')', ']', '}', ',', ';', '=', '&', '^', '_']) {
            return false;
        }
        !self.matching_bar("|")
    }

    // The exporter spells ordinary double bars as \Vert. Recognize
    // the pair again on import, but keep unpaired symbols (including
    // a bar in D(P\Vert Q)) available to the ordinary symbol table.
    pub(super) fn matching_bar(&self, name: &str) -> bool {
        let rest = self.rest().trim_start();
        let mut depth = 0;
        let mut chars = rest.chars();
        while let Some(c) = chars.next() {
            match c {
                '\\' => {
                    if depth == 0
                        && let Some(tail) = chars.as_str().strip_prefix(name)
                        && (name == "|" || !tail.starts_with(|c: char| c.is_ascii_alphabetic()))
                    {
                        return chars.as_str().len() + 1 < rest.len();
                    }
                    if chars.next() == Some('\\') && depth == 0 {
                        break;
                    }
                }
                '(' | '[' | '{' => depth += 1,
                ')' | ']' | '}' if depth == 0 => break,
                ')' | ']' | '}' => depth -= 1,
                '&' if depth == 0 => break,
                _ => (),
            }
        }
        false
    }

    // A single sized atom can be an opener or closer in another cell.
    // Require exactly one delimiter and keep its TeX math class.
    pub(super) fn sized_atom(&mut self, name: &str) -> Result<(), String> {
        self.space();
        let wrapped = name.starts_with("math");
        let size = if wrapped {
            if !self.consume("{") {
                return Err("expected a braced delimiter".into());
            }
            self.space();
            let mut found = None;
            for size in ["big", "Big", "bigg", "Bigg"] {
                if self.take_command(size)? {
                    found = Some(size);
                    break;
                }
            }
            self.space();
            found.ok_or("unsupported delimiter size")?
        } else {
            name.strip_suffix('m').ok_or("expected a delimiter size")?
        };
        let atom = match name {
            "mathopen" if self.consume("(") => "paren.l",
            "mathclose" if self.consume(")") => "paren.r",
            "mathopen" if self.consume("[") => "bracket.l",
            "mathclose" if self.consume("]") => "bracket.r",
            "mathopen" if self.take_command("{")? || self.take_command("lbrace")? => "brace.l",
            "mathclose" if self.take_command("}")? || self.take_command("rbrace")? => "brace.r",
            "mathopen" if self.take_command("langle")? => "angle.l",
            "mathclose" if self.take_command("rangle")? => "angle.r",
            "mathopen" if self.take_command("lfloor")? => "floor.l",
            "mathclose" if self.take_command("rfloor")? => "floor.r",
            "mathopen" if self.take_command("lceil")? => "ceil.l",
            "mathclose" if self.take_command("rceil")? => "ceil.r",
            "mathord" if self.consume("/") => "slash",
            "mathord" if self.consume("|") || self.take_command("vert")? => "bar",
            "mathord" if self.take_command("|")? || self.take_command("Vert")? => "norm",
            "mathrel" | "bigm" | "Bigm" | "biggm" | "Biggm"
                if self.consume("|") || self.take_command("vert")? =>
            {
                "mid"
            }
            _ => return Err("unsupported sized delimiter".into()),
        };
        if wrapped {
            self.space();
            if !self.consume("}") {
                return Err("unsupported compound delimiter".into());
            }
        }
        self.emit_sized_atom(size, atom);
        Ok(())
    }

    fn emit_sized_atom(&mut self, size: &str, atom: &str) {
        if self.out.text.ends_with([')', ']', '′']) {
            self.emit(" ");
        }
        self.emit(size);
        self.emit(&format!("({atom})"));
        let rest = self.rest().trim_start();
        if !rest.is_empty()
            && !rest.starts_with([')', ']', '}', ',', '^', '_', '\'', '&'])
            && ![r"\right", r"\rvert", r"\rVert", r"\\", r"\end"]
                .iter()
                .any(|s| rest.starts_with(s))
        {
            self.emit(" ");
        }
        self.tall_operators += 1;
    }

    // The target derives fence sizes from the contents. Match both the
    // TeX size and delimiter before recording that normalization.
    pub(super) fn sized_fence(&mut self, name: &str, depth: usize) -> Result<(), String> {
        let prefix = match name {
            "left" => "right",
            "big" => "big",
            "Big" => "Big",
            "bigg" => "bigg",
            "Bigg" => "Bigg",
            "bigl" => "bigr",
            "Bigl" => "Bigr",
            "biggl" => "biggr",
            "Biggl" => "Biggr",
            _ => unreachable!(),
        };
        self.space();
        if name == "left" && self.consume(".") {
            self.space();
            if !self.take_command("begin")? {
                // The missing left delimiter still fixes the scope of
                // the evaluation bar, including nested \left ... \right.
                self.emit("lr(");
                let parts = self.row(
                    End::Fence {
                        close: "|",
                        prefix: Some("right"),
                    },
                    depth + 1,
                )?;
                if parts.middle {
                    return Err("middle delimiter needs a visible pair".into());
                }
                self.emit(" |)");
                return Ok(());
            }
            self.space();
            if self.consume("{aligned}") {
                self.grid_rows("aligned", "rcases", depth)?;
            } else if self.consume("{array}") {
                self.space();
                if !self.consume("{l}") {
                    return Err("unsupported right-braced array alignment".into());
                }
                self.grid_rows("array", "rcases", depth)?;
            } else {
                return Err("unsupported right-braced environment".into());
            }
            self.space();
            if self.take_command("right")? {
                self.space();
                if self.take_command("}")? || self.take_command("rbrace")? {
                    return Ok(());
                }
            }
            return Err("expected closing right brace".into());
        }
        for open in [
            "(", "[", "|", r"\{", r"\|", r"\lvert", r"\lVert", r"\vert", r"\Vert", r"\langle",
            r"\lfloor", r"\lceil",
        ] {
            if self.take_delimiter(open)? {
                self.fence(open, Some(prefix), depth)?;
                return Ok(());
            }
        }
        Err(format!("unsupported delimiter after \\{name}"))
    }

    pub(super) fn fence(
        &mut self,
        open: &str,
        prefix: Option<&'static str>,
        depth: usize,
    ) -> Result<(), String> {
        let (close, left, right) = match open {
            "(" => (")", "(", ")"),
            "[" => ("]", "[", "]"),
            r"\{" => (r"\}", "lr(brace.l ", " brace.r)"),
            r"\lVert" => (r"\rVert", "lr(|| ", " ||)"),
            r"\lvert" => (r"\rvert", "abs(", ")"),
            r"\langle" => (r"\rangle", "lr(⟨", "⟩)"),
            r"\lfloor" => (r"\rfloor", "lr(⌊", "⌋)"),
            r"\lceil" => (r"\rceil", "lr(⌈", "⌉)"),
            r"\|" => (r"\|", "lr(|| ", " ||)"),
            r"\Vert" => (r"\Vert", "lr(|| ", " ||)"),
            r"\vert" => (r"\vert", "abs(", ")"),
            "|" => ("|", "abs(", ")"),
            _ => unreachable!(),
        };
        // A fixed absolute value must keep the manually sized marks
        // inside it, even if their own contents are short. The matching
        // TeX closer still has to agree with the opener and size.
        if let Some(size) = prefix.filter(|&name| name != "right") {
            if self.inside_abs {
                let size = size.strip_suffix('r').unwrap_or(size);
                let (l, r) = match open {
                    "(" => ("paren.l", "paren.r"),
                    "[" => ("bracket.l", "bracket.r"),
                    r"\{" => ("brace.l", "brace.r"),
                    r"\langle" => ("angle.l", "angle.r"),
                    r"\lfloor" => ("floor.l", "floor.r"),
                    r"\lceil" => ("ceil.l", "ceil.r"),
                    _ if left == "abs(" => ("bar", "bar"),
                    _ => ("norm", "norm"),
                };
                self.emit_sized_atom(size, l);
                self.row(End::Fence { close, prefix }, depth + 1)?;
                let r = match self.s[..self.at].as_bytes().last() {
                    Some(b')') => "paren.r",
                    Some(b']') => "bracket.r",
                    _ => r,
                };
                self.emit_sized_atom(size, r);
                return Ok(());
            }
            self.out.normalized_size = true;
        }
        // A literal parenthesis after a named symbol must not turn that
        // symbol into a function call. Generated calls emit their own '('.
        if open == "("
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
        let first_use = self.out.uses.len();
        self.emit(left);
        let start = self.out.text.len() - left.len();
        let body = self.out.text.len();
        let operators_before = self.tall_operators;
        let inside_abs = self.inside_abs;
        self.inside_abs |= left == "abs(";
        let parts = self.row(End::Fence { close, prefix }, depth + 1)?;
        self.inside_abs = inside_abs;
        // Ordinary TeX marks stay on the baseline even around a tall
        // fraction or an iterated power. Keep short calls as f(x), and
        // reserve explicit fixed pairs for content that would grow.
        let value = &self.out.text[body..];
        // Literal bars are ordinary TeX atoms, so the placeholder dot
        // retains both binary spaces. Explicit l/r delimiters stay paired.
        if prefix.is_none()
            && matches!(open, "|" | r"\vert" | r"\|" | r"\Vert")
            && matches!(value, "dot" | "⋅")
        {
            let bar = if matches!(open, "|" | r"\vert") {
                "|"
            } else {
                "||"
            };
            self.out.text.replace_range(start..body, &format!("{bar} "));
            self.emit(" ");
            self.emit(bar);
            return Ok(());
        }
        // \| is an ordinary atom. When a script owns the closing bar
        // the two bars cannot stretch around a large operator. Keeping
        // them literal preserves the thin space in \|\sum_i |x_i|\|_p.
        // Single bars in the body cannot close a double bar. Nested
        // double bars and argument separators still need their scope.
        let ordinary_norm = prefix.is_none() && matches!(open, r"\|" | r"\Vert");
        let scripted = ordinary_norm && self.rest().trim_start().starts_with(['_', '^']);
        let operators = if scripted {
            self.tall_operators
        } else {
            operators_before
        };
        let bars = left == "abs(" || left == "lr(|| ";
        // Even a short \max\{x\} differs from \max\left\{x\right\}:
        // the ordinary opening brace suppresses the operator's thin space.
        let fixed = prefix.is_none()
            && (open == r"\{" || self.needs_fixed(value, operators, bars, first_use));
        if ordinary_norm
            && (!fixed || scripted && value == r"\arg;")
            && !parts.comma
            && !value.contains(if scripted { "||" } else { "|" })
        {
            let bar = if self.out.text[..start].ends_with('|') {
                " || "
            } else {
                "|| "
            };
            self.out.text.replace_range(start..body, bar);
            let removed = left.len() - bar.len();
            for usage in &mut self.out.uses[first_use..] {
                usage.yu_start -= removed;
                usage.yu_end -= removed;
            }
            self.emit(" ||");
            return Ok(());
        }
        // In \left(x\right)^2 the whole pair is the script nucleus.
        // This matters even for a single letter. A plain (x)^2 keeps
        // the script on the closing character.
        // Grouped superscripts can reduce to single MathML glyphs
        // (e.g. a blackboard letter). The automatic height heuristic
        // cannot distinguish those from a sum of simple squares. Keep
        // the explicit counterpart of fixed() for such products.
        // After an ordinary atom (including a subscripted variable)
        // f(...) is a tight call. TeX's explicit \left(...) pair is
        // Inner instead, with thin glue even when it stays short.
        let preceding = self.out.text[..start].trim_end();
        // A value macro ends in a semicolon. Only a recorded call
        // immediately before the delimiter counts as an operand.
        let follows_macro = preceding.strip_suffix(';').is_some_and(|head| {
            self.out.uses[..first_use]
                .last()
                .is_some_and(|site| site.yu_end == head.len())
        });
        let explicit_pair = prefix == Some("right")
            && matches!(open, "(" | "[")
            && self.s[..self.at].ends_with(close)
            && (Self::starts_script(self.rest())
                || Powers::of(value, &self.out.uses[first_use..]).needs_fixed()
                || follows_macro
                || preceding.ends_with(char::is_alphanumeric)
                || preceding.ends_with([')', ']', '′']));
        // Intervals may use a closing bracket different from the opener.
        if matches!(close, ")" | "]") {
            self.emit(if self.s[..self.at].ends_with(']') {
                "]"
            } else {
                ")"
            });
        } else {
            self.emit(right);
        }
        // lr(|| ... ||) explicitly requests a scalable norm. Keep
        // paired \lVert ... \rVert at character height. Raw \| pairs
        // that need a wrapper for commas or nested bars stay short too.
        if fixed || prefix.is_none() && left == "lr(|| " {
            self.fix_pair(start, first_use, left);
        } else if explicit_pair
            || parts.middle && !left.starts_with("lr(")
            // Even a short \left| ... \right| has Inner spacing, unlike
            // \lvert ... \rvert after \sup or an integral.
            || prefix == Some("right") && left == "abs("
        {
            self.wrap_pair(start, first_use, left, "lr");
        }
        Ok(())
    }

    pub(super) fn needs_fixed(
        &self,
        value: &str,
        operators: usize,
        bars: bool,
        first_use: usize,
    ) -> bool {
        // The body of a named norm can receive a tall argument later.
        // A direct \abs alias can make this decision at the call site.
        (bars && self.parameter && value.contains(r"\arg;"))
            || [
                "frac(",
                // Binomials also contain a stacked fraction. Only
                // their own delimiters scale in (\binom{n}{k}).
                "binom(",
                "brack(",
                "sqrt(",
                "root(",
                "overline(",
                "underline(",
                "overbrace(",
                "underbrace(",
                "overset(",
                "underset(",
                "boxed(",
                "cancel(",
                "substack(",
                "matrix(",
                "array(",
            ]
            .iter()
            .any(|s| value.contains(s))
            || self.tall_operators != operators
            || Powers::of(value, &self.out.uses[first_use..]).needs_fixed()
    }

    // Shift only the nested macro sites. A direct alias has its own
    // site at the callee, before the opening parenthesis.
    pub(super) fn fix_pair(&mut self, start: usize, first_use: usize, left: &str) {
        self.wrap_pair(start, first_use, left, "fixed");
    }

    pub(super) fn wrap_pair(&mut self, start: usize, first_use: usize, left: &str, name: &str) {
        let gap = self.out.text[..start].ends_with(char::is_alphanumeric);
        let (skip, prefix, suffix) = if left == "abs(" {
            (4, format!("{name}(| "), " |)")
        } else if left.starts_with("lr(") {
            (3, format!("{name}("), "")
        } else {
            (0, format!("{name}("), ")")
        };
        let prefix = if gap { format!(" {prefix}") } else { prefix };
        self.out.text.replace_range(start..start + skip, &prefix);
        for usage in &mut self.out.uses[first_use..] {
            usage.yu_start += prefix.len() - skip;
            usage.yu_end += prefix.len() - skip;
        }
        if left == "abs(" {
            self.out.text.pop();
        }
        self.out.text.push_str(suffix);
    }

    pub(super) fn close_fence(
        &mut self,
        close: &str,
        prefix: Option<&str>,
        comma: bool,
    ) -> Result<bool, String> {
        if self.rest().is_empty() {
            return Err(format!("missing delimiter: {close}"));
        }
        let saved = self.at;
        if let Some(name) = prefix {
            if !self.take_command(name)? {
                return Ok(false);
            }
            self.space();
        }
        let closed = self.take_delimiter(close)?
            || close == "|"
                && prefix == Some("right")
                && (self.take_command("rvert")? || self.take_command("vert")?)
            || comma && (close == ")" && self.consume("]") || close == "]" && self.consume(")"));
        if !closed && matches!(prefix, Some("big" | "Big" | "bigg" | "Bigg")) {
            // Symmetric sizing commands can open a nested pair as well.
            self.at = saved;
            return Ok(false);
        }
        if prefix.is_some() && !closed {
            return Err(format!("expected delimiter: {close}"));
        }
        Ok(closed)
    }

    fn take_delimiter(&mut self, s: &str) -> Result<bool, String> {
        match s.strip_prefix('\\') {
            Some("{") => Ok(self.take_command("{")? || self.take_command("lbrace")?),
            Some("}") => Ok(self.take_command("}")? || self.take_command("rbrace")?),
            Some(name) => self.take_command(name),
            None => Ok(self.consume(s)),
        }
    }

    pub(super) fn take_command(&mut self, name: &str) -> Result<bool, String> {
        if let Some(tail) = self
            .rest()
            .strip_prefix('\\')
            .and_then(|s| s.strip_prefix(name))
            && (!name.ends_with(|c: char| c.is_ascii_alphabetic())
                || !tail.starts_with(|c: char| c.is_ascii_alphabetic()))
        {
            if (self.lookup)(name)?.is_some() {
                return Err(format!("shadowed delimiter: \\{name}"));
            }
            self.at += 1 + name.len();
            Ok(true)
        } else {
            Ok(false)
        }
    }
}
