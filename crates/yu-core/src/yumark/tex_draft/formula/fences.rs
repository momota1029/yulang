use super::{End, Formula};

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
        let mut depth = 0;
        let mut chars = rest.chars();
        while let Some(c) = chars.next() {
            match c {
                '\\' => match chars.next() {
                    Some('|') if depth == 0 => return false,
                    Some('\\') if depth == 0 => break,
                    _ => (),
                },
                '(' | '[' | '{' => depth += 1,
                ')' | ']' | '}' if depth == 0 => break,
                ')' | ']' | '}' => depth -= 1,
                '&' if depth == 0 => break,
                _ => (),
            }
        }
        true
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
        for open in [
            "(", "[", "|", r"\{", r"\|", r"\lvert", r"\lVert", r"\vert", r"\Vert", r"\langle",
            r"\lfloor", r"\lceil",
        ] {
            if self.take_delimiter(open)? {
                self.fence(open, Some(prefix), depth)?;
                self.out.normalized_size |= name != "left";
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
        self.emit(left);
        self.row(End::Fence { close, prefix }, depth + 1)?;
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
        Ok(())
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
        if let Some(name) = s.strip_prefix('\\') {
            self.take_command(name)
        } else {
            Ok(self.consume(s))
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
