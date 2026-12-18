//! Dollar delimiters belong to executable documents and expression
//! quotations. Embedded Yulang calls use the existing argument parser.
use super::*;
use SyntaxKind as K;

#[derive(Clone, Copy)]
struct Bounds {
    end: usize,
    outer: Option<u8>,
    display: bool,
}

impl<S: Sink> Parser<'_, '_, '_, S>
where
    S::Checkpoint: 'static,
{
    pub(super) fn math(&mut self, end: usize, outer: Option<u8>) {
        let start = self.position;
        let display = self.source[start..end].starts_with("$$");
        let delimiter = if display { "$$" } else { "$" };
        let b = Bounds {
            end,
            outer,
            display,
        };
        self.emit_token(
            K::MathDelimiter,
            self.position..self.position + delimiter.len(),
        );
        // Only a complete opening line selects grouped numbering. Keep
        // a colon in the first expression (including $$:x$$) as math.
        if display
            && self.source[self.position..end].starts_with(':')
            && self.source[..start]
                .trim_end_matches([' ', '\t'])
                .as_bytes()
                .last()
                .is_none_or(|b| matches!(b, b'\r' | b'\n'))
        {
            let branches = self.source[self.position..end].starts_with("::");
            let name = self.position + if branches { 2 } else { 1 };
            let stop = identifier_end(self.source, name, end);
            if self.source[stop..end]
                .trim_start_matches([' ', '\t'])
                .starts_with(['\r', '\n'])
            {
                self.emit_token(
                    if branches { K::ColonColon } else { K::Colon },
                    self.position..name,
                );
                if name < stop {
                    self.emit_token(K::Identifier, name..stop);
                }
            }
        }
        self.sink.enter(K::MathBody);
        self.math_items(b, false, false);
        self.sink.exit();
        if self.source[self.position..end].starts_with(delimiter) {
            self.emit_token(
                K::MathDelimiter,
                self.position..self.position + delimiter.len(),
            );
        } else {
            self.missing(
                RecoveryOwner::InlineReference,
                RecoverySlot::ClosingDelimiter,
                self.position,
            );
        }
    }

    fn math_items(&mut self, b: Bounds, group: bool, argument: bool) {
        let guard = crate::nesting::Guard::enter();
        if guard.exhausted() {
            self.recover_nesting_until(b.end);
            return;
        }
        while self.position < b.end {
            let start = self.position;
            let s = &self.source[start..b.end];
            let ch = s.chars().next().unwrap();
            if ch == '$'
                || Some(s.as_bytes()[0]) == b.outer
                || !b.display && matches!(ch, '\n' | '\r')
                || group && ch == ')'
                || argument && ch == ','
            {
                break;
            }
            if ch == '/' && self.comment(b.end, true) {
                continue;
            }
            if ch == '(' {
                self.sink.enter(K::MathGroup);
                self.emit_token(K::LParen, start..start + 1);
                self.math_items(b, true, false);
                self.math_close(b);
                self.sink.exit();
                continue;
            }
            if ch == '\\' && s[1..].chars().next().is_some_and(identifier_start) {
                self.parse_inline_reference(b.end, b.display);
                continue;
            }
            let mut len = ch.len_utf8();
            let mut kind = K::MathSymbol;
            if ch == '"' {
                let tail = &s[1..];
                let stop = tail.find(['"', '\n', '\r']).unwrap_or(tail.len());
                if tail[stop..].starts_with('"') {
                    len = stop + 2;
                } else {
                    kind = K::Error;
                }
            } else if ch.is_alphabetic() {
                len = s.find(|c: char| !c.is_alphanumeric()).unwrap_or(s.len());
                let name = &s[..len];
                if len > ch.len_utf8()
                    && s[len..].starts_with('(')
                    && !matches!(
                        name,
                        "frac"
                            | "sqrt"
                            | "hat"
                            | "tilde"
                            | "arrow"
                            | "overline"
                            | "underline"
                            | "abs"
                            | "lr"
                            | "mat"
                            | "bmat"
                            | "Bmat"
                            | "vmat"
                            | "Vmat"
                            | "matrix"
                            | "cases"
                            | "multline"
                            | "gather"
                            | "underbrace"
                            | "overbrace"
                            | "xrightarrow"
                            | "xleftarrow"
                            | "op"
                            | "limits"
                            | "sin"
                            | "cos"
                            | "tan"
                            | "log"
                            | "lim"
                            | "exp"
                            | "max"
                            | "min"
                    )
                {
                    self.math_call(b, len);
                    continue;
                }
            } else if ch.is_ascii_digit() {
                len = s.bytes().take_while(u8::is_ascii_digit).count();
            } else if ch.is_whitespace() {
                kind = K::Whitespace;
            } else if ["<=", ">=", "!=", "->", "=>", "||", "\\$"]
                .iter()
                .any(|op| s.starts_with(op))
            {
                len = 2;
            }
            if ch == ')' || kind == K::Error {
                self.sink.enter(K::Error);
                self.emit_token(K::MathSymbol, start..start + len);
                self.sink.exit();
            } else {
                self.emit_token(kind, start..start + len);
            }
        }
    }

    fn math_close(&mut self, b: Bounds) {
        if self.source[self.position..b.end].starts_with(')') {
            self.emit_token(K::RParen, self.position..self.position + 1);
        } else {
            self.missing(
                RecoveryOwner::InlineReference,
                RecoverySlot::ClosingDelimiter,
                self.position,
            );
        }
    }

    // Unescaped multi-letter calls have mathematical arguments. Each
    // argument is an independent typed math expression at its original site.
    fn math_call(&mut self, b: Bounds, len: usize) {
        self.sink.enter(K::YmInlineRef);
        self.emit_token(K::Identifier, self.position..self.position + len);
        self.sink.enter(K::YmYulangArgs);
        self.emit_token(K::LParen, self.position..self.position + 1);
        if !self.source[self.position..b.end].starts_with(')') {
            loop {
                self.sink.enter(K::OperatorChain);
                self.sink.enter(K::InlineMathExpression);
                self.sink.enter(K::MathBody);
                self.math_items(b, true, true);
                self.sink.exit();
                self.sink.exit();
                self.sink.exit();
                if !self.source[self.position..b.end].starts_with(',') {
                    break;
                }
                self.emit_token(K::Comma, self.position..self.position + 1);
            }
        }
        self.math_close(b);
        self.sink.exit();
        self.sink.exit();
    }
}
