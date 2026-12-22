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

    // Report commas only at this level. An argument separator, a quoted
    // comma and the contents of a nested group do not make an interval.
    fn math_items(&mut self, b: Bounds, group: bool, argument: bool) -> bool {
        let guard = crate::nesting::Guard::enter();
        if guard.exhausted() {
            self.recover_nesting_until(b.end);
            return false;
        }
        let mut comma = false;
        let mut builtin = false;
        while self.position < b.end {
            let start = self.position;
            let s = &self.source[start..b.end];
            let ch = s.chars().next().unwrap();
            if ch == '$'
                || Some(s.as_bytes()[0]) == b.outer
                || !b.display && matches!(ch, '\n' | '\r')
                || group && matches!(ch, ')' | ']')
                || argument && ch == ','
            {
                break;
            }
            if ch == '/' && self.comment(b.end, true) {
                continue;
            }
            let follows_builtin = builtin;
            if !ch.is_whitespace() {
                builtin = false;
            }
            comma |= ch == ',';
            if matches!(ch, '(' | '[') {
                self.sink.enter(K::MathGroup);
                let (open, close) = if ch == '[' {
                    (K::LBracket, b']')
                } else {
                    (K::LParen, b')')
                };
                self.emit_token(open, start..start + 1);
                let direct_comma = self.math_items(b, true, false);
                let call = ch == '(' && follows_builtin;
                self.math_close(b, close, direct_comma && !call);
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
                // Early imports joined a styled variable to the name of
                // the next symbol (𝑿in, 𝒗angle.l). Recover both source
                // ranges without chopping up ordinary names or calls.
                if matches!(ch, '\u{1d400}'..='\u{1d7ff}')
                    && len > ch.len_utf8()
                    && !s[len..].starts_with('(')
                {
                    let suffix = &s[ch.len_utf8()..];
                    let first = len - ch.len_utf8();
                    if crate::yumark_math_symbol(&suffix[..first]).is_some()
                        || super::super::math_symbols::dotted(suffix, first).is_some()
                    {
                        self.emit_token(K::MathSymbol, start..start + ch.len_utf8());
                        continue;
                    }
                }
                let name = &s[..len];
                if let Some(end) = super::super::math_symbols::dotted(s, len) {
                    self.emit_token(K::MathSymbol, start..start + end);
                    continue;
                }
                builtin = matches!(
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
                        | "bold"
                        | "tilde"
                        | "arrow"
                        | "overline"
                        | "underline"
                        | "abs"
                        | "lr"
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
                        | "cases"
                        | "stack"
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
                        | "exp"
                        | "max"
                        | "min"
                );
                if len > ch.len_utf8() && s[len..].starts_with('(') && !builtin {
                    self.math_call(b, len);
                    continue;
                }
            } else if ch.is_ascii_digit() {
                len = s.bytes().take_while(u8::is_ascii_digit).count();
            } else if ch.is_whitespace() {
                kind = K::Whitespace;
            } else if s.starts_with("<->") || s.starts_with("<=>") {
                len = 3;
            } else if [":=", "=:", "<=", ">=", "!=", "->", "=>", "||", "\\$"]
                .iter()
                .any(|op| s.starts_with(op))
            {
                len = 2;
            }
            if matches!(ch, ')' | ']') || kind == K::Error {
                self.sink.enter(K::Error);
                self.emit_token(K::MathSymbol, start..start + len);
                self.sink.exit();
            } else {
                self.emit_token(kind, start..start + len);
            }
        }
        comma
    }

    fn math_close(&mut self, b: Bounds, expected: u8, mixed: bool) {
        let tail = &self.source[self.position..b.end];
        let kind = match tail.as_bytes().first() {
            Some(b')') if expected == b')' || mixed => Some(K::RParen),
            Some(b']')
                if (expected == b']' || mixed)
                    && (b.outer != Some(b']') || math_continues(&tail[1..], b.display)) =>
            {
                Some(K::RBracket)
            }
            _ => None,
        };
        if let Some(kind) = kind {
            self.emit_token(kind, self.position..self.position + 1);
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
        self.math_close(b, b')', false);
        self.sink.exit();
        self.sink.exit();
    }
}

// Inside an inline document, preserve its ] if the math has no closing
// delimiter. Stop at the next ] too, so consecutive groups only scan the
// intervening text once. An escaped dollar does not close math.
fn math_continues(tail: &str, display: bool) -> bool {
    let mut bytes = tail.bytes().peekable();
    while let Some(ch) = bytes.next() {
        match ch {
            b']' => return true,
            b'\\' if bytes.peek() == Some(&b'$') => {
                bytes.next();
            }
            b'$' => return !display || bytes.peek() == Some(&b'$'),
            b'\n' | b'\r' if !display => return false,
            _ => {}
        }
    }
    false
}
