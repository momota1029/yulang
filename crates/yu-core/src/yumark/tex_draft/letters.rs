//! Text accents and Latin letters in names. Consume only one letter,
//! never execute a macro or interpret an accent inside a math span.
use super::{Renderer, inline};
use std::borrow::Cow;
use unicode_normalization::char::compose;

impl Renderer<'_> {
    /// Titles become a single heading only if every control sequence
    /// denotes text and the resulting line is safe in Yumark.
    pub(super) fn plain_letters<'s>(&self, text: &'s str) -> Option<Cow<'s, str>> {
        if text.is_empty() {
            return None;
        }
        let plain = |s: &str| inline::plain(s) || s.starts_with('(') && inline::plain_fragment(s);
        if plain(text) {
            return Some(crate::effect::nominal::syntax::yumark::prose(text));
        }
        let mut rest = text;
        let mut out = String::new();
        while let Some(pos) = rest.find(['\\', '{']) {
            out.push_str(&rest[..pos]);
            let (ch, after) = self.letter(&rest[pos..])?;
            out.push(ch);
            rest = after;
        }
        out.push_str(rest);
        let out = inline::prose(out);
        plain(&out).then_some(Cow::Owned(out))
    }

    pub(super) fn letter<'s>(&self, text: &'s str) -> Option<(char, &'s str)> {
        let protected = text.starts_with('{');
        let s = text.strip_prefix('{').unwrap_or(text).strip_prefix('\\')?;
        let first = s.chars().next()?;
        let n = if first.is_ascii_alphabetic() {
            s.bytes().take_while(u8::is_ascii_alphabetic).count()
        } else {
            first.len_utf8()
        };
        let (cmd, rest) = s.split_at(n);
        if self.catalog.declared(cmd) {
            return None;
        }
        let (letter, tail) = if let Some(letter) = latin(cmd) {
            // A control word swallows its following separator. An empty
            // group instead terminates the word and keeps the next space.
            (
                letter,
                rest.strip_prefix("{}").unwrap_or_else(|| rest.trim_start()),
            )
        } else {
            let accent = mark(cmd)?;
            let rest = rest.trim_start();
            let braced = rest.starts_with('{');
            let value = rest.strip_prefix('{').unwrap_or(rest);
            let (base, tail) = if let Some(name) = value.strip_prefix('\\') {
                let c = name.chars().next()?;
                let after = name.get(1..)?;
                if !matches!(c, 'i' | 'j')
                    || after.starts_with(|x: char| x.is_ascii_alphabetic())
                    || self.catalog.declared(&name[..1])
                {
                    return None;
                }
                (c, after.trim_start())
            } else {
                let c = value.chars().next().filter(char::is_ascii_alphabetic)?;
                (c, &value[1..])
            };
            let tail = if braced {
                tail.strip_prefix('}')?
            } else {
                tail
            };
            (compose(base, accent)?, tail)
        };
        let tail = if protected {
            tail.strip_prefix('}')?
        } else {
            tail
        };
        Some((letter, tail))
    }
}

fn mark(cmd: &str) -> Option<char> {
    Some(match cmd {
        "\x60" => '\u{300}',
        "'" => '\u{301}',
        "^" => '\u{302}',
        "~" => '\u{303}',
        "=" => '\u{304}',
        "u" => '\u{306}',
        "." => '\u{307}',
        "\"" => '\u{308}',
        "r" => '\u{30a}',
        "H" => '\u{30b}',
        "v" => '\u{30c}',
        "d" => '\u{323}',
        "c" => '\u{327}',
        "k" => '\u{328}',
        "b" => '\u{331}',
        _ => return None,
    })
}

fn latin(cmd: &str) -> Option<char> {
    Some(match cmd {
        "textendash" => '–',
        "textemdash" => '—',
        "aa" => 'å',
        "AA" => 'Å',
        "ae" => 'æ',
        "AE" => 'Æ',
        "oe" => 'œ',
        "OE" => 'Œ',
        "o" => 'ø',
        "O" => 'Ø',
        "l" => 'ł',
        "L" => 'Ł',
        "ss" => 'ß',
        "dh" => 'ð',
        "DH" => 'Ð',
        "th" => 'þ',
        "TH" => 'Þ',
        "i" => 'ı',
        "j" => 'ȷ',
        _ => return None,
    })
}
