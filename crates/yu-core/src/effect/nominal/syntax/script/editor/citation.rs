//! A citation can only offer replacement keys that fit its existing argument.
//! The caller supplies a command boundary from the parser or the rendered map.
use std::ops::Range;

#[derive(Clone, Copy)]
pub enum Form {
    Short,
    Quoted,
}

impl Form {
    pub fn at(text: &str, key: &Range<usize>) -> Self {
        if text[..key.start].ends_with(':') {
            Self::Short
        } else {
            Self::Quoted
        }
    }

    pub fn accepts(self, name: &str) -> bool {
        match self {
            Self::Short => yu_syntax::is_yumark_identifier(name),
            Self::Quoted => {
                !name.is_empty()
                    && !name.contains(['"', '\\', '%'])
                    && !name.chars().any(char::is_control)
            }
        }
    }
}

/// Exclude the command, quotes and optional terminator. Keep the insertion
/// point in an empty quoted key for completion from opened attachments.
pub fn literal(text: &str, site: &Range<usize>) -> Option<Range<usize>> {
    let command = text.get(site.clone())?;
    let command = command.strip_suffix(';').unwrap_or(command);
    let (prefix, key) = if let Some(key) = command.strip_prefix("\\bib:") {
        if !Form::Short.accepts(key) {
            return None;
        }
        ("\\bib:", key)
    } else {
        let (prefix, key) = if let Some(args) = command.strip_prefix("\\bib_at(\"") {
            let (name, _) = args.strip_suffix("\")")?.split_once("\", \"")?;
            ("\\bib_at(\"", name)
        } else if let Some(args) = command.strip_prefix("\\bib_note(\"") {
            let (name, body) = args.split_once("\")[")?;
            body.strip_suffix(']')?;
            ("\\bib_note(\"", name)
        } else {
            (
                "\\bib(\"",
                command.strip_prefix("\\bib(\"")?.strip_suffix("\")")?,
            )
        };
        if key.contains(['"', '\\', '%', '\n', '\r']) {
            return None;
        }
        (prefix, key)
    };
    let start = site.start + prefix.len();
    Some(start..start + key.len())
}
