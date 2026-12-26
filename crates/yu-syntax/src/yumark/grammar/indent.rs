//! The colon introduces an executable block argument only at a line break.
//! Retain the original byte ranges, including the structural indentation.
use super::*;

impl<S: Sink> Parser<'_, '_, '_, S>
where
    S::Checkpoint: 'static,
{
    pub(super) fn indented_opener(&self, start: usize, limit: usize) -> bool {
        self.source[start..limit]
            .strip_prefix(':')
            .is_some_and(|tail| {
                let tail = tail.trim_start_matches([' ', '\t']);
                let rest = if tail.is_empty() && self.indented_end == Some(limit) {
                    &self.source[limit..]
                } else {
                    tail
                };
                rest.starts_with('\n') || rest.starts_with("\r\n")
            })
    }

    pub(super) fn indented_document(&mut self, owner: RecoveryOwner, limit: usize) {
        use SyntaxKind as K;
        let start = self.position - self.column;
        let header = physical_line(&self.source[start..limit], start);
        let parent = header.indent_end - start;
        self.sink.enter(K::BlockDocumentExpression);
        self.emit_token(K::Colon, self.position..self.position + 1);
        self.emit_horizontal_to(header.content_end);
        if header.end > header.content_end {
            self.emit_token(K::Newline, header.content_end..header.end);
        }

        // Bound nested parsers, including Yulang holes, by the last owned
        // line. Its terminator and any trailing blank lines stay outside.
        let mut at = self.position;
        let mut end = at;
        let mut indent = None;
        while at < limit {
            let line = physical_line(&self.source[at..limit], at);
            if line.indent_end != line.content_end {
                let depth = line.indent_end - at;
                if depth <= parent || indent.is_some_and(|base| depth < base) {
                    break;
                }
                // The enclosing quote's closing brace is not a first
                // line of content, even if the writer indented it.
                if indent.is_none() && self.source.as_bytes()[line.indent_end] == b'}' {
                    break;
                }
                indent.get_or_insert(depth);
                end = line.content_end;
            }
            at = line.end;
        }
        self.sink.enter(K::YmDoc);
        if let Some(indent) = indent {
            let previous = self.indented_end.replace(end);
            self.parse_inline_content(end, Some(b'}'), true, false, indent);
            self.indented_end = previous;
        } else {
            self.missing(owner, RecoverySlot::Body, self.position);
        }
        self.sink.exit();
        self.sink.exit();
    }
}
