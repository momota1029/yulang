//! Block quotations in executable documents. A following colon belongs to
//! its immediate predecessor only. Keep all other colons in running text.
use super::*;

impl<S: Sink> Parser<'_, '_, '_, S>
where
    S::Checkpoint: 'static,
{
    fn following_line(&self, limit: usize) -> Option<PhysicalLine> {
        let rest = self.source.get(self.position..limit)?;
        let tail = rest
            .strip_prefix("\r\n")
            .or_else(|| rest.strip_prefix('\n'))?;
        Some(physical_line(tail, limit - tail.len()))
    }

    pub(super) fn annotation(&mut self, kind: SyntaxKind, limit: usize, close: Option<u8>) {
        use SyntaxKind as K;
        let Some(line) = self.following_line(limit) else {
            return;
        };
        let start = line.indent_end;
        let text = &self.source[start..line.content_end];
        if !text.starts_with(": ") && !text.starts_with(":\t") {
            return;
        }
        self.emit_token(K::Newline, self.position..line.start);
        self.sink.enter(kind);
        self.emit_horizontal_to(start);
        self.sink.enter(K::BlockDocumentExpression);
        self.emit_token(K::Colon, start..start + 1);
        self.emit_horizontal_to(self.horizontal_end(line.content_end));
        self.sink.enter(K::YmDoc);
        let body = self.position;
        self.parse_inline_owned_until(line.content_end, close, false);
        if self.position == body {
            self.missing(RecoveryOwner::Command, RecoverySlot::Body, body);
        }
        self.sink.exit();
        self.sink.exit();
        self.sink.exit();
    }

    pub(super) fn quotation(&mut self, limit: usize, close: Option<u8>) {
        use SyntaxKind as K;
        let mut line = physical_line(&self.source[self.position..limit], self.position);
        self.sink.enter(K::YmQuoteBlock);
        self.emit_horizontal_to(line.indent_end);
        self.sink.enter(K::BlockDocumentExpression);
        // As with a colon command, one byte binds the document format.
        self.emit_token(K::YmQuotePrefix, self.position..self.position + 1);
        self.emit_horizontal_to(self.horizontal_end(line.content_end));
        self.sink.enter(K::YmDoc);
        loop {
            let body = self.position;
            self.parse_inline_owned_until(line.content_end, close, false);
            if self.position == body {
                self.missing(RecoveryOwner::Quote, RecoverySlot::Body, body);
            }
            if self.position != line.content_end {
                break;
            }
            let Some(next) = self.following_line(limit) else {
                break;
            };
            let rest = &self.source[next.indent_end..next.content_end];
            if !rest.starts_with("> ") || raw_fence_opener(&rest[2..], next.indent_end + 2) {
                break;
            }
            self.emit_token(K::Newline, line.content_end..line.end);
            self.emit_token(K::YmQuotePrefix, next.start..next.indent_end + 2);
            line = next;
        }
        self.annotation(K::YmAttribution, limit, close);
        self.sink.exit();
        self.sink.exit();
        self.sink.exit();
    }
}
