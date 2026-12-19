//! Executable list bodies use the ordinary inline grammar. Each list
//! directly owns its siblings, so their ordinal does not count descendants.
use super::*;

impl<S: Sink> Parser<'_, '_, '_, S>
where
    S::Checkpoint: 'static,
{
    pub(super) fn quoted_list(&mut self, limit: usize, close: Option<u8>) {
        use SyntaxKind as K;
        let mut levels: Vec<(usize, bool)> = Vec::new();
        loop {
            let line = physical_line(&self.source[self.position..limit], self.position);
            let indent = line.indent_end - line.start;
            let text = &self.source[line.indent_end..line.content_end];
            let Some(marker) = list_marker_end(text, line.indent_end) else {
                break;
            };
            let ordered = !text.starts_with('-');
            // A change of kind ends the current sibling group. Its parent
            // item remains open for the next child group.
            while levels.last().is_some_and(|&(column, kind)| {
                column > indent || (column == indent && kind != ordered)
            }) {
                self.sink.exit();
                self.sink.exit();
                levels.pop();
            }
            if levels.last().is_some_and(|&(column, _)| column == indent) {
                self.sink.exit();
            } else {
                if levels.len() >= crate::nesting::ITERATIVE_LIMIT / 2 {
                    self.recover_nesting_until(limit);
                    break;
                }
                self.sink.enter(K::YmList);
                levels.push((indent, ordered));
            }
            self.sink.enter(K::YmListItem);
            self.emit_horizontal_to(line.indent_end);
            self.emit_token(K::YmListMarker, line.indent_end..marker + 1);
            self.sink.enter(K::YmListItemBody);
            self.emit_horizontal_to(self.horizontal_end(line.content_end));
            self.sink.enter(K::YmDoc);
            let body = self.position;
            let mut current = line;
            loop {
                self.parse_inline_owned_until(current.content_end, close, false);
                if self.position != current.content_end || current.end == current.content_end {
                    break;
                }
                let next = physical_line(&self.source[current.end..limit], current.end);
                let rest = &self.source[next.indent_end..next.content_end];
                if next.indent_end - next.start <= indent
                    || rest.is_empty()
                    || close.is_some_and(|c| rest.as_bytes()[0] == c)
                    || quoted_heading_depth(rest).is_some()
                    || rest.starts_with("$$")
                    || list_marker_end(rest, next.indent_end).is_some()
                {
                    break;
                }
                self.emit_token(K::Newline, current.content_end..current.end);
                self.emit_horizontal_to(next.indent_end);
                current = next;
            }
            if self.position == body {
                self.missing(RecoveryOwner::ListItem, RecoverySlot::Body, body);
            }
            self.sink.exit();
            self.sink.exit();
            // Keep a separating newline with its item. Never consume the
            // terminator before a blank, a paragraph, or a closing brace.
            if self.position != current.content_end || current.end == current.content_end {
                break;
            }
            let next = physical_line(&self.source[current.end..limit], current.end);
            if list_marker_end(
                &self.source[next.indent_end..next.content_end],
                next.indent_end,
            )
            .is_none()
            {
                break;
            }
            self.emit_token(K::Newline, current.content_end..current.end);
        }
        for _ in levels {
            self.sink.exit();
            self.sink.exit();
        }
    }
}
