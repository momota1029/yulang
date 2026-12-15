//! Terminal interpreters for bundled host acts. An unsupported host
//! still runs pure code, user handlers and their continuations.
use super::*;
use num_bigint::BigInt;

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Host {
    #[default]
    Native,
    Unsupported,
}

impl Host {
    pub(super) fn write(self, out: &mut impl io::Write, text: &str) -> Result<(), RunError> {
        match self {
            Host::Native => out.write_all(text.as_bytes()).map_err(RunError::Io),
            Host::Unsupported => Err(unavailable("std::io::console::out", None)),
        }
    }

    pub(super) fn now(self) -> Option<BigInt> {
        #[cfg(not(target_arch = "wasm32"))]
        if self == Host::Native {
            use std::time::{SystemTime, UNIX_EPOCH};
            return Some(match SystemTime::now().duration_since(UNIX_EPOCH) {
                Ok(d) => d.as_nanos().into(),
                Err(e) => -BigInt::from(e.duration().as_nanos()),
            });
        }
        None
    }
}

// Share the immutable source tree. Only a diagnostic renders the line.
pub(super) struct Location {
    tree: rowan::GreenNode,
    start: usize,
    name_end: usize,
    call_end: usize,
}

impl Location {
    pub(super) fn at(head: &Node) -> Self {
        let mut tail = head.siblings(rowan::Direction::Next).skip(1).peekable();
        let mut end = head.text_range().end();
        while let Some(part) = tail.next_if(|n| n.kind() == K::PathTail) {
            end = part.text_range().end();
        }
        let call = tail.next_if(|n| {
            matches!(
                n.kind(),
                K::MlArgument | K::CallTail | K::ColonApplicationTail
            )
        });
        Self {
            tree: head.ancestors().last().unwrap().green().into_owned(),
            start: head.text_range().start().into(),
            name_end: end.into(),
            call_end: call.map_or(end, |n| n.text_range().end()).into(),
        }
    }

    fn render(&self) -> (String, String) {
        let source = self.tree.to_string();
        let before = &source[..self.start];
        let number = before.bytes().filter(|&c| c == b'\n').count() + 1;
        let start = before.rfind('\n').map_or(0, |x| x + 1);
        let line = source[start..].lines().next().unwrap_or_default();
        let indent = before[start..].chars().count();
        let column = indent + 1;
        let render = |end: usize| {
            let width = source[self.start..end.min(start + line.len())]
                .trim_end()
                .chars()
                .count()
                .max(1);
            format!(
                "    --> line {number}, column {column}\n    {number} | {line}\n    {} | {}{}",
                " ".repeat(number.to_string().len()),
                " ".repeat(indent),
                "^".repeat(width)
            )
        };
        (render(self.name_end), render(self.call_end))
    }
}

pub(super) fn unavailable(capability: &str, site: Option<&Location>) -> RunError {
    let mut message = format!(
        "runtime error [yulang.unsupported-host-capability]: host capability {capability} is not available in this runtime"
    );
    let spans = site.map(Location::render);
    if let Some((name, _)) = &spans {
        message.push_str(&format!("\n{name}"));
    }
    message.push_str("\nhint: use a host that grants this capability or handle the capability with a mock effect handler");
    if let Some((_, call)) = spans {
        message.push_str(&format!("\nnote: application occurs here\n{call}"));
    }
    RunError::Abort(message.into())
}
