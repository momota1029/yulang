//! The accepted source is the session. Incremental caches compilation only.
//! Each candidate runs from the beginning with the Playground's host, so
//! replay cannot repeat file writes, sample a clock or start a process.
use crate::effect::nominal::syntax::{
    Cause, Diagnostic, Prelude,
    script::{Incremental, RunError},
};
use std::{fmt::Write, io, path::Path, sync::Arc};

#[derive(Default)]
pub struct Session {
    checker: Incremental,
    source: String,
    transcript: Transcript,
}

pub enum Reply {
    More,
    Done { text: String, warnings: String },
}

pub enum Error {
    Message(String),
    Runtime(RunError),
}

impl From<String> for Error {
    fn from(message: String) -> Self {
        Self::Message(message)
    }
}

impl Session {
    /// Start from a complete editor buffer. Retain its output as the replay
    /// prefix without displaying it or interpreting any lines as REPL commands.
    pub fn from_source(source: &str, depth: usize) -> Result<Self, Error> {
        let mut session = Self::default();
        if !source.trim().is_empty() {
            session.evaluate(source, depth, true)?;
        }
        Ok(session)
    }

    /// Submit the whole pending input, without the newline of the Return key.
    /// A blank final line ends an indented continuation. Group delimiters
    /// occupy their own lines and never enter the accepted script.
    pub fn submit(&mut self, input: &str, depth: usize) -> Result<Reply, Error> {
        let input = input.trim_start();
        let first = input.lines().next().unwrap_or_default().trim_end();
        if first == ":{" {
            let Some((body, end)) = input.trim_end().rsplit_once('\n') else {
                return Ok(Reply::More);
            };
            if end.trim() != ":}" {
                return Ok(Reply::More);
            }
            return self.finish(body.split_once('\n').map_or("", |(_, body)| body), depth);
        }
        let text = input.trim_end();
        if matches!(text, ":type" | ":t") {
            return Err(Error::Message("usage: :type EXPR".into()));
        }
        if let Some((":type" | ":t", expr)) = text.split_once(char::is_whitespace) {
            return Ok(Reply::Done {
                text: self.type_of(expr.trim_start())?,
                warnings: String::new(),
            });
        }
        if let Some((body, last)) = input.rsplit_once('\n') {
            if first.starts_with('{') && (!first.contains('}') || brace_is_open(first)?) {
                if !input.contains('}') || brace_is_open(input)? {
                    return Ok(Reply::More);
                }
                return self.finish(input, depth);
            }
            if matches!(last.trim(), "" | ":}") {
                return self.finish(body, depth);
            }
            return Ok(Reply::More);
        }
        self.evaluate(text, depth, false)
    }

    /// Finish ordinary source at EOF, even if it needs more syntax.
    pub fn finish(&mut self, input: &str, depth: usize) -> Result<Reply, Error> {
        self.evaluate(input, depth, true)
    }

    fn evaluate(&mut self, input: &str, depth: usize, force: bool) -> Result<Reply, Error> {
        if input.trim().is_empty() {
            return Ok(Reply::Done {
                text: String::new(),
                warnings: String::new(),
            });
        }
        // Multiline entries include their final line break before the separator.
        // Keep those bytes in the source used to locate later diagnostics.
        let ending = if force { "\n\n" } else { "\n" };
        let mut source = format!("{}{input}{ending}", self.source);
        let script = match self.checker.inspect_script(source.as_str().into()) {
            Ok((script, _)) => script,
            Err(e) if !force && missing_at_end(&e, &source, input) => return Ok(Reply::More),
            Err(e) => return Err(diagnostic(e, &source).into()),
        };
        let mut transcript = Transcript::default();
        script
            .run_preview_with_roots(&mut transcript, depth, Transcript::root)
            .map_err(Error::Runtime)?;

        let reply = transcript.since(&self.transcript)?;
        let mut warnings = String::new();
        for warning in script.warnings() {
            if warning.range.start >= self.source.len() {
                writeln!(warnings, "warning: {}", warning.message).unwrap();
            }
        }
        // A binding can write without emitting a root. Require the next
        // replay to reach a pure unit expression immediately after the
        // accepted events, before any output from the next submission.
        source.push_str("()\n");
        transcript.root("()".into());
        self.source = source;
        self.transcript = transcript;
        Ok(Reply::Done {
            text: reply,
            warnings,
        })
    }

    fn type_of(&mut self, expr: &str) -> Result<String, String> {
        // Use the same public scheme as check --types. Keep the temporary
        // declaration out of both the accepted source and the execution.
        let name = (0..)
            .map(|i| format!("repl_query_{i}"))
            .find(|name| !self.source.contains(name) && !expr.contains(name))
            .unwrap();
        let source: Arc<str> = format!("{}our {name} = {expr}\n", self.source).into();
        let start = source.len() - expr.len() - 1;
        let (_, types) = self
            .checker
            .inspect_script(source.clone())
            .map_err(|mut e| {
                if e.source.is_none()
                    && e.origins.is_none()
                    && e.range.start >= start
                    && e.range.end <= start + expr.len()
                {
                    e.range = e.range.start - start..e.range.end - start;
                    diagnostic(e, expr)
                } else {
                    diagnostic(e, &source)
                }
            })?;
        let ty = types
            .into_iter()
            .find(|(key, _)| key == &name)
            .and_then(|(_, ty)| ty);
        Ok(format!("{}\n", ty.as_deref().unwrap_or("…")))
    }
}

// Keep write boundaries as well as bytes. A declaration can change the
// resolution of an earlier call, even if its new output starts the same.
#[derive(Default)]
struct Transcript(Vec<Event>);

#[derive(PartialEq)]
enum Event {
    Write(Vec<u8>),
    Root(String),
}

impl Transcript {
    fn root(&mut self, value: String) {
        self.0.push(Event::Root(value));
    }

    fn since(&self, previous: &Self) -> Result<String, String> {
        let Some(events) = self.0.strip_prefix(previous.0.as_slice()) else {
            return Err(
                "this input changes earlier results; use :reset to start a new script".into(),
            );
        };
        let mut reply = Vec::new();
        let mut wrote = false;
        for event in events {
            match event {
                Event::Write(bytes) => {
                    reply.extend_from_slice(bytes);
                    wrote = true;
                }
                Event::Root(value) => {
                    if !wrote || value != "()" {
                        if !reply.is_empty() && !reply.ends_with(b"\n") {
                            reply.push(b'\n');
                        }
                        reply.extend_from_slice(value.as_bytes());
                        reply.push(b'\n');
                    }
                    wrote = false;
                }
            }
        }
        Ok(String::from_utf8(reply).expect("VM writes UTF-8"))
    }
}

impl io::Write for Transcript {
    fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
        self.0.push(Event::Write(bytes.to_vec()));
        Ok(bytes.len())
    }
    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}

fn brace_is_open(text: &str) -> Result<bool, String> {
    let lib = Prelude::standard().map_err(|e| format!("prelude: {e:?}"))?;
    Ok(lib.editor_open_brace(text.into()))
}

/// Initial, editable whitespace for the next interactive line. Scripted
/// input already contains its indentation and must not be rewritten.
pub fn continuation_indent(input: &str) -> String {
    let input = input.trim_start();
    let line = input.rsplit('\n').next().unwrap_or_default();
    let mut indent = line[..line.len() - line.trim_start_matches([' ', '\t']).len()].to_owned();
    if line.contains(['=', ':'])
        && block_opener(input).is_some_and(|end| end > input.len() - line.len())
    {
        indent.push_str("    ");
    }
    indent
}

fn block_opener(input: &str) -> Option<usize> {
    Prelude::standard().ok()?.editor_block_opener(input.into())
}

fn missing_at_end(e: &Diagnostic, text: &str, input: &str) -> bool {
    e.source.is_none()
        && e.cause == Cause::Syntax
        && e.range.is_empty()
        && (e.range.start >= text.trim_end().len()
            // A trailing comment can put the missing token before the
            // physical end of the line. Keep errors earlier in the line.
            || block_opener(input).is_some_and(|end| {
                e.range.start >= text.len() - 1 - input.len() + end
            }))
}

fn diagnostic(e: Diagnostic, text: &str) -> String {
    let mut message = e.summary();
    if let Some(excerpt) = e.excerpt(text) {
        message.push('\n');
        message.push_str(&excerpt);
    }
    if let Some(hint) = e.unsupported_hint() {
        message.push_str("\nhint: ");
        message.push_str(&hint);
    } else if let Some(detail) = &e.shape {
        message.push_str(&format!("\n{detail}"));
    }
    if let Some(origins) = e.origins.as_deref() {
        return origins.report(Path::new("<repl>.yu"), text, &message);
    }
    message
}
