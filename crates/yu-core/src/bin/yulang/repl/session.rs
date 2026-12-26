//! The accepted source is the session. Incremental caches compilation only.
//! Each candidate runs from the beginning with the Playground's host, so
//! replay cannot repeat file writes, sample a clock or start a process.
use std::{io, path::Path, sync::Arc};
use yu_core::effect::nominal::syntax::{Cause, Diagnostic, script::Incremental};

#[derive(Default)]
pub(super) struct Session {
    checker: Incremental,
    source: String,
    transcript: Transcript,
}

pub(super) enum Reply {
    More,
    Done(String),
}

impl Session {
    pub(super) fn submit(
        &mut self,
        input: &str,
        depth: usize,
        multiline: bool,
    ) -> Result<Reply, String> {
        let mut source = format!("{}{input}\n", self.source);
        let script = match self.checker.inspect_script(source.as_str().into()) {
            Ok((script, _)) => script,
            Err(e) if !multiline && missing_at_end(&e, &source) => return Ok(Reply::More),
            Err(e) => return Err(diagnostic(e, &source)),
        };
        let mut transcript = Transcript::default();
        script
            .run_preview_with_roots(&mut transcript, depth, Transcript::root)
            .map_err(crate::runtime_error)?;

        let reply = transcript.since(&self.transcript)?;
        for warning in script.warnings() {
            if warning.range.start >= self.source.len() {
                eprintln!("warning: {}", warning.message);
            }
        }
        // A binding can write without emitting a root. Require the next
        // replay to reach a pure unit expression immediately after the
        // accepted events, before any output from the next submission.
        source.push_str("()\n");
        transcript.root("()".into());
        self.source = source;
        self.transcript = transcript;
        Ok(Reply::Done(reply))
    }

    pub(super) fn type_of(&mut self, expr: &str) -> Result<String, String> {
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

fn missing_at_end(e: &Diagnostic, text: &str) -> bool {
    e.source.is_none()
        && e.cause == Cause::Syntax
        && e.range.is_empty()
        && e.range.start >= text.trim_end().len()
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
        return crate::type_origins(origins, Path::new("<repl>.yu"), text, &message);
    }
    message
}
