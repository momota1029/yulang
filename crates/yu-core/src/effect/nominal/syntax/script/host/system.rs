//! Only the native provider sees the process environment or starts
//! a child. User handlers take precedence, even across resumptions.
use super::Value;
use crate::recursive::branch::handlers::{SystemReply, SystemRequest};
use std::{
    io,
    process::{Command, Stdio},
};

mod http;

pub(super) fn serve(request: SystemRequest<'_>) -> io::Result<SystemReply> {
    match request {
        SystemRequest::Http {
            post,
            url,
            names,
            lengths,
            values,
            body,
            limits,
        } => {
            let limits = http::Limits::read(limits)?;
            if !post && !body.is_empty() {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidInput,
                    "GET does not take a body",
                ));
            }
            let body = post.then(|| http::octets(body, limits.body)).transpose()?;
            let fields = http::octets(values, limits.headers)?;
            let headers = http::headers(names, lengths, &fields, limits.headers)?;
            let reply = http::send(url, headers, body.as_deref(), limits)?;
            Ok(SystemReply::Http {
                status: reply.status,
                headers: reply.headers,
                body: reply.body,
            })
        }
        SystemRequest::Environment(name) => {
            let value = match std::env::var(name) {
                Ok(text) => Some(text),
                Err(std::env::VarError::NotPresent) => None,
                Err(std::env::VarError::NotUnicode(_)) => {
                    return Err(io::Error::new(
                        io::ErrorKind::InvalidData,
                        "environment value is not UTF-8",
                    ));
                }
            };
            Ok(SystemReply::OptionalText(value))
        }
        SystemRequest::Process(program, args) => {
            // Windows may implicitly invoke cmd.exe for batch files.
            #[cfg(windows)]
            if std::path::Path::new(program.trim_end_matches([' ', '.']))
                .extension()
                .and_then(|ext| ext.to_str())
                .is_some_and(|ext| {
                    ext.eq_ignore_ascii_case("bat") || ext.eq_ignore_ascii_case("cmd")
                })
            {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidInput,
                    "batch files require a shell",
                ));
            }
            let mut child = Command::new(program);
            for arg in args {
                let Value::Text(text) = arg else {
                    return Err(io::Error::new(
                        io::ErrorKind::InvalidInput,
                        "expected a string argument",
                    ));
                };
                child.arg(text.as_ref());
            }
            let output = child.stdin(Stdio::null()).output()?;
            Ok(SystemReply::Process {
                code: output.status.code(),
                stdout: output.stdout,
                stderr: output.stderr,
            })
        }
    }
}
