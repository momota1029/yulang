//! Only the native provider inspects process inputs. Catching the operation
//! does not open a child, even when its continuation is resumed repeatedly.
use super::Value;
use crate::recursive::branch::handlers::{SystemReply, SystemRequest};
use std::{
    io,
    process::{Command, Stdio},
};

pub(super) fn serve(request: SystemRequest<'_>) -> io::Result<SystemReply> {
    match request {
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
