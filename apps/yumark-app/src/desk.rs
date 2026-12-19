//! One tab owns one process. Its source and events never touch a file.
use crate::{
    App, Frame, Program,
    screen::{self, Node},
};
use serde::{Deserialize, Serialize};
use serde_json::{Map, Value};
use std::io::{self, BufRead, Read, Write};

#[derive(Deserialize)]
#[serde(tag = "op", rename_all = "snake_case", deny_unknown_fields)]
enum Request {
    Resume {
        source: String,
        state: Vec<String>,
    },
    Reload {
        source: String,
    },
    Click {
        revision: u64,
        id: String,
    },
    Edit {
        revision: u64,
        id: String,
        value: String,
    },
    Call {
        revision: u64,
        name: String,
        arguments: Map<String, Value>,
    },
}

// Serialize schemas one at a time. Reusing a documented input for many
// tools can make the exported list much larger than its source.
struct Tools<'a>(&'a Program);

impl Serialize for Tools<'_> {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serializer.collect_seq(self.0.schemas())
    }
}

#[derive(Serialize)]
struct Snapshot<'a> {
    revision: u64,
    screen: &'a [Node],
    tools: Tools<'a>,
    #[serde(skip_serializing_if = "Option::is_none")]
    state: Option<&'a [String]>,
}

#[derive(Serialize)]
struct Failure<'a> {
    error: &'a str,
    #[serde(skip_serializing_if = "Option::is_none")]
    state: Option<&'a [String]>,
}

const MAX_REPLY: usize = 8 << 20;
const OVERFLOW: &str = "desk response exceeds 8 MiB";

#[derive(Default)]
struct Reply(Vec<u8>);

impl Write for Reply {
    fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
        if bytes.len() > MAX_REPLY - self.0.len() {
            return Err(io::Error::other(OVERFLOW));
        }
        self.0.extend_from_slice(bytes);
        Ok(bytes.len())
    }

    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}

fn encode(revision: u64, frame: &Frame, program: &Program, v3: bool) -> Result<Vec<u8>, String> {
    json_line(&Snapshot {
        revision,
        screen: &frame.screen,
        tools: Tools(program),
        state: v3.then_some(&frame.state),
    })
}

fn json_line(value: &impl Serialize) -> Result<Vec<u8>, String> {
    let mut reply = Reply::default();
    serde_json::to_writer(&mut reply, value).map_err(|e| e.to_string())?;
    reply.write_all(b"\n").map_err(|e| e.to_string())?;
    Ok(reply.0)
}

fn apply(tab: &mut Option<App>, request: Request, v3: bool) -> Result<Vec<u8>, String> {
    if let Request::Resume { state, .. } = &request {
        if !v3 {
            return Err("resume requires desk-v3".into());
        }
        if state.len() > screen::MAX_ITEMS
            || state.iter().map(String::len).sum::<usize>() > screen::MAX_BYTES
        {
            return Err("saved state exceeds app limits".into());
        }
    }
    let Some(app) = tab else {
        let (source, state) = match request {
            Request::Resume { source, state } => (source, state),
            Request::Reload { source } => (source, Vec::new()),
            Request::Click { .. } => return Err("reload a source before clicking".into()),
            Request::Edit { .. } => return Err("reload a source before editing".into()),
            Request::Call { .. } => return Err("reload a source before calling a tool".into()),
        };
        let app = App::start(&source, &state)?;
        let reply = encode(app.revision(), &app.frame, &app.program, v3)?;
        *tab = Some(app);
        return Ok(reply);
    };
    let next = match request {
        Request::Resume { source, state } => app.prepare_resume(&source, &state)?,
        Request::Reload { source } => app.prepare_reload(&source)?,
        Request::Click { revision, id } => app.prepare_click(revision, &id)?,
        Request::Edit {
            revision,
            id,
            value,
        } => app.prepare_edit(revision, &id, &value)?,
        Request::Call {
            revision,
            name,
            arguments,
        } => {
            if app.revision() != revision {
                return Err("stale screen revision".into());
            }
            app.prepare_call(&name, &arguments)?
        }
    };
    let reply = encode(
        next.revision,
        &next.frame,
        next.program.as_ref().unwrap_or(&app.program),
        v3,
    )?;
    app.commit(next);
    Ok(reply)
}

// Allow for JSON escaping and a CRLF delimiter. Successful frames already
// have byte, depth and node limits in the application renderer.
const MAX_LINE: usize = 4 << 20;
const MAX_ERROR: usize = 8192;

pub fn serve(input: impl BufRead, output: impl Write) -> io::Result<()> {
    run(input, output, false)
}

/// Local v3 clients exchange the app's opaque list of state strings with
/// their server. Revisions belong only to this process.
pub fn serve_v3(input: impl BufRead, output: impl Write) -> io::Result<()> {
    run(input, output, true)
}

fn run(mut input: impl BufRead, mut output: impl Write, v3: bool) -> io::Result<()> {
    let mut tab = None;
    let mut line = Vec::new();
    loop {
        line.clear();
        if input
            .by_ref()
            .take(MAX_LINE as u64 + 2)
            .read_until(b'\n', &mut line)?
            == 0
        {
            return Ok(());
        }
        if line.ends_with(b"\r\n") {
            line.truncate(line.len() - 2);
        } else if line.ends_with(b"\n") {
            line.pop();
        } else if line.len() > MAX_LINE {
            // The rest of this request must not be interpreted as another one.
            input.skip_until(b'\n')?;
        }
        let request = if line.len() > MAX_LINE {
            Err("desk request exceeds 4 MiB".to_owned())
        } else {
            serde_json::from_slice(&line).map_err(|e| format!("invalid desk request: {e}"))
        };
        match request.and_then(|request| apply(&mut tab, request, v3)) {
            Ok(reply) => output.write_all(&reply)?,
            Err(mut error) => {
                error.truncate(error.floor_char_boundary(MAX_ERROR));
                let state = v3.then(|| {
                    tab.as_ref()
                        .map_or(&[][..], |app| app.frame.state.as_slice())
                });
                let reply = json_line(&Failure {
                    error: &error,
                    state,
                })
                .map_err(io::Error::other)?;
                output.write_all(&reply)?;
            }
        }
        output.flush()?;
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn reply_limit_includes_the_terminating_newline() {
        let mut text = "x".repeat(MAX_REPLY - 3); // two quotes and LF
        let line = json_line(&text).unwrap();
        assert_eq!(line.len(), MAX_REPLY);
        assert!(line.ends_with(b"\n"));
        text.push('x');
        assert_eq!(json_line(&text).unwrap_err(), OVERFLOW);
    }

    #[test]
    fn malformed_and_oversized_lines_do_not_consume_the_next_request() {
        let click = br#"{"op":"click","revision":1,"id":"add"}"#;
        let mut input = b"\n\xff\n{\r\n".to_vec();
        input.extend(std::iter::repeat_n(b' ', MAX_LINE + 2));
        input.extend(click);
        input.push(b'\n');
        input.extend(std::iter::repeat_n(b' ', MAX_LINE - click.len()));
        input.extend(click);
        input.extend(b"\r\n");
        input.extend(click); // EOF without a final newline
        let mut output = Vec::new();
        serve(input.as_slice(), &mut output).unwrap();
        let replies: Vec<Value> = std::str::from_utf8(&output)
            .unwrap()
            .lines()
            .map(|line| serde_json::from_str(line).unwrap())
            .collect();
        assert_eq!(replies.len(), 6);
        for reply in &replies {
            assert_eq!(reply.as_object().unwrap().len(), 1);
            assert!(reply["error"].is_string());
        }
        assert!(replies[3]["error"].as_str().unwrap().contains("4 MiB"));
        assert_eq!(replies[4]["error"], "reload a source before clicking");
        assert_eq!(replies[4], replies[5]);
    }
}
