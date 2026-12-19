//! One tab owns one process. Its source and events never touch a file.
use serde::{Deserialize, Serialize};
use serde_json::{Map, Value};
use std::io::{self, BufRead, Read, Write};
use yumark_app::{App, screen::Node};

#[derive(Deserialize)]
#[serde(tag = "op", rename_all = "snake_case", deny_unknown_fields)]
enum Request {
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

#[derive(Serialize)]
struct Snapshot<'a> {
    revision: u64,
    screen: &'a [Node],
    tools: Vec<Value>,
}

fn apply(tab: &mut Option<App>, request: Request) -> Result<Snapshot<'_>, String> {
    let app = match request {
        Request::Reload { source } => match tab {
            Some(app) => {
                app.reload(&source)?;
                app
            }
            None => tab.insert(App::new(&source)?),
        },
        Request::Click { revision, id } => {
            let app = tab.as_mut().ok_or("reload a source before clicking")?;
            app.click(revision, &id)?;
            app
        }
        Request::Edit {
            revision,
            id,
            value,
        } => {
            let app = tab.as_mut().ok_or("reload a source before editing")?;
            app.edit(revision, &id, &value)?;
            app
        }
        Request::Call {
            revision,
            name,
            arguments,
        } => {
            let app = tab
                .as_mut()
                .ok_or("reload a source before calling a tool")?;
            if app.revision() != revision {
                return Err("stale screen revision".into());
            }
            app.call(&name, &arguments)?;
            app
        }
    };
    Ok(Snapshot {
        revision: app.revision(),
        screen: app.screen(),
        tools: app.tools(),
    })
}

// Allow for JSON escaping and a CRLF delimiter. Successful frames already
// have byte, depth and node limits in the application renderer.
const MAX_LINE: usize = 4 << 20;
const MAX_ERROR: usize = 8192;

pub fn serve(mut input: impl BufRead, mut output: impl Write) -> io::Result<()> {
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
        match request.and_then(|request| apply(&mut tab, request)) {
            Ok(snapshot) => serde_json::to_writer(&mut output, &snapshot)?,
            Err(mut error) => {
                error.truncate(error.floor_char_boundary(MAX_ERROR));
                serde_json::to_writer(&mut output, &serde_json::json!({ "error": error }))?;
            }
        }
        output.write_all(b"\n")?;
        output.flush()?;
    }
}

#[cfg(test)]
mod tests {
    use super::*;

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
