//! One in-memory app. Dispatch events on its owner thread, and publish
//! the resulting state, screen and tool descriptors together.
mod declaration;
mod derive;
mod input;
pub mod mcp;
pub mod screen;
mod service;
pub use service::FileApp;

use declaration::Declaration;
use derive::Source;
use screen::{Node, Patch};
use serde_json::{Map, Value};
use std::{io, sync::Arc};
use yu_core::effect::nominal::syntax::script::{Host, Incremental, Script};

pub struct App {
    compiler: Incremental,
    program: Program,
    frame: Frame,
    revision: u64,
}

#[derive(Debug)]
pub struct Change {
    pub revision: u64,
    pub patches: Vec<Patch>,
    pub tools_changed: bool,
}

struct Program {
    script: Script,
    tools: Vec<Declaration>,
}
struct Frame {
    state: Vec<String>,
    screen: Vec<Node>,
}

impl App {
    pub fn new(source: &str) -> Result<Self, String> {
        let mut compiler = Incremental::default();
        let program = Program::compile(&mut compiler, source)?;
        let frame = program.run("", Vec::new(), &[])?;
        Ok(Self {
            compiler,
            program,
            frame,
            revision: 1,
        })
    }

    pub fn revision(&self) -> u64 {
        self.revision
    }
    pub fn screen(&self) -> &[Node] {
        &self.frame.screen
    }
    pub fn tools(&self) -> Vec<Value> {
        self.program.schemas()
    }

    /// A stale UI event must never activate a new control with the same ID.
    fn control(&self, revision: u64, id: &str) -> Result<Option<&Node>, String> {
        if revision != self.revision {
            return Err("stale screen revision".into());
        }
        Ok(screen::walk(self.screen()).find(|n| n.id() == Some(id)))
    }

    pub fn edit(&mut self, revision: u64, id: &str, value: &str) -> Result<Change, String> {
        let Some(Node::Editor { action, .. }) = self.control(revision, id)? else {
            return Err(format!("no editor {id:?} on this screen"));
        };
        let action = action
            .as_ref()
            .ok_or_else(|| format!("editor {id:?} is read-only"))?;
        let field = self.program.tool(action)?.editor_field()?;
        let payload = Map::from_iter([(field.to_owned(), Value::from(value))]);
        let action = action.clone();
        self.call(&action, &payload)
    }

    pub fn click(&mut self, revision: u64, id: &str) -> Result<Change, String> {
        let Some(Node::Button { action, args, .. }) = self.control(revision, id)? else {
            return Err(format!("no button {id:?} on this screen"));
        };
        let payload = self.program.tool(action)?.button(args)?;
        let action = action.clone();
        self.call(&action, &payload)
    }

    pub fn call(&mut self, name: &str, values: &Map<String, Value>) -> Result<Change, String> {
        let args = self.program.tool(name)?.arguments(values)?;
        let next = self.program.run(name, args, &self.frame.state)?;
        self.install(next, false)
    }

    /// Check the complete candidate before it can receive any events. The
    /// compiler cache may advance independently of the installed image.
    pub fn reload(&mut self, source: &str) -> Result<Change, String> {
        let program = Program::compile(&mut self.compiler, source)?;
        let next = program.run("", Vec::new(), &self.frame.state)?;
        if next.state != self.frame.state {
            return Err("reload would overwrite the current state".into());
        }
        let change = self.install(next, self.tools() != program.schemas())?;
        self.program = program;
        Ok(change)
    }

    fn install(&mut self, next: Frame, tools_changed: bool) -> Result<Change, String> {
        let revision = self.revision.checked_add(1).ok_or("revision overflow")?;
        let patches = screen::diff(&self.frame.screen, &next.screen);
        self.frame = next;
        self.revision = revision;
        Ok(Change {
            revision,
            patches,
            tools_changed,
        })
    }
}

impl Program {
    fn compile(compiler: &mut Incremental, original: &str) -> Result<Self, String> {
        let src = Source::lower(original)?;
        let (script, _) = compiler
            .inspect_script(Arc::from(src.text.as_str()))
            .map_err(|e| src.diagnostic(original, e))?;
        Ok(Self {
            script,
            tools: src.tools,
        })
    }

    fn schemas(&self) -> Vec<Value> {
        self.tools.iter().map(Declaration::schema).collect()
    }

    fn tool(&self, name: &str) -> Result<&Declaration, String> {
        self.tools
            .iter()
            .find(|t| t.name == name)
            .ok_or_else(|| format!("unregistered tool {name:?}"))
    }

    fn run(&self, action: &str, args: Vec<String>, state: &[String]) -> Result<Frame, String> {
        let mut input = vec![action.to_owned(), args.len().to_string()];
        input.extend(args);
        input.extend_from_slice(state);
        let mut out = Output(Vec::new());
        self.script
            .run_with_args(&mut out, 512, Host::Preview, &input)
            .map_err(|e| match e {
                yu_core::effect::nominal::syntax::script::RunError::Abort(message) => {
                    format!("Yulang execution: {message}")
                }
                other => format!("Yulang execution: {other:?}"),
            })?;
        // On load, check that the registry actually ran once. On dispatch,
        // the selected callback alone must have acknowledged the event.
        let mut bytes = out.0.as_slice();
        if action.is_empty() {
            for tool in &self.tools {
                bytes = bytes
                    .strip_prefix(format!("{}\n", tool.name).as_bytes())
                    .ok_or("expected tools() to run once inside the app handlers")?;
            }
        } else {
            bytes = bytes
                .strip_prefix(format!("{action}\n").as_bytes())
                .ok_or("operation did not run")?;
        }
        let (state, screen) = screen::decode(bytes)?;
        for node in screen::walk(&screen) {
            match node {
                Node::Button { action, args, .. } => {
                    self.tool(action)?.button(args)?;
                }
                Node::Editor {
                    action: Some(action),
                    ..
                } => {
                    self.tool(action)?.editor_field()?;
                }
                _ => {}
            }
        }
        Ok(Frame { state, screen })
    }
}

// Never mix application output with the JSON-RPC transport.
struct Output(Vec<u8>);
impl io::Write for Output {
    fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
        if self.0.len() + buf.len() > (1 << 20) {
            return Err(io::Error::other("app output exceeds 1 MiB"));
        }
        self.0.extend_from_slice(buf);
        Ok(buf.len())
    }
    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}
