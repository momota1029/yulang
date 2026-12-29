//! Frame and variable identifiers belong to one stop. Scopes share the
//! corresponding frame id. Expandable children follow the last frame.
use crate::source::Source;
use serde_json::{Value, json};
use std::{
    collections::{BTreeMap, HashMap},
    io,
};
use yu_core::effect::nominal::syntax::script::cps::{DebugFrame, DebugStop, DebugValue};

mod variables;
use variables::Variables;

pub struct Pause<'a, 'm> {
    pub depth: usize,
    frames: Vec<DebugFrame<'a, 'm>>,
    first: usize,
    scopes: HashMap<usize, BTreeMap<&'a str, DebugValue<'a>>>,
    variables: Variables<'a>,
}

impl<'a, 'm> Pause<'a, 'm> {
    pub fn new(stop: DebugStop<'a, 'm>, first: usize, paging: bool) -> io::Result<Self> {
        let frames = stop.frames();
        let next = first + frames.len();
        if next - 1 > i32::MAX as usize {
            return Err(io::Error::other("exhausted DAP identifiers"));
        }
        Ok(Self {
            depth: stop.depth(),
            frames,
            first,
            scopes: HashMap::new(),
            variables: Variables::new(next, paging),
        })
    }

    pub fn next_id(&self) -> usize {
        self.variables.next_id()
    }

    fn scope(&mut self, id: usize) -> &BTreeMap<&'a str, DebugValue<'a>> {
        self.scopes
            .entry(id)
            .or_insert_with(|| self.frames[id - self.first].bindings())
    }

    pub fn inspect(
        &mut self,
        source: &Source,
        command: &str,
        args: &Value,
    ) -> Result<Value, String> {
        match command {
            "stackTrace" => {
                let start = integer(&args["startFrame"]).unwrap_or(0);
                let levels = integer(&args["levels"])
                    .filter(|&n| n != 0)
                    .unwrap_or(usize::MAX);
                let frames = self
                    .frames
                    .iter()
                    .enumerate()
                    .skip(start)
                    .take(levels)
                    .map(|(i, f)| {
                        let (line, column) = source.position(f.offset());
                        json!({"id": self.first + i, "name":f.name(), "source":source.descriptor(),
                        "line":line, "column":column})
                    })
                    .collect::<Vec<_>>();
                Ok(json!({"stackFrames":frames,"totalFrames":self.frames.len()}))
            }
            "scopes" => {
                let id = self.id(&args["frameId"])?;
                let count = self.scope(id).len();
                Ok(json!({"scopes":[{
                    "name":"Visible variables", "variablesReference":id,
                    "namedVariables":count, "expensive":false
                }]}))
            }
            "variables" => {
                let id =
                    integer(&args["variablesReference"]).ok_or("expected a variable reference")?;
                let vars = if (self.first..self.first + self.frames.len()).contains(&id) {
                    let count = self.scope(id).len();
                    let page = self.variables.page(args, count, 0)?;
                    let scope = &self.scopes[&id];
                    self.variables.describe(
                        id,
                        scope
                            .iter()
                            .skip(page.start)
                            .take(page.len())
                            .map(|(&name, value)| (name.to_owned(), value.clone())),
                    )?
                } else {
                    self.variables.children(id, args)?
                };
                Ok(json!({"variables":vars}))
            }
            "evaluate" => {
                let id = if args["frameId"].is_null() {
                    self.first
                } else {
                    self.id(&args["frameId"])?
                };
                let name = args["expression"]
                    .as_str()
                    .ok_or("expected a variable name")?
                    .trim();
                let value = self
                    .scope(id)
                    .get(name)
                    .cloned()
                    .ok_or("only visible variable names can be inspected")?;
                self.variables.evaluate(id, name, value)
            }
            _ => Err(format!("unsupported request: {command}")),
        }
    }

    fn id(&self, value: &Value) -> Result<usize, String> {
        integer(value)
            .filter(|&n| (self.first..self.first + self.frames.len()).contains(&n))
            .ok_or_else(|| "unknown or expired frame".into())
    }
}

fn integer(value: &Value) -> Option<usize> {
    value.as_u64()?.try_into().ok()
}
