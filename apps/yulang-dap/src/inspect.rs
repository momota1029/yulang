//! Handles identify a frame and its single read-only scope. A new
//! range is issued at every stop, so late requests cannot inspect a
//! different activation by accident.
use crate::source::Source;
use serde_json::{Value, json};
use yu_core::effect::nominal::syntax::script::cps::DebugFrame;

pub struct Pause<'a, 'm> {
    pub depth: usize,
    pub frames: Vec<DebugFrame<'a, 'm>>,
    pub first: usize,
}

impl Pause<'_, '_> {
    pub fn inspect(&self, source: &Source, command: &str, args: &Value) -> Result<Value, String> {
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
                Ok(
                    json!({"scopes":[{"name":"Visible variables","variablesReference":id,"expensive":false}]}),
                )
            }
            "variables" => {
                let id = self.id(&args["variablesReference"])?;
                let vars = self.frames[id - self.first]
                    .variables()
                    .into_iter()
                    .map(
                        |(name, value)| json!({"name":name, "value":value, "variablesReference":0}),
                    )
                    .collect::<Vec<_>>();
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
                let vars = self.frames[id - self.first].variables();
                let value = vars
                    .get(name)
                    .ok_or("only visible variable names can be inspected")?;
                Ok(json!({"result":value,"variablesReference":0}))
            }
            _ => Err(format!("unsupported request: {command}")),
        }
    }

    fn id(&self, value: &Value) -> Result<usize, String> {
        integer(value)
            .filter(|&n| (self.first..self.first + self.frames.len()).contains(&n))
            .ok_or_else(|| "unknown or expired frame or scope".into())
    }
}

fn integer(value: &Value) -> Option<usize> {
    value.as_u64()?.try_into().ok()
}
