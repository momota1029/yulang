//! One saved entry revision. Breakpoints are replaced per source and
//! only verified at locations produced by the register compiler.
use serde_json::{Value, json};
use std::{
    collections::{HashMap, HashSet},
    fs,
    path::{Path, PathBuf},
    sync::Arc,
};
use yu_core::effect::nominal::syntax::{
    Prelude,
    script::cps::{DebugProgram, Error},
};

pub struct Source {
    path: PathBuf,
    positions: HashMap<usize, (usize, usize)>,
    executable: HashSet<usize>,
    breaks: HashSet<usize>,
}

impl Source {
    pub fn compile(init: &Value, launch: &Value) -> Result<(Self, DebugProgram), String> {
        let name = launch["program"]
            .as_str()
            .filter(|s| !s.is_empty())
            .ok_or("expected program path")?;
        let path = std::path::absolute(name).map_err(|e| e.to_string())?;
        let text: Arc<str> = fs::read_to_string(&path)
            .map_err(|e| format!("{name}: {e}"))?
            .into();
        let lib = Prelude::standard().map_err(|e| format!("prelude: {e:?}"))?;
        let program = lib.compile_debug_at(text.clone(), &path).map_err(|error| {
            let (prefix, d) = match error {
                Error::Script(d) => ("", d),
                Error::OutsideSubset(d) => {
                    ("outside the register debugger's supported subset: ", d)
                }
            };
            let file = d.source.as_deref().unwrap_or(&path);
            let excerpt = d.excerpt(&text).unwrap_or_default();
            format!("{}: {prefix}{}\n{excerpt}", file.display(), d.summary())
        })?;
        let base = |field: &str| usize::from(init[field] != false);
        let lines = std::iter::once(0)
            .chain(text.match_indices('\n').map(|(i, _)| i + 1))
            .collect::<Vec<_>>();
        let mut positions = HashMap::new();
        let mut executable = HashSet::new();
        for offset in program.locations() {
            let row = lines.partition_point(|&start| start <= offset) - 1;
            let line = row + base("linesStartAt1");
            let column = text[lines[row]..offset].encode_utf16().count() + base("columnsStartAt1");
            positions.insert(offset, (line, column));
            executable.insert(line);
        }
        Ok((
            Self {
                path,
                positions,
                executable,
                breaks: HashSet::new(),
            },
            program,
        ))
    }

    pub fn position(&self, offset: usize) -> (usize, usize) {
        self.positions[&offset]
    }

    pub fn descriptor(&self) -> Value {
        json!({"name":self.path.file_name().and_then(|s| s.to_str()), "path":self.path})
    }

    pub fn hit(&self, offset: usize) -> bool {
        self.breaks.contains(&self.position(offset).0)
    }

    pub fn set_breakpoints(&mut self, args: &Value) -> Result<Value, String> {
        let file = Path::new(
            args["source"]["path"]
                .as_str()
                .ok_or("missing source.path")?,
        );
        let matches = self.path == file
            || file
                .canonicalize()
                .is_ok_and(|p| self.path.canonicalize().as_ref().ok() == Some(&p));
        let requested = if args["breakpoints"].is_null() {
            &args["lines"]
        } else {
            &args["breakpoints"]
        };
        let items = match requested {
            Value::Null => &[][..],
            Value::Array(items) => items.as_slice(),
            _ => return Err("expected an array of breakpoints".into()),
        };
        let mut result = Vec::new();
        let mut breaks = HashSet::new();
        for item in items {
            let line = item["line"]
                .as_u64()
                .or_else(|| item.as_u64())
                .and_then(|n| usize::try_from(n).ok())
                .ok_or("expected breakpoint line")?;
            let reason = if !matches {
                Some("Only the entry file has debug locations")
            } else if ["condition", "hitCondition", "logMessage"]
                .iter()
                .any(|k| !item[*k].is_null())
            {
                Some("Only unconditional breakpoints are supported")
            } else if !self.executable.contains(&line) {
                Some("No executable statement here")
            } else {
                None
            };
            result.push(if let Some(reason) = reason {
                json!({"verified":false, "line":line, "message":reason})
            } else {
                breaks.insert(line);
                json!({"verified":true, "line":line})
            });
        }
        if matches {
            self.breaks = breaks;
        }
        Ok(json!({"breakpoints":result}))
    }
}
