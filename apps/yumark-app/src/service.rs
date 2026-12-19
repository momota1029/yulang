//! Read the caller-selected file at MCP request boundaries. Keep the
//! accepted image alive while the author edits the next one.
use super::{App, mcp};
use serde_json::{Map, Value, json};
use std::path::{Path, PathBuf};

pub struct FileApp {
    entry: PathBuf,
    observed: String,
    pub app: App,
}

impl FileApp {
    pub fn open(entry: impl AsRef<Path>) -> Result<Self, String> {
        let entry = entry.as_ref().to_owned();
        let observed = read(&entry)?;
        let app = App::new(&observed)?;
        Ok(Self {
            entry,
            observed,
            app,
        })
    }

    pub fn snapshot(&self) -> Value {
        json!({"revision":self.app.revision(),"screen":self.app.screen()})
    }
}
fn read(path: &Path) -> Result<String, String> {
    std::fs::read_to_string(path).map_err(|e| format!("{}: {e}", path.display()))
}

impl mcp::Host for FileApp {
    fn refresh(&mut self) -> Result<bool, String> {
        let text = read(&self.entry)?;
        if text == self.observed {
            return Ok(false);
        }
        self.observed = text;
        self.app
            .reload(&self.observed)
            .map(|change| change.tools_changed)
    }
    fn tools(&self) -> Vec<Value> {
        self.app.tools()
    }
    fn call(&mut self, name: &str, args: &Map<String, Value>) -> Result<String, String> {
        self.app.call(name, args)?;
        Ok(self.snapshot().to_string())
    }
}
