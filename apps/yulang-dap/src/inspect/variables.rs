//! A stop owns only the expandable values the client has seen. Repeated
//! requests and Watch expressions reuse the same (parent, name) handle.
use super::{DebugValue, Value, integer, json};
use std::{collections::HashMap, ops::Range};

pub(super) struct Variables<'a> {
    first: usize,
    paging: bool,
    handles: HashMap<(usize, String), usize>,
    values: Vec<Container<'a>>,
}

#[derive(Clone)]
struct Container<'a> {
    value: DebugValue<'a>,
    range: Range<usize>,
}

impl<'a> Variables<'a> {
    pub fn new(first: usize, paging: bool) -> Self {
        Self {
            first,
            paging,
            handles: HashMap::new(),
            values: Vec::new(),
        }
    }

    pub fn next_id(&self) -> usize {
        self.first + self.values.len()
    }

    pub fn evaluate(
        &mut self,
        parent: usize,
        name: &str,
        value: DebugValue<'a>,
    ) -> Result<Value, String> {
        let result = json!({"result":value.preview()});
        self.attach(parent, name, value, result)
    }

    pub fn describe(
        &mut self,
        parent: usize,
        children: impl IntoIterator<Item = (String, DebugValue<'a>)>,
    ) -> Result<Vec<Value>, String> {
        children
            .into_iter()
            .map(|(name, value)| {
                let variable = json!({"name":name, "value":value.preview()});
                self.attach(parent, &name, value, variable)
            })
            .collect()
    }

    fn attach(
        &mut self,
        parent: usize,
        name: &str,
        value: DebugValue<'a>,
        mut body: Value,
    ) -> Result<Value, String> {
        let named = value.named_len();
        let indexed = value.indexed_len();
        let len = named + indexed;
        let id = if len == 0 {
            0
        } else {
            if named > 0 {
                body["namedVariables"] = json!(named);
            } else if self.paging || indexed <= GROUP {
                body["indexedVariables"] = json!(indexed);
            }
            self.register(
                parent,
                name,
                Container {
                    value,
                    range: 0..len,
                },
            )?
        };
        body["variablesReference"] = json!(id);
        Ok(body)
    }

    fn register(
        &mut self,
        parent: usize,
        name: &str,
        child: Container<'a>,
    ) -> Result<usize, String> {
        let next = self.next_id();
        let key = (parent, name.to_owned());
        if let Some(&id) = self.handles.get(&key) {
            return Ok(id);
        }
        if next > i32::MAX as usize {
            return Err("exhausted DAP identifiers".into());
        }
        self.values.push(child);
        self.handles.insert(key, next);
        Ok(next)
    }

    pub fn children(&mut self, id: usize, args: &Value) -> Result<Vec<Value>, String> {
        let container = id
            .checked_sub(self.first)
            .and_then(|i| self.values.get(i))
            .cloned()
            .ok_or("unknown or expired variable reference")?;
        let Container { value, range } = container;
        let named = value.named_len();
        let indexed = if named == 0 { range.len() } else { 0 };
        let page = self.page(args, named, indexed)?;
        if page.is_empty() {
            return Ok(Vec::new());
        }
        let page = range.start + page.start..range.start + page.end;
        if !self.paging && indexed > GROUP {
            return self.groups(id, value, page);
        }
        self.describe(id, value.children(page))
    }

    pub fn page(&self, args: &Value, named: usize, indexed: usize) -> Result<Range<usize>, String> {
        let len = match &args["filter"] {
            Value::Null => named + indexed,
            Value::String(s) if s == "named" => named,
            Value::String(s) if s == "indexed" => indexed,
            _ => return Err("expected 'named' or 'indexed' filter".into()),
        };
        if !self.paging {
            return Ok(0..len);
        }
        let number = |key: &str| {
            if args[key].is_null() {
                Ok(0)
            } else {
                integer(&args[key]).ok_or_else(|| format!("expected a non-negative {key}"))
            }
        };
        let start = number("start")?.min(len);
        let count = number("count")?;
        let end = if count == 0 {
            len
        } else {
            start.saturating_add(count).min(len)
        };
        // A range-backed list can be larger than available memory. Never
        // silently truncate a page, which would tell the client it ended.
        if end - start > 10_000 {
            return Err("request at most 10000 variables at a time with start and count".into());
        }
        Ok(start..end)
    }

    // Clients without paging can drill into any index without requesting
    // the entire list. Group labels retain the original absolute indices.
    fn groups(
        &mut self,
        parent: usize,
        value: DebugValue<'a>,
        page: Range<usize>,
    ) -> Result<Vec<Value>, String> {
        let mut width = GROUP;
        while page.len().div_ceil(width) > GROUP {
            width *= GROUP;
        }
        let end = page.end;
        page.step_by(width)
            .map(|start| {
                let range = start..start.saturating_add(width).min(end);
                let name = format!("[{start}…{}]", range.end - 1);
                let len = range.len();
                let id = self.register(
                    parent,
                    &name,
                    Container {
                        value: value.clone(),
                        range,
                    },
                )?;
                Ok(
                    json!({"name":name,"value":format!("{len} items"),"variablesReference":id,
                      "presentationHint":{"kind":"virtual"}}),
                )
            })
            .collect()
    }
}

const GROUP: usize = 100;
