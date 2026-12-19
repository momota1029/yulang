//! Both the UI and an MCP call reach the same ordered, typed argument check.
use super::declaration::Declaration;
use serde_json::{Map, Value, json};

impl Declaration {
    pub fn schema(&self) -> Value {
        let mut properties = Map::new();
        let mut required = Vec::new();
        for (name, ty, description) in self.params.iter() {
            let mut property = match ty.as_str() {
                "int" => json!({"type":"integer", "minimum":i64::MIN, "maximum":i64::MAX}),
                "bool" => json!({"type":"boolean"}),
                "str" => json!({"type":"string"}),
                _ => unreachable!("only scalar fields are admitted"),
            };
            if !description.is_empty() {
                property["description"] = json!(description);
            }
            properties.insert(name.clone(), property);
            required.push(name);
        }
        json!({
            "name": self.name, "description": self.description.as_ref(),
            "inputSchema": {"type":"object", "properties":properties, "required":required,
                            "additionalProperties":false}
        })
    }

    pub fn arguments(&self, input: &Map<String, Value>) -> Result<Vec<String>, String> {
        let mut values = Vec::with_capacity(self.params.len());
        for (field, ty, _) in self.params.iter() {
            let value = input
                .get(field)
                .ok_or_else(|| format!("{}: missing {field}", self.name))?;
            let text = match ty.as_str() {
                "int" => value.as_i64().map(|n| n.to_string()),
                "bool" => value.as_bool().map(|b| b.to_string()),
                "str" => value.as_str().map(str::to_owned),
                _ => None,
            };
            values.push(text.ok_or_else(|| format!("{}: expected {ty} for {field}", self.name))?);
        }
        if input.len() != values.len() {
            return Err(format!("{}: unexpected input field", self.name));
        }
        Ok(values)
    }

    pub fn editor_field(&self) -> Result<&str, String> {
        if let [(field, ty, _)] = self.params.as_ref()
            && ty == "str"
        {
            return Ok(field);
        }
        Err(format!(
            "{}: an editor action requires exactly one str field",
            self.name
        ))
    }

    pub fn button(&self, args: &[String]) -> Result<Map<String, Value>, String> {
        let Some((name, values)) = args.split_first() else {
            return Err("missing button payload".into());
        };
        if name != &self.input || values.len() != self.params.len() {
            return Err(format!(
                "{}: expected button input {}",
                self.name, self.input
            ));
        }
        self.params
            .iter()
            .zip(values)
            .map(|((field, ty, _), s)| {
                let value = match ty.as_str() {
                    "int" => s.parse::<i64>().ok().map(Value::from),
                    "bool" => s.parse::<bool>().ok().map(Value::from),
                    "str" => Some(Value::String(s.clone())),
                    _ => None,
                }
                .ok_or_else(|| format!("{}: invalid {field} value", self.name))?;
                Ok((field.clone(), value))
            })
            .collect()
    }
}
