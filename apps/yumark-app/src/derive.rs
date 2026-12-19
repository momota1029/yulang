//! Lower the application-only input derive and explicit tool registrations.
//! Runtime data is passed as VM arguments, never interpolated into source.
use crate::declaration::{self, Declaration, Input};
use std::ops::Range;

pub(crate) struct Source {
    pub text: String,
    pub tools: Vec<Declaration>,
    // Ordinary source spans on either side of each generated section.
    spans: Vec<(Range<usize>, usize)>,
}

impl Source {
    pub fn lower(original: &str) -> Result<Self, String> {
        let root = declaration::parse(original)?;
        let (tools, inputs) = declaration::declarations(&root, original)?;
        let mut edits: Vec<_> = declaration::editable_editors(&root)
            .map(|at| (at..at, "_with_action".to_owned()))
            .collect();
        for input in inputs {
            let at = input.after_struct;
            edits.push((at..at, implementation(&input)));
            edits.push((input.derives, String::new()));
        }
        for tool in &tools {
            edits.push((tool.registration.clone(), registration(tool)));
        }
        edits.sort_by_key(|(range, _)| range.start);
        let mut text = String::from(concat!(
            include_str!("../yu/mcp.yu"),
            "\n",
            include_str!("../yu/screen.yu"),
            "\n"
        ));
        let mut spans = vec![];
        let mut start = 0;
        for (range, snippet) in edits {
            let pos = text.len();
            text.push_str(
                original
                    .get(start..range.start)
                    .ok_or("overlapping declarations")?,
            );
            spans.push((pos..text.len(), start));
            text.push_str(&snippet);
            start = range.end;
        }
        let pos = text.len();
        text.push_str(&original[start..]);
        spans.push((pos..text.len(), start));
        Ok(Self { text, tools, spans })
    }

    pub fn diagnostic(
        &self,
        original: &str,
        err: yu_core::effect::nominal::syntax::Diagnostic,
    ) -> String {
        let reason = if let Some(origins) = err.origins.as_deref() {
            format!(
                "expected {}, got {}",
                origins.expected.ty, origins.actual.ty
            )
        } else if let Some(shape) = err.shape.as_deref() {
            shape.to_string()
        } else {
            format!("{:?}", err.cause)
        };
        if let Some(file) = err.source {
            return format!("{} · {reason}", file.display());
        }
        let map = |range: &Range<usize>| {
            self.spans
                .iter()
                .find(|(r, _)| r.contains(&range.start))
                .map(|(r, start)| {
                    start + (range.start - r.start)..start + (range.end.min(r.end) - r.start)
                })
        };
        let position = err
            .origins
            .as_ref()
            .filter(|o| o.actual.source.is_none())
            .and_then(|o| map(&o.actual.range))
            .or_else(|| map(&err.range));
        match position {
            Some(pos) => declaration::at(original, pos, &reason),
            None => format!("generated Yulang · {reason}"),
        }
    }
}

// The typed button payload carries the nominal type, followed by fields
// in declaration order. Check the type before exposing the button.
fn implementation(input: &Input) -> String {
    let name = &input.name;
    let mut values = vec![format!("\"{name}\"")];
    for (key, ty, _) in input.params.iter() {
        let suffix = if ty == "str" { "" } else { ".show" };
        values.push(format!("item.{key}{suffix}"));
    }
    format!(
        "\nimpl McpInput {name}:\n    our item.mcp_values _ = screen_args [{}]\n",
        values.join(", ")
    )
}

fn registration(tool: &Declaration) -> String {
    let mut binder = "packet".to_owned();
    while binder == tool.function || binder == tool.input {
        binder.push('_');
    }
    let mut fields = String::new();
    for (index, (field, ty, _)) in tool.params.iter().enumerate() {
        let cast = match ty.as_str() {
            "int" => "mcp::integer ",
            "bool" => "mcp::boolean ",
            _ => "",
        };
        fields.push_str(&format!("{field}:{cast}{binder}[{index}],"));
    }
    format!(
        "mcp::tool \"{name}\": \\{binder} -> {{ print \"{name}\\n\"; {}: {} {{{fields}}} }}",
        tool.function,
        tool.input,
        name = tool.name
    )
}
