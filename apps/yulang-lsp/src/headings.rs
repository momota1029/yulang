//! The document outline is lexical. It can be requested during recovery,
//! without evaluating a manuscript or interpreting its author's heading().
use crate::positions::Lines;
use lsp_types::{SymbolKind, Url};
use serde_json::{Value, json};
use std::ops::Range;
use yu_core::effect::nominal::syntax::script::editor::{File, Heading};

fn selection(h: &Heading) -> &Range<usize> {
    h.title.as_ref().or(h.key.as_ref()).unwrap_or(&h.marker)
}

struct Section {
    end: usize,
    parent: Option<usize>,
}

// A skipped level attaches to the nearest shallower heading. A nested
// quotation can have its own # without closing the enclosing section.
fn sections(headings: &[Heading]) -> Vec<Section> {
    let mut open: Vec<usize> = Vec::new();
    let mut sections: Vec<Section> = Vec::with_capacity(headings.len());
    for (i, next) in headings.iter().enumerate() {
        while let Some(&j) = open.last() {
            let prev = &headings[j];
            if prev.document == next.document && prev.marker.len() >= next.marker.len() {
                sections[j].end = next.start;
            } else if prev.document.contains(&next.start) {
                break;
            }
            open.pop();
        }
        sections.push(Section {
            end: next.document.end,
            parent: open.last().copied(),
        });
        open.push(i);
    }
    sections
}

pub fn outline(file: &File, lines: &Lines<'_>, uri: &Url, hierarchical: bool) -> Value {
    let items = &file.headings;
    let sections = sections(items);
    let name = |heading: &Heading| &file.text[selection(heading).clone()];
    let kind = SymbolKind::NAMESPACE;
    if !hierarchical {
        return Value::Array(
            items
                .iter()
                .zip(sections)
                .map(|(h, section)| {
                    let mut symbol = json!({
                        "name":name(h), "kind":kind,
                        "location":{"uri":uri, "range":lines.range(selection(h))},
                    });
                    if let Some(parent) = section.parent {
                        symbol["containerName"] = name(&items[parent]).into();
                    }
                    symbol
                })
                .collect(),
        );
    }

    // Assemble children once, in reverse source order. The last bucket
    // holds the roots. No recursion for arbitrarily long runs of '#'.
    let root = items.len();
    let mut children = vec![Vec::new(); root + 1];
    for (i, h) in items.iter().enumerate().rev() {
        let section = &sections[i];
        let end = h.key.as_ref().unwrap_or(&h.marker).end;
        let mut symbol = json!({
            "name":name(h), "kind":kind, "detail":file.text[h.marker.start..end],
            "range":lines.range(&(h.marker.start..section.end)),
            "selectionRange":lines.range(selection(h)),
        });
        if !children[i].is_empty() {
            children[i].reverse();
            symbol["children"] = Value::Array(std::mem::take(&mut children[i]));
        }
        children[section.parent.unwrap_or(root)].push(symbol);
    }
    let mut roots = children.pop().unwrap();
    roots.reverse();
    Value::Array(roots)
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::path::Path;
    use yu_core::effect::nominal::syntax::Prelude;

    fn symbols(source: &str, nested: bool) -> Value {
        let index =
            Prelude::standard()
                .unwrap()
                .analyze(Path::new("outline.yu"), source.into(), None);
        let uri = Url::parse("file:///outline.yu").unwrap();
        outline(&index.files[0], &Lines::new(source), &uri, nested)
    }

    #[test]
    fn flat_clients_get_title_locations_and_the_immediate_container() {
        let source = "...\r\n\r\n#:key\r\n  ### 小🦋\r\n#### 末\r\n# 次";
        let rows = symbols(source, false);
        assert_eq!(rows.as_array().unwrap().len(), 4);
        assert_eq!(rows[0]["name"], "key");
        assert_eq!(rows[1]["containerName"], "key");
        assert_eq!(rows[2]["containerName"], "小🦋");
        assert_eq!(
            rows[1]["location"],
            json!({
                "uri": "file:///outline.yu",
                "range": {"start":{"line":3,"character":6},"end":{"line":3,"character":9}}
            })
        );
        assert!(rows[3].get("containerName").is_none());
    }

    #[test]
    fn only_executable_headers_survive_syntax_recovery() {
        let source = r#"---
# In a doc comment
---
my s = """
# In a string
"""
my q = '{
## Quoted
Body
}

...

# Manuscript
```text
# In a raw fence
```
## After the error
"#;
        let rows = symbols(source, true);
        assert_eq!(rows.as_array().unwrap().len(), 2);
        assert_eq!(rows[0]["name"], "Quoted");
        assert_eq!(rows[0]["range"]["end"], json!({"line":9,"character":0}));
        assert_eq!(rows[1]["name"], "Manuscript");
        let children = rows[1]["children"].as_array().unwrap();
        assert_eq!(children.len(), 1);
        assert_eq!(children[0]["name"], "After the error");
    }

    #[test]
    fn a_block_argument_has_its_own_heading_levels() {
        let rows = symbols(
            "...\n\n# Main\n\\note{\n# Inside\n}\n### Child\n# Last",
            true,
        );
        let nested = &rows[0]["children"];
        assert_eq!(nested[0]["name"], "Inside");
        assert_eq!(nested[0]["range"]["end"], json!({"line":5,"character":0}));
        assert_eq!(nested[1]["name"], "Child");
        assert_eq!(rows[1]["name"], "Last");
    }
}
