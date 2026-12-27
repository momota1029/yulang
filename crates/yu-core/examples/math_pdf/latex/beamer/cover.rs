//! Keep cover fields and section titles in Beamer's own commands.
use super::super::text;
use super::{Paper, Span, Tex, take_text};
use std::fmt::Write;

fn option(s: &str) -> Tex {
    if s.is_empty() {
        return Ok(String::new());
    }
    let name = text::heading(s)?;
    Ok(if name.contains(']') {
        format!("[{{{name}}}]")
    } else {
        format!("[{name}]")
    })
}

pub(super) fn section(paper: &mut Paper, section: &Span) -> Result<(), String> {
    let short = if section.name == section.text {
        ""
    } else {
        section.name
    };
    let title = text::heading(&section.text)?;
    writeln!(paper.body, "\\section{}{{{title}}}", option(short)?).unwrap();
    Ok(())
}

pub(super) fn declare(paper: &mut Paper, mut fields: &[Span]) -> Result<(), String> {
    let mut result = String::new();
    let mut previous = "";
    let mut dated = false;
    while let Some((field, rest)) = fields.split_first() {
        let name = field.text.as_str();
        if field.kind != "cover-field"
            || !matches!(name, "title" | "subtitle" | "author" | "institute" | "date")
        {
            return Err(format!("unexpected {} inside a title page", field.kind));
        }
        fields = rest;
        dated |= name == "date";
        if previous == name {
            result.push_str(r"\\");
            if field.level > 8000 {
                return Err("invalid title line gap".into());
            }
            if field.level > 0 {
                let sign = if field.family == "tighter" { -1. } else { 1. };
                write!(result, "[{}ex]", sign * field.level as f64 / 1000.).unwrap();
            } else {
                // A heading beginning with '[' must not be read as a dimension.
                result.push_str("{}");
            }
            result.push_str("\n  ");
        } else {
            if !previous.is_empty() {
                result.push_str("}\n");
            }
            write!(result, "\\{name}{}{{", option(field.name)?).unwrap();
        }
        if fields.first().is_some_and(|f| f.kind == "paragraph") {
            fields = &fields[1..];
        }
        let body = take_text(&mut fields, &mut paper.index)?;
        result.push_str(body.trim());
        previous = name;
    }
    if !previous.is_empty() {
        result.push_str("}\n");
    }
    if !dated {
        result.push_str("\\date{}\n");
    }
    // A later title page can supply a new date, title or speaker.
    if paper.front.is_empty() {
        paper.front = result;
    } else if result != paper.front {
        paper.body.push_str(&result);
    }
    Ok(())
}
