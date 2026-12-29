//! The checked manuscript has already run. Keep each drawing layer in its
//! original paint order and lay out the *whole* enclosing formula for every
//! reachable combination of its substitutions. The base page is complete.
mod plan;
use super::{Formulas, drawing, formula_html, svg, validate};
pub(super) use plan::OPEN;
use plan::Variants;
use std::fmt::Write;
use yu_core::typeset::html::inputs::Controls;

#[cfg(test)]
mod tests;

/// Check links after all the reads, including ones later in the article.
/// A printed example must agree exactly with the state it opens.
pub(super) fn check_example(controls: &Controls, query: &str) -> Result<Vec<i32>, String> {
    let bad = || format!("invalid paper example {query:?}");
    let mut values = vec![None; controls.axes.len()];
    for pair in query.split('&') {
        let (key, raw) = pair.split_once('=').ok_or_else(bad)?;
        let i = controls
            .axes
            .iter()
            .position(|a| a.key == key)
            .ok_or_else(bad)?;
        let n: i32 = raw.parse().map_err(|_| bad())?;
        if raw != n.to_string() || values[i].replace(n).is_some() {
            return Err(bad());
        }
    }
    let values = values
        .into_iter()
        .collect::<Option<Vec<_>>>()
        .ok_or_else(bad)?;
    for (i, axis) in controls.axes.iter().enumerate() {
        let n = values[i];
        let high = axis.parent.map_or(axis.high, |p| values[p]);
        if !(axis.low..=high).contains(&n) {
            return Err(bad());
        }
    }
    Ok(values)
}

pub(super) fn formulas(
    controls: &mut Controls,
    raw: Formulas<'_>,
    page: String,
    images: impl FnOnce(&[svg::Formula<'_>]) -> Result<Vec<Option<String>>, String>,
) -> Result<String, String> {
    let mut pending = Vec::new();
    for (i, cell) in raw.cells.iter().enumerate() {
        if cell.content.contains(OPEN) {
            let values = Variants::prepare(controls, cell.content)?;
            for value in &values.content {
                validate(value)?;
                if value.is_empty() || value == "<mrow></mrow>" {
                    return Err("paper inputs need nonempty formula cells".into());
                }
            }
            pending.push((i, values));
        }
    }

    // The initial images occupy their ordinary positions. Append the other
    // unique cells to the same batch so all of them share the font tables.
    let mut base = Formulas {
        positions: raw.positions,
        cells: raw.cells,
        ..Default::default()
    };
    let mut extra = Vec::new();
    for (i, values) in &pending {
        let cell = &mut base.cells[*i];
        cell.content = &values.content[values.initial];
        if let Some(id) = values.slot {
            write!(base.positions[*i].attrs, " data-paper-slot='{id}'").unwrap();
            for (j, content) in values.content.iter().enumerate() {
                if j != values.initial {
                    extra.push((id, j, *i, svg::Formula { content, ..*cell }));
                }
            }
        }
    }
    let mut cells = base.cells.clone();
    cells.extend(extra.iter().map(|x| x.3));
    let mut rendered = images(&cells)?;
    if rendered.len() != cells.len() {
        return Err("wrong number of paper images".into());
    }
    for ((id, j, i, cell), image) in extra.into_iter().zip(rendered.drain(base.cells.len()..)) {
        let image = image.ok_or("missing typeset alternative for a paper formula")?;
        let mut html = String::new();
        formula_html(&mut html, cell, &base.positions[i].attrs, Some(&image));
        controls.slots[id].variants[j] = Some(html);
    }
    Ok(base.finish(page, |_| rendered))
}

pub(super) fn layers(
    controls: &mut Controls,
    out: &mut String,
    spec: &str,
    site: &str,
    style: &str,
    font: &str,
) -> Result<(), String> {
    let (size, records) = spec.split_once('\t').ok_or("missing paper drawing")?;
    let mut opened = false;
    let mut body = String::new();
    let mut remaining = drawing::LIMIT;
    let mut records = records.split('\t').peekable();
    while let Some(first) = records.next() {
        let mut largest = 0;
        let mut render = |marks: &str| -> Result<String, String> {
            if marks.is_empty() {
                return Ok(String::new());
            }
            let spec = format!("{size}\t{marks}");
            let drawing = drawing::read(&spec, remaining)?;
            largest = largest.max(drawing.cost);
            if !opened {
                drawing::open(out, &drawing, site, style, font);
                opened = true;
            }
            let mut children = String::new();
            drawing::parts(&mut children, drawing);
            Ok(children)
        };
        if first.starts_with(OPEN) {
            let values = Variants::prepare(controls, first)?;
            for (j, content) in values.content.iter().enumerate() {
                let marks = render(content)?;
                if let Some(id) = values.slot {
                    let group = format!("<g data-paper-slot='{id}'>{marks}</g>");
                    if j == values.initial {
                        body.push_str(&group);
                    } else {
                        controls.slots[id].variants[j] = Some(group);
                    }
                } else {
                    body.push_str(&marks);
                }
            }
        } else {
            let mut fixed = vec![first];
            while let Some(next) = records.next_if(|s| !s.starts_with(OPEN)) {
                fixed.push(next);
            }
            body.push_str(&render(&fixed.join("\t"))?);
        }
        remaining -= largest;
    }
    if !opened {
        return Err("empty paper drawing".into());
    }
    out.push_str(&body);
    out.push_str("</svg>");
    Ok(())
}
