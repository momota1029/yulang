//! Publish complete typeset alternatives from a single checked manuscript.
//! Only rendered cells and the read decisions needed to select them travel.
use super::{Frame, Outlines, Output, escape, pack, script_tag};
use anyhow::{Context, Result, ensure};
use regex::Regex;
use std::{fmt::Write, sync::LazyLock};
use yu_core::typeset::html::{Page, inputs::Controls};

mod embedded;
#[cfg(test)]
mod tests;

// A drawing label or an article about HTML may itself mention the attribute.
// Only recognize tags emitted by the compositor, never readers' text.
fn slot_ids(cell: &str) -> impl Iterator<Item = &str> {
    static TAG: LazyLock<Regex> = LazyLock::new(|| {
        Regex::new(r"<(?:span data-formula=''[^<>]*|g) data-paper-slot='([0-9]+)'>").unwrap()
    });
    TAG.captures_iter(cell).map(|c| c.get(1).unwrap().as_str())
}

pub(super) fn publish(
    mut frame: Frame,
    mut outlines: Outlines,
    mut controls: Controls,
    output: Output<'_>,
) -> Result<String> {
    // The HTML reader has already recognized the complete enclosing cells.
    // Place the controls before the first variable block, not inside an SVG.
    let mut first = None;
    let mut seen = vec![false; controls.slots.len()];
    for (i, cell) in frame.page.cells.iter().enumerate() {
        for name in slot_ids(cell) {
            let id = name.parse::<usize>().context("Invalid paper slot.")?;
            let used = seen.get_mut(id).context("Unexpected paper slot.")?;
            ensure!(!*used, "Repeated paper slot.");
            *used = true;
            first.get_or_insert(i);
        }
    }
    ensure!(seen.iter().all(|&ok| ok), "Missing typeset paper cell.");
    for (id, slot) in controls.slots.iter_mut().enumerate() {
        let initial = slot.choice.select(|i| controls.axes[i].initial);
        ensure!(
            initial.and_then(|i| slot.variants.get(i)) == Some(&None)
                && slot.variants.iter().filter(|v| v.is_none()).count() == 1,
            "Missing initial paper variant."
        );
        let marker = id.to_string();
        for html in slot.variants.iter_mut().flatten() {
            ensure!(
                slot_ids(html).eq([marker.as_str()]),
                "Mismatched paper variant."
            );
            if html.starts_with("<span data-formula=") {
                *html = outlines.share(html)?;
            } else {
                ensure!(html.starts_with("<g "), "Unexpected paper variant.");
            }
            if output.strip {
                *html = Page::without_source(std::mem::take(html));
            }
        }
    }
    if output.strip {
        frame.strip_source();
    }

    let (path, mut host) = reader(&controls, &output)?;
    let mut bar = format!(
        "<div data-choices data-bounded{path} role=\"group\" aria-label=\"図と式の入力\" hidden>\n",
    );
    for (i, axis) in controls.axes.iter().enumerate() {
        let key = escape(&axis.key)?;
        let label = escape(&axis.label)?;
        let high = axis.parent.map_or(axis.high, |j| controls.axes[j].initial);
        let parent = axis
            .parent
            .map_or_else(String::new, |j| format!(" data-parent=\"{j}\""));
        let (low, n) = (axis.low, axis.initial);
        writeln!(
            bar,
            r#"<div><label for="ym-input-{i}">{label}</label><input id="ym-input-{i}" type="range" name="{key}" min="{low}" max="{high}" value="{n}"{parent} autocomplete="off"><output for="ym-input-{i}">{n}</output></div>"#
        )?;
    }
    bar.push_str("</div>\n");
    let style = include_str!("../../../web/paper/bounded.css");
    frame.controls(first.context("No variable content.")?, &bar, style)?;
    let header = &mut frame.page.gaps[0];
    if let Some(i) = header.find("</title>") {
        let pos = i + "</title>".len();
        if output.scripts.is_some() {
            // Discover the external handler early. Its defer attribute keeps
            // execution after the last typeset cell has been parsed.
            header.insert_str(pos, &host);
            host.clear();
        } else if output.data.is_none() {
            // A one-file publication should not trigger a /favicon.ico lookup.
            header.insert_str(pos, r#"<link rel="icon" href="data:,">"#);
        }
    }
    frame.finish(&outlines, &host)
}

fn reader(controls: &Controls, output: &Output<'_>) -> Result<(String, String)> {
    // Keep the page-specific path on the controls so different manuscripts
    // can use the same external event handler.
    let mut rest = Vec::new();
    let mut prime = String::new();
    let (path, loader) = if let Some(files) = output.data {
        let packed = pack(&serde_json::to_vec(&controls.slots)?)?;
        let path = files.part("choices", packed)?;
        (
            format!(r#" data-variants="{path}""#),
            concat!(
                include_str!("../../../web/part.js"),
                "\n",
                include_str!("../../../web/paper/lazy.js"),
            )
            .to_owned(),
        )
    } else if output.scripts.is_some() {
        let packed = pack(&serde_json::to_vec(&controls.slots)?)?;
        (
            String::new(),
            format!("const load = () => unpack(\"{packed}\");"),
        )
    } else {
        let data = embedded::encode(controls)?;
        let mut loader = format!("const load = () => unpack(\"{}\");\n", data.first);
        if !data.rest.is_empty() {
            loader.push_str(include_str!("../../../web/paper/embedded.js"));
            rest = data.rest;
        }
        if data.prime {
            prime.push_str(include_str!("../../../web/paper/prime.js"));
        }
        if data.prime_rest {
            prime.push_str("document.addEventListener('DOMContentLoaded', () => idle(primeParts), {once:true});\n");
        }
        (String::new(), loader)
    };
    let js = include_str!("../../../web/paper/bounded.js");
    let mut host = script_tag(
        output.scripts,
        format_args!("(() => {{\n{loader}\n{js}\n{prime}}})();"),
    )?;
    for (index, data) in rest.iter().enumerate() {
        // Only base64, never manuscript HTML, enters this inert data block.
        write!(
            host,
            r#"<script type="application/octet-stream" data-paper-rest="{index}">{data}</script>"#
        )?;
    }
    Ok((path, host))
}
