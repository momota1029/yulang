//! Publish complete typeset alternatives from a single checked manuscript.
//! Only rendered cells and the read decisions needed to select them travel.
use super::{Assets, Frame, Outlines, escape, pack, script_tag};
use anyhow::{Context, Result, ensure};
use regex::Regex;
use std::{fmt::Write, sync::LazyLock};
use yu_core::typeset::html::{Page, inputs::Controls};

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
    strip: bool,
    scripts: Option<Assets<'_>>,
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
            if strip {
                *html = Page::without_source(std::mem::take(html));
            }
        }
    }
    if strip {
        frame.strip_source();
    }

    let mut bar = String::from(
        "<div data-choices data-bounded role=\"group\" aria-label=\"図と式の入力\" hidden>\n",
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
    let data = pack(&serde_json::to_vec(&controls.slots)?)?;
    let js = include_str!("../../../web/paper/bounded.js");
    let script = format!("(() => {{\nconst data = \"{data}\";\n{js}\n}})();");
    frame.finish(&outlines, &script_tag(scripts, script)?)
}

#[test]
fn only_rendered_tags_identify_slots() {
    let article = concat!(
        "<span data-source='1:2'> data-paper-slot='0'&lt;g data-paper-slot='1'&gt;</span>",
        "<svg><g data-paper-slot='2'><text> data-paper-slot='3'</text></g></svg>",
        "<span data-formula='' class='rhs' data-paper-slot='4'></span>",
    );
    assert!(slot_ids(article).eq(["2", "4"]));
}
