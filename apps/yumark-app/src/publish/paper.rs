//! Publish the actual SVG, MathML, figures and text painted by math_pdf.
//! Varying a choice cannot change the document outside those cells.
use super::{Assets, escape, pack, script_tag};
use anyhow::{Context, Result, ensure};
use std::{collections::HashSet, path::Path};

mod bounded;
mod frame;
mod input;
mod preset;
pub(super) use input::editable;
pub(super) use preset::Inputs;
mod render;
use frame::{Frame, Outlines};

pub(super) fn build(
    source: &Path,
    assets: Assets<'_>,
    choices: &[String],
    initial: Option<&str>,
    strip: bool,
    external: bool,
) -> Result<String> {
    let start = match initial {
        Some(value) => {
            ensure!(choices.len() >= 2, "A slider needs two or more choices.");
            choices
                .iter()
                .position(|s| s == value)
                .context("Initial value is not among the choices.")?
        }
        None => 0,
    };
    let mut unique = HashSet::new();
    ensure!(
        choices
            .iter()
            .all(|s| !s.trim().is_empty() && !s.contains('\0') && unique.insert(s)),
        "Expected distinct, nonempty choices."
    );
    let (mut frames, outlines, controls) = render::frames(source, assets.temp, choices)?;
    if !controls.slots.is_empty() {
        ensure!(
            choices.is_empty() && frames.len() == 1,
            "Expected one paper with bounded inputs."
        );
        return bounded::publish(
            frames.pop().unwrap(),
            outlines,
            controls,
            strip,
            external.then_some(assets),
        );
    }
    compose(
        frames,
        outlines,
        choices,
        start,
        initial.is_some(),
        strip,
        external.then_some(assets),
    )
}

fn compose(
    mut frames: Vec<Frame>,
    outlines: Outlines,
    choices: &[String],
    start: usize,
    slider: bool,
    strip: bool,
    scripts: Option<Assets<'_>>,
) -> Result<String> {
    ensure!(
        frames.len() == choices.len().max(1) && start < frames.len(),
        "Invalid choices."
    );
    let first = &frames[start];
    for frame in &frames {
        first.check_layout(frame)?;
    }
    let indices: Vec<_> = (0..first.page.cells.len())
        .filter(|&i| {
            frames
                .iter()
                .any(|f| f.page.cells[i] != first.page.cells[i])
        })
        .collect();
    ensure!(
        !indices.is_empty() || frames.len() == 1,
        "No content varies between choices."
    );
    if strip {
        for frame in &mut frames {
            frame.strip_source();
        }
    }
    let mut host = String::new();
    if let Some(&index) = indices.first() {
        let parts: Vec<_> = frames
            .iter()
            .enumerate()
            .map(|(n, f)| {
                (n != start).then(|| {
                    indices
                        .iter()
                        .map(|&i| f.page.cells[i].as_str())
                        .collect::<String>()
                })
            })
            .collect();
        let (control, templates, js) = if slider {
            let label = escape(&choices[start])?;
            let max = choices.len() - 1;
            let bar = format!(
                r#"<input type="range" min="0" max="{max}" value="{start}" aria-label="値を選択" aria-valuetext="{label}"><output>{label}</output>"#
            );
            let data = pack(&serde_json::to_vec(&(choices, parts))?)?;
            let js = include_str!("../../web/paper/slider.js");
            (
                bar,
                String::new(),
                format!("(() => {{\nconst data = \"{data}\";\n{js}\n}})();"),
            )
        } else {
            let mut bar = String::new();
            for (i, label) in choices.iter().enumerate() {
                bar.push_str(&format!(
                    r#"<button type="button" aria-pressed="{}">{}</button>"#,
                    i == 0,
                    escape(label)?
                ));
            }
            let mut extra = String::new();
            for alt in parts.into_iter().flatten() {
                extra.push_str(&format!("<template>{alt}</template>"));
            }
            let js = include_str!("../../web/paper/choices.js");
            (bar, extra, format!("(() => {{\n{js}\n}})();"))
        };
        let bar = format!("<nav data-choices aria-label=\"値を選択\" hidden>{control}</nav>\n");
        let first = &mut frames[start];
        first.controls(index, &bar, include_str!("../../web/paper/choices.css"))?;
        for i in indices {
            first.page.cells[i] = first.page.cells[i].replacen(' ', " data-choice-cell ", 1);
        }
        host = format!("{templates}{}\n", script_tag(scripts, &js)?);
    }
    frames.swap_remove(start).finish(&outlines, &host)
}

#[cfg(test)]
mod tests {
    use super::*;
    fn sample(text: &str) -> String {
        format!(
            "<html><body>\n<p data-source='title'><span data-source='range'>{text}</span></p></body></html>\n"
        )
    }
    fn buttons(a: &str, b: &str) -> Result<String> {
        let mut shapes = Outlines::default();
        let frames = vec![Frame::read(a, &mut shapes)?, Frame::read(b, &mut shapes)?];
        compose(
            frames,
            shapes,
            &["$&".into(), "</button><b>".into()],
            0,
            false,
            false,
            None,
        )
    }
    #[test]
    fn validate_before_stripping_locations() {
        let (a, b) = (sample("one"), sample("two"));
        assert!(buttons(&a, &a).is_err());
        assert!(buttons(&a, &b.replace("<p ", "<hr><p ")).is_err());
        assert!(buttons(&a, &b.replace("range", "moved")).is_err());
        let result = buttons(&a, &b).unwrap();
        assert!(result.contains("$&amp;") && result.contains("&lt;/button&gt;&lt;b&gt;"));
        assert!(!result.contains("<b>"));
        assert!(result.find("<nav").unwrap() < result.find("<p ").unwrap());
    }

    #[test]
    fn slider_keeps_the_initial_page_readable_and_strips_every_frame() {
        use base64::{Engine, prelude::BASE64_STANDARD};
        use std::io::Read;
        let mut shapes = Outlines::default();
        let frames = ["a", "b"].map(|v| Frame::read(&sample(v), &mut shapes).unwrap());
        let html = compose(
            frames.into(),
            shapes,
            &["a".into(), "b".into()],
            1,
            true,
            true,
            None,
        )
        .unwrap();
        assert!(html.contains("value=\"1\"") && html.contains(">b</span>"));
        assert!(!html.contains("data-source="));
        let data = html
            .split_once("const data = \"")
            .unwrap()
            .1
            .split('"')
            .next()
            .unwrap();
        let raw = BASE64_STANDARD.decode(data).unwrap();
        let mut json = String::new();
        flate2::read::GzDecoder::new(raw.as_slice())
            .read_to_string(&mut json)
            .unwrap();
        assert_eq!(
            serde_json::from_str::<serde_json::Value>(&json).unwrap(),
            serde_json::json!([["a", "b"], ["<span>a</span>", null]])
        );
    }
}
