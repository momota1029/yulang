//! A named input is a single UTF-8 sibling file. Reading it here keeps the
//! permission explicit. Reader requests contain values only, never paths.
use super::{Frame, Outlines, render};
use crate::publish::{Assets, WebMode, escape, script_tag, wasm};
use anyhow::{Context, Result, ensure};
use std::{collections::HashSet, fs, path::Path, process::Command};

pub(in crate::publish) fn editable(
    source: &Path,
    destination: &Path,
    assets: Assets<'_>,
    fields: &[String],
    mode: WebMode,
    strip: bool,
    external: bool,
) -> Result<String> {
    let mut inputs = Vec::new();
    let mut labels = String::new();
    let mut names = HashSet::new();
    let existing = destination.canonicalize().ok();
    for field in fields {
        let (label, name) = field.split_once('=').unwrap_or((field, field));
        ensure!(
            !label.trim().is_empty()
                && Path::new(name).file_name().is_some_and(|s| s == name)
                && !name.contains(['\\', '/', ':', '\0'])
                && names.insert(name),
            "Expected a unique sibling filename in --input {field:?}."
        );
        let path = source.with_file_name(name);
        ensure!(
            path.symlink_metadata().is_ok_and(|m| m.is_file()),
            "Expected a regular input file beside the manuscript: {}",
            path.display()
        );
        let actual = path.canonicalize()?;
        ensure!(
            actual != source && existing.as_ref() != Some(&actual),
            "Input {:?} must be distinct from the article and output.",
            name
        );
        let value =
            fs::read_to_string(&path).with_context(|| format!("read input {}", path.display()))?;
        labels.push_str(&editor(inputs.len(), label, &value)?);
        inputs.push((name, value));
    }
    let (renderer, _) = render::renderer()?;
    let request = assets.temp.join("inputs.json");
    fs::write(&request, serde_json::to_vec(&(strip, inputs))?)?;
    let output = assets.temp.join("article.html");
    let mut cmd = Command::new(renderer);
    if let Some(dir) = std::env::var_os("YUMARK_FONTS") {
        cmd.env("YUMARK_FONTS", fs::canonicalize(dir)?);
    }
    let status = cmd
        .current_dir(assets.temp)
        .arg("--html-input")
        .arg(source)
        .arg(&request)
        .arg(&output)
        .status()?;
    ensure!(
        status.success(),
        "The editable paper could not be typeset. Use a matching math_pdf."
    );
    let html = fs::read_to_string(&output)?;
    let seed = fs::read_to_string(output.with_extension("json"))?;
    // Initial glyphs have a permanent dictionary, so replacements never
    // invalidate references from the untouched part of the document.
    let mut outlines = Outlines::default();
    let mut frame = Frame::read(&html, &mut outlines)?;
    let page = &mut frame.page;
    ensure!(
        !page.cells.is_empty(),
        "An editable paper needs typeset content."
    );
    if strip {
        page.strip_source();
    }
    let files = if labels.contains("<textarea") {
        include_str!("../../../web/paper/files.js")
    } else {
        ""
    };
    let css = include_str!("../../../web/paper/input.css");
    let fields = format!(
        r#"<style>{css}</style>
<body>
<section data-paper-input hidden aria-label="入力">{labels}<div data-actions><span role="status"></span><button type="button" data-retry hidden>再試行</button><button type="button" data-reset hidden>初期値に戻す</button></div></section>
"#
    );
    page.gaps[0] = page.gaps[0].replacen("<body>\n", &fields, 1);
    for cell in &mut page.cells {
        *cell = cell.replacen(' ', " data-paper-cell ", 1);
    }
    let loader = wasm::paper(&seed, &html, assets, mode, external)?;
    let js = include_str!("../../../web/paper/input.js");
    let host = script_tag(
        external.then_some(assets),
        format_args!("(() => {{\n{js}\n{files}\n{loader}\n}})();"),
    )?;
    frame.finish(&outlines, &host)
}

fn editor(index: usize, label: &str, value: &str) -> Result<String> {
    let label = escape(label)?;
    let one = value
        .strip_suffix("\r\n")
        .or_else(|| value.strip_suffix('\n'))
        .unwrap_or(value);
    if !one.is_empty() && one.len() <= 32 && one.bytes().all(|b| b.is_ascii_digit()) {
        let ending = escape(&value[one.len()..])?.replace('\n', "&#10;");
        let size = one.len().clamp(4, 16);
        return Ok(format!(
            r#"<label><span>{label}</span><input inputmode="numeric" size="{size}" value="{one}" data-ending="{ending}"></label>"#
        ));
    }
    let rows = value.lines().count().clamp(2, 7);
    // The HTML parser discards the first LF after a textarea start.
    Ok(format!(
        concat!(
            "<div data-text><label for=\"yu-field-{0}\">{1}</label>",
            "<button type=\"button\" data-open aria-controls=\"yu-field-{0}\">ファイルを開く</button>",
            "<textarea id=\"yu-field-{0}\" rows=\"{2}\" wrap=\"off\">\n{3}</textarea></div>"
        ),
        index,
        label,
        rows,
        escape(value)?
    ))
}

#[test]
fn preserve_input_text_and_escape_labels() {
    let control = editor(7, "<label>&", "\n</textarea>\r\n<script>").unwrap();
    assert!(control.contains(r#"for="yu-field-7">&lt;label&gt;&amp;</label>"#));
    assert!(control.contains(">\n\n&lt;/textarea&gt;&#13;\n&lt;script&gt;</textarea>"));
    assert_eq!(control.matches("</textarea>").count(), 1);
    let number = editor(0, "n", "0042\r\n").unwrap();
    assert!(number.contains(r#"value="0042" data-ending="&#13;&#10;""#));
    assert!(editor(1, "n", "41\n42\n").unwrap().contains("<textarea"));
}
