//! Render real markup for the first frame, including all Inbox contents.
use super::{Assets, WebMode, escape, script_tag, wasm};
use anyhow::{Context, Result, ensure};
use std::{collections::BTreeMap, fs, path::Path};
use yumark_app::{App, screen::Node};

pub(super) fn build(
    source: &Path,
    input: &Path,
    assets: Assets<'_>,
    mode: WebMode,
    external: bool,
) -> Result<String> {
    let text = fs::read_to_string(source)?;
    let app = App::new(&text).map_err(anyhow::Error::msg)?;
    let title = escape(
        input
            .file_stem()
            .and_then(|s| s.to_str())
            .context("expected UTF-8 title")?,
    )?;
    let mut templates = String::new();
    let (first, state, host) = if mode == WebMode::Precompute {
        let pages = app.precompute().map_err(anyhow::Error::msg)?;
        let first = pages.first().context("empty page graph")?;
        let initial = render(&first.screen, Some(&first.next))?;
        for page in &pages[1..] {
            templates.push_str("<template>");
            templates.push_str(&render(&page.screen, Some(&page.next))?);
            templates.push_str("</template>");
        }
        (
            initial,
            "aria-live=\"polite\"".into(),
            include_str!("../../web/pages.js").to_owned(),
        )
    } else {
        let first = render(app.screen(), None)?;
        let loader = wasm::loader(&text, &app, assets, mode, external)?;
        (
            first,
            format!("data-revision=\"{}\"", app.revision()),
            format!("{}\n{loader}", include_str!("../../web/screen.js")),
        )
    };
    let css = include_str!("../../web/screen.css");
    let layout = include_str!("../../web/layout.js");
    let script = script_tag(external.then_some(assets), format_args!("{layout}\n{host}"))?;
    Ok(format!(
        concat!(
            "<!doctype html><html lang=ja><meta charset=utf-8>",
            "<meta name=\"viewport\" content=\"width=device-width,initial-scale=1\">",
            "<title>{0}</title><style>{1}</style>",
            "<noscript><style>body{{padding-bottom:0}}button{{display:none}}.inbox::before{{content:attr(data-title)}}</style></noscript>",
            "<body><span role=\"status\"></span>",
            "<aside hidden><span role=\"alert\"></span><button id=\"discard\" hidden>入力を戻す</button></aside>",
            "<main><nav aria-label=\"Inbox\" hidden></nav><div id=\"screen\" tabindex=\"-1\" {2}>",
            "{3}</div></main>{4}{5}</body></html>",
        ),
        title, css, state, first, templates, script
    ))
}

fn render(screen: &[Node], next: Option<&BTreeMap<String, usize>>) -> Result<String> {
    let mut html = String::new();
    for node in screen {
        let key = match node.id() {
            Some(id) => format!(" data-id=\"{}\"", escape(id)?),
            None => String::new(),
        };
        match node {
            Node::Workspace { children }
            | Node::Inbox { children, .. }
            | Node::Column { children, .. }
            | Node::Row { children, .. } => {
                let (kind, label) = match node {
                    Node::Workspace { .. } => ("workspace", String::new()),
                    Node::Inbox { title, .. } => {
                        ("inbox", format!(" data-title=\"{}\"", escape(title)?))
                    }
                    Node::Column { .. } => ("column", String::new()),
                    Node::Row { .. } => ("row", String::new()),
                    _ => unreachable!(),
                };
                html.push_str(&format!("<section class=\"{kind}\"{key}{label}>"));
                html.push_str(&render(children, next)?);
                html.push_str("</section>");
            }
            Node::Text { text } => {
                html.push_str(&format!("<p class=\"text\">{}</p>", escape(text)?))
            }
            Node::Button { id, title, .. } => {
                let page = match next {
                    Some(pages) => format!(
                        " data-next=\"{}\"",
                        pages.get(id).context("missing button transition")?
                    ),
                    None => String::new(),
                };
                html.push_str(&format!(
                    "<button class=\"button\"{key}{page}>{}</button>",
                    escape(title)?
                ));
            }
            Node::Editor { id, value, action } => {
                let attrs = format!(" class=\"editor\" aria-label=\"{}\"{key}", escape(id)?);
                let text = escape(value)?;
                if let Some(action) = action {
                    ensure!(
                        next.is_none(),
                        "precomputed editor cannot accept free input"
                    );
                    // HTML strips the first newline after the opening tag.
                    html.push_str(&format!(
                        "<textarea{attrs} readonly data-action=\"{}\">\n{text}</textarea>",
                        escape(action)?
                    ));
                } else {
                    html.push_str(&format!("<output{attrs}>{text}</output>"));
                }
            }
        }
    }
    Ok(html)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn editor_preserves_leading_newline_and_escapes_the_end_tag() {
        let editor = Node::Editor {
            id: "<id>".into(),
            action: Some("a\"".into()),
            value: "\n</textarea>".into(),
        };
        let html = render(&[editor], None).unwrap();
        assert!(html.contains("data-action=\"a&quot;\">\n\n&lt;/textarea&gt;"));
        assert!(html.contains("data-id=\"&lt;id&gt;\""));
    }
    #[test]
    fn button_uses_its_own_transition() {
        let button = Node::Button {
            id: "n".into(),
            action: "next".into(),
            args: vec![],
            title: "&".into(),
        };
        let graph = BTreeMap::from([("n".to_owned(), 2)]);
        assert_eq!(
            render(&[button], Some(&graph)).unwrap(),
            "<button class=\"button\" data-id=\"n\" data-next=\"2\">&amp;</button>"
        );
    }
}
