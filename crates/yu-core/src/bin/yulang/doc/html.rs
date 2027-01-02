use super::{Prelude, index::Entry};
use std::io::Write;
use yu_core::effect::nominal::syntax::script::Host;
use yu_syntax::{SyntaxKind as K, SyntaxNode, WalkEvent};

pub(super) fn render(
    lib: &Prelude,
    entries: &[Entry],
    standard: bool,
    out: &mut impl Write,
) -> Result<(), String> {
    let template = include_str!("entry.yu");
    let script = lib
        .compile_script(template.into())
        .map_err(|e| format!("documentation template: {} {:?}", e.summary(), e.range))?;
    let count = entries.iter().filter(|e| e.ty.is_some()).count();
    writeln!(
        out,
        "{}<h1>{}</h1><p>{} declarations · {count} inferred types</p></header><main>",
        include_str!("start.html"),
        if standard {
            "Standard library"
        } else {
            "API reference"
        },
        entries.len()
    )
    .map_err(|e| e.to_string())?;
    // Bound the VM's argument list and reuse the same checked template.
    for (chunk, rows) in entries.chunks(64).enumerate() {
        let mut args = Vec::with_capacity(rows.len() * 6);
        for (n, row) in rows.iter().enumerate() {
            let mut body = String::new();
            for doc in &row.documents {
                fragment(doc, &mut body);
            }
            args.extend([
                (chunk * 64 + n + 1).to_string(),
                row.title(standard),
                format!("{}:{}", row.file, row.line),
                row.header.clone(),
                row.ty.clone().unwrap_or_default(),
                body,
            ]);
        }
        script
            .run_with_args(out, 1024, Host::Preview, &args)
            .map_err(|e| format!("documentation template: {}", crate::runtime_error(e)))?;
    }
    out.write_all(
        concat!(
            "</main>\n<footer>Generated with Yuami and Yumark</footer>\n<script type=\"module\">\n",
            include_str!("type-search.mjs"),
            include_str!("end.html"),
        )
        .as_bytes(),
    )
    .map_err(|e| e.to_string())
}

// The CST already knows where code, comments and markup begin. Translate
// the inert subset only. In particular a command in a library comment is
// never inserted into the executable template, even inside a code fence.
fn fragment(doc: &SyntaxNode, out: &mut String) {
    out.push_str("<div class='doc'>");
    let mut events = doc.preorder_with_tokens();
    while let Some(event) = events.next() {
        let (element, enter) = match event {
            WalkEvent::Enter(e) => (e, true),
            WalkEvent::Leave(e) => (e, false),
        };
        let tags = match element.kind() {
            K::YmParagraph => ("<p>", "</p>"),
            K::YmHeading => ("<h3>", "</h3>"),
            K::YmInlineCode => ("<code>", "</code>"),
            K::YmEmphasis => ("<em>", "</em>"),
            K::YmStrong => ("<strong>", "</strong>"),
            K::YmList => ("<ul>", "</ul>"),
            K::YmListItem => ("<li>", "</li>"),
            K::YmQuoteBlock => ("<blockquote>", "</blockquote>"),
            K::YmCodeFence => ("<pre><code>", "</code></pre>"),
            K::YmCodeDelimiter
            | K::YmStrongMarker
            | K::YmEmphasisMarker
            | K::YmListMarker
            | K::YmHeadingMarker
            | K::YmQuotePrefix
            | K::YmQuoteFenceMarker
            | K::YmFenceMarker => continue,
            K::YmCodeFenceInfo => {
                if enter {
                    events.skip_subtree();
                }
                continue;
            }
            _ => {
                if enter && let Some(t) = element.as_token() {
                    for c in t.text().chars() {
                        match c {
                            '&' => out.push_str("&amp;"),
                            '<' => out.push_str("&lt;"),
                            '>' => out.push_str("&gt;"),
                            _ => out.push(c),
                        }
                    }
                }
                continue;
            }
        };
        out.push_str(if enter { tags.0 } else { tags.1 });
    }
    out.push_str("</div>");
}
