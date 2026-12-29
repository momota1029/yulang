//! Preamble for a document with explicitly coloured links.
use super::super::scene::references::LinkColors;
use std::fmt::Write;

// This is a document setting, including when every body block is a frame.
// Extract it before grouping spans into slides or theorem environments.
pub(super) fn take(spans: &mut Vec<super::Span<'_>>) -> Result<Option<LinkColors>, String> {
    let setting = |part: &super::Span<'_>| {
        part.kind == "statement-end"
            && part.family == "layout"
            && part.name.starts_with("link-colors ")
    };
    let mut colors = None;
    for part in spans.iter().filter(|part| setting(part)) {
        colors = Some(LinkColors::read(&part.name["link-colors ".len()..])?);
    }
    if colors.is_some() {
        spans.retain(|part| !setting(part));
    }
    Ok(colors)
}

pub(super) fn setup(out: &mut String, colors: LinkColors, beamer: bool, outline: bool) {
    // Keep package order (notably float, hyperref, pxjahyper) and driver
    // options such as setpagesize=false. Beamer loads hyperref itself.
    if beamer {
        *out = out.replace("\\hypersetup{hidelinks}\n", "");
    } else if let Some(start) = out.find(r"\usepackage[hidelinks") {
        let at = start + r"\usepackage[".len();
        out.replace_range(at..at + "hidelinks".len(), "colorlinks");
        if !out[..start].contains("{xcolor}") {
            out.insert_str(start, "\\usepackage{xcolor}\n");
        }
    }
    let mut names = Vec::new();
    let mut options = Vec::new();
    if beamer {
        options.push("colorlinks=true".into());
    }
    for (key, name, rgb) in [
        ("linkcolor", "DocumentLink", colors.link),
        ("citecolor", "CitationLink", colors.cite),
        ("urlcolor", "WebsiteLink", colors.url),
    ] {
        let name = if let Some((_, seen)) = names.iter().find(|(value, _)| *value == rgb) {
            *seen
        } else {
            let [r, g, b] = rgb;
            writeln!(
                out,
                r"\definecolor{{{name}}}{{HTML}}{{{r:02X}{g:02X}{b:02X}}}"
            )
            .unwrap();
            names.push((rgb, name));
            name
        };
        options.push(format!("{key}={name}"));
    }
    if outline && colors.toc != "section" {
        options.push(format!("linktoc={}", colors.toc));
    }
    writeln!(out, r"\hypersetup{{{}}}", options.join(",")).unwrap();
}

#[test]
fn the_preamble_shares_the_checked_palette_and_keeps_driver_options() {
    let mut out = String::from("\\usepackage[hidelinks,setpagesize=false]{hyperref}\n");
    setup(
        &mut out,
        LinkColors::read("#123456 123456 ABCDEF all").unwrap(),
        false,
        true,
    );
    assert!(out.starts_with(
        "\\usepackage{xcolor}\n\\usepackage[colorlinks,setpagesize=false]{hyperref}\n"
    ));
    assert_eq!(out.matches(r"\definecolor").count(), 2);
    assert!(out.contains(r"\definecolor{WebsiteLink}{HTML}{ABCDEF}"));
    assert!(out.contains(r"\hypersetup{linkcolor=DocumentLink,citecolor=DocumentLink,urlcolor=WebsiteLink,linktoc=all}"));
}
