use std::path::Path;

fn html(commands: &str) -> Result<String, String> {
    super::render_commands(commands, "", Path::new("article.yu"), &[])
}

#[test]
fn section_levels_keep_anchors_and_do_not_promote_captions_or_theorems() {
    let out = html(concat!(
        "section-level 1\nparagraph\nanchor section one\nheading Hello\n",
        "paragraph\nheading Theorem\ntext 1\n",
        "section-level 9\nparagraph\nheading Last"
    ))
    .unwrap();
    assert!(out.contains("<h1 style=''><strong id='p3'"));
    assert!(out.contains(">Hello</strong></h1>\n<p style=''><strong"));
    assert!(out.contains(">1</span></p>\n<h6 style=''><strong"));
    assert!(out.contains(">Last</strong></h6>\n"));
    assert!(html("section-level 0\nparagraph").is_err());
    assert!(html("section-level 2\ntext misplaced").is_err());
}
