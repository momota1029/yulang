use std::path::Path;

fn html(commands: &str) -> Result<String, String> {
    super::render_commands(commands, "", Path::new("article.yu"), &[])
}

#[test]
fn plain_tags_keep_exactly_the_authors_parentheses_and_stay_on_their_own_row() {
    let commands = concat!(
        "anchor equation first\nplain-tag A&B\ndisplay <mi>x</mi>\n",
        "plain-tag (RAW)\ndisplay <mi>y</mi>\n",
        "display <mi>z</mi>"
    );
    let out = super::with_images(commands, "", Path::new("article.yu"), &[], None, |cells| {
        Ok(vec![None; cells.len()])
    })
    .unwrap();
    assert!(out.contains("<span class='tag'>A&amp;B</span>"));
    assert!(out.contains("<span class='tag'>(RAW)</span>"));
    assert!(out.contains("<span class='tag'></span>"));
}

#[test]
fn publication_links_preserve_the_address_and_stay_inside_one_paragraph() {
    let out = html(
        "paragraph\nweb-url https://example.org/t--t?a='b'&c=4\ntext A & B\nend-link\ntext more",
    )
    .unwrap();
    assert!(out.contains("<a href='https://example.org/t--t?a=&#39;b&#39;&amp;c=4'>"));
    assert!(out.contains(">A &amp; B</span></a><span"));
    for invalid in [
        "paragraph\nweb-url file:///document.pdf\ntext a\nend-link",
        "paragraph\nweb-url https://user@example.org/\ntext a\nend-link",
        "paragraph\nweb-url https://example.org/\ntext a",
        "paragraph\nweb-url https://example.org/\nparagraph\nend-link",
        "paragraph\nweb-url https://example.org/\nweb-url https://other.org/\ntext a\nend-link",
        "paragraph\nend-link",
    ] {
        assert!(html(invalid).is_err(), "{invalid}");
    }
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

#[test]
fn list_tree_preserves_nested_mixed_groups_restarts_and_links() {
    let out = html(concat!(
        "section-level 1\nparagraph\nanchor section one\nheading Hello\n",
        "item 0 9\nparagraph\ntext Parent\n",
        "item 1 -\nparagraph\nref section one\n",
        "item 1 42\nparagraph\ntext Sub\n",
        "item 0 10\nparagraph\ntext Peer\nlist-end\n",
        "item 0 1\nparagraph\ntext Restart\nlist-end\n",
        "paragraph\ntext Tail\nitem 0 -\nparagraph\ntext Last"
    ))
    .unwrap();
    assert!(out.contains("<ol start='9'><li data-marker='9.'><p style=''>"));
    assert!(out.contains("</p>\n<ul><li data-marker='◦'><p style=''><a href='#p3'"));
    assert!(out.contains("</li></ul>\n<ol start='42'><li data-marker='42.'>"));
    assert!(out.contains("</li></ol>\n</li>\n<li data-marker='10.'>"));
    assert!(out.contains("</li></ol>\n<ol start='1'><li data-marker='1.'>"));
    assert!(out.contains("</li></ol>\n<p style=''>"));
    assert!(out.contains(">Last</span></p>\n</li></ul>"));
}

#[test]
fn list_rejects_malformed_markers_and_unattached_items() {
    for input in [
        "item 1 -\nparagraph",
        "item 0 -\nparagraph\ntext x\nitem 2 1\nparagraph",
        "item 0 1.\nparagraph",
        "item 0 1'\nparagraph",
        "item 0 -\ntext misplaced",
        "item 0 -",
        "list-end",
    ] {
        assert!(html(input).is_err(), "{input}");
        assert!(
            super::super::scene::Scene::flow(input, &[], 8).is_err(),
            "{input}"
        );
    }
}

#[test]
fn language_overrides_are_local_and_leave_nonwords_and_alignment_alone() {
    let out = html(concat!(
        "language-start en\tYu-Mark\texample\n",
        "block auto 0 0\nparagraph\ntext YuMark & example <example>\n",
        "block center 0 0\nparagraph\ntext Center\n",
        "language-end\nblock auto 0 0\nparagraph\ntext YuMark\n",
    ))
    .unwrap();
    assert!(out.contains("lang='en-US' style='text-align:justify;"));
    assert!(out.contains("lang='en-US' style='text-align:center;"));
    assert!(out.contains("Yu&shy;Mark</span> &amp; "));
    assert!(out.contains("hyphens:manual;overflow-wrap:normal'>example</span> &lt;example&gt;"));
    assert!(out.contains("<p style='text-align:start;"));
    assert!(out.contains(">YuMark</span></p>"));
    assert!(html("language-start en\tword\two-rd\nlanguage-end").is_err());
}
