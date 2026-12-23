use super::super::{K, checked_file, surface::project};
use super::*;
use std::sync::Arc;
use yu_syntax::{SyntaxEnvironment, scan_header};

fn document(src: &str) -> Document {
    let src: Arc<str> = src.into();
    let parsed = checked_file(
        src.clone(),
        Arc::new(scan_header(src.clone())),
        Arc::new(SyntaxEnvironment::empty()),
    )
    .unwrap();
    let root = project(&parsed).unwrap().root;
    assert_eq!(root.text().to_string(), src.as_ref());
    quotation(
        &root
            .descendants()
            .find(|n| {
                matches!(
                    n.kind(),
                    K::InlineDocumentExpression | K::BlockDocumentExpression
                )
            })
            .unwrap(),
    )
    .unwrap()
}

#[test]
fn prose_dashes_keep_original_spans() {
    let src = "'[頁 12--34, X---Y / A-B, https://example.org/x--y 末]";
    let Document::Inline(items) = document(src) else {
        panic!()
    };
    let [Leaf::Text { value, span }] = items.as_slice() else {
        panic!("{items:?}")
    };
    assert_eq!(value, "頁 12–34, X—Y / A-B, https://example.org/x--y 末");
    assert_eq!(&src[span.clone()], &src[2..src.len() - 1]);
}

#[test]
fn inline_runs_keep_original_spans() {
    let src = "my doc = '[前 後\n文\\eq;。]";
    let Document::Inline(items) = document(src) else {
        panic!()
    };
    let [
        Leaf::Text { value, span },
        Leaf::Embedded(eq),
        Leaf::Text { value: last, .. },
    ] = items.as_slice()
    else {
        panic!("{items:?}")
    };
    assert_eq!(value, "前 後\n文");
    assert_eq!(&src[span.clone()], value);
    assert_eq!(
        &src[std::ops::Range::<usize>::from(eq.text_range())],
        "\\eq;"
    );
    assert_eq!(last, "。");
    let Document::Inline(empty) = document("'[]") else {
        panic!()
    };
    assert!(
        matches!(empty.as_slice(),[Leaf::Text{value,span}] if value.is_empty() && span.is_empty())
    );
}

#[test]
fn blank_lines_decide_the_position_before_rendering() {
    let Document::Block(items) = document("'{ここで\n\\eq; とする。\r\n \r\n \\eq; \n\n\\eq;。}")
    else {
        panic!()
    };
    assert!(
        matches!(items.as_slice(),[Paragraph::Inline(a),Paragraph::Standalone(_),Paragraph::Inline(b)] if a.len()==3 && b.len()==2),
        "{items:?}"
    );
}
