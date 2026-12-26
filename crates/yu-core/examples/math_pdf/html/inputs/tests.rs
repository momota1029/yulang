use super::{Controls, check_example};
use crate::html::with_images;
use serde_json::{Value, json};
use std::path::Path;

fn part(names: &Value, first: i32, results: &[&str]) -> String {
    let data = json!([names, first, results])
        .to_string()
        .replace('<', "\\u003c");
    format!("<yu-choices>{data}</yu-choices>")
}

fn print(input: &str) -> Result<(String, Controls, Vec<String>), String> {
    let mut controls = Controls::default();
    let mut calls = Vec::new();
    let page = with_images(
        input,
        "",
        Path::new("article.yu"),
        &[],
        Some(&mut controls),
        |batch| {
            calls.extend(batch.iter().map(|cell| cell.content.to_string()));
            Ok(vec![Some("<svg></svg>".into()); batch.len()])
        },
    )?;
    Ok((page, controls, calls))
}

#[test]
fn only_reachable_whole_formulas_go_to_the_typesetter() {
    let d = json!(["d", "次元", 2, 3, 3]);
    let a = part(&json!([d]), 2, &["<mn>2</mn>", "<mn>3</mn>"]);
    let b = part(
        &json!([d, ["k", "項数", 1, 3, 2]]),
        1,
        &["<mn>1</mn>", "<mn>2</mn>", "<mn>3</mn>"],
    );
    let commands = format!(
        "paragraph\npaper-setting k=2&d=3\ntext 例\ninline {a}\ninline {b}\ninline <mfrac>{b}{a}</mfrac>"
    );
    let (page, controls, calls) = print(&commands).unwrap();
    assert_eq!(calls.len(), 2 + 3 + (2 + 3));
    assert!(!calls.iter().any(|s| s.contains("<mn>3</mn><mn>2</mn>")));
    assert_eq!(controls.slots.len(), 3);
    assert_eq!(controls.examples, [vec![3, 2]]);
    assert_eq!(page.matches("data-paper-slot=").count(), 3);
    assert!(page.contains("data-paper-example='k=2&amp;d=3'"));
    assert!(page.contains("<mfrac><mn>2</mn><mn>3</mn></mfrac>"));
    assert!(!page.contains("<yu-choices>"));
    let mixed = &controls.slots[2];
    for i in 2..=3 {
        for j in 1..=i {
            let n = mixed.choice.select(|x| [i, j][x]).unwrap();
            let cell = mixed.variants[n].as_deref().unwrap_or(&page);
            assert!(cell.contains(&format!("<mfrac><mn>{j}</mn><mn>{i}</mn></mfrac>")));
        }
    }
    for invalid in [
        "",
        "d=2",
        "d=2&k=3",
        "d=1&k=1",
        "d=2&k=0",
        "d=3&k=2&k=1",
        "x=3&k=2",
        "d=03&k=2",
        "d=2&k=1#",
    ] {
        assert!(check_example(&controls, invalid).is_err(), "{invalid}");
    }
}

#[test]
fn every_alternative_is_checked_before_publication() {
    let x = json!([["x", "入力", 0, 1, 0]]);
    for markup in ["<script>1</script>", "<mi onclick='x'>a</mi>", "<mn>", ""] {
        let fragment = part(&x, 0, &["<mn>1</mn>", markup]);
        assert!(print(&format!("paragraph\ninline {fragment}")).is_err());
    }
    let label = "T 100 200 300 0 0 0 center <example> & x";
    let drawing = |other| format!("drawing 1000 1000\t{}", part(&x, 0, &[label, other]));
    assert!(print(&drawing("broken")).is_err());
    let (page, controls, _) = print(&drawing("")).unwrap();
    assert!(page.contains("&lt;example&gt; &amp; x"));
    assert_eq!(
        controls.slots[0].variants[1].as_deref(),
        Some("<g data-paper-slot='0'></g>")
    );
}
