//! The live outline cache and the saved PDF use the same font expansion.
use super::*;

#[test]
#[ignore = "needs YUMARK_FONTS containing the three standard fonts"]
fn inline_roman_ink_changes_without_splitting_source_ranges_or_scaling_variables() {
    let sample = r#"use std::mark::format::*
use std::mark::typeset::*
use std::mark::ams::article::*
amsart(expansion=SETTING, manuscript::get())

...

First compare $ f(123)+x=0 $ with $ g(269)+y=1 $ near the endpoints. For every $ n $ the expression $ f_n(123)+g(456)=789 $ has the same value. The sum $ 1+2+3+4+5+6=21 $ can be checked by pairing the outermost terms.
"#;
    std::thread::Builder::new()
        .stack_size(32 << 20)
        .spawn(move || {
            let dir = PathBuf::from(env::var_os("YUMARK_FONTS").unwrap());
            let mut session = Session::from_font_directory("main.yu", &dir, "").unwrap();
            let mut before = None;
            for (rev, active) in [(0, false), (1, true), (2, false)] {
                let src = sample.replace("SETTING", if active { "true" } else { "false" });
                let files = [(
                    PathBuf::from("main.yu"),
                    Some(Arc::<str>::from(src.as_str())),
                )];
                session.build(rev, files, true, None).unwrap();
                let page = session.page(rev, 0).unwrap();
                assert!(
                    page.entries
                        .iter()
                        .any(|e| e.kind == "embedding"
                            && src[e.source.clone()].contains("f(123)+x=0"))
                );
                // The first formula has ten visible glyphs. Only f and x
                // are math italics. Parentheses, digits, + and = use OT1.
                let math: Vec<_> = page
                    .items
                    .iter()
                    .filter_map(|item| match item {
                        Item::Glyph(key, ..) if (key >> 16) & 255 == 2 => Some(*key),
                        _ => None,
                    })
                    .take(10)
                    .collect();
                assert_eq!(math.len(), 10);
                assert_eq!(
                    math.iter().filter(|&&k| k >> 16 == 2).count(),
                    if active { 2 } else { 10 }
                );
                for id in math {
                    assert!(!session.glyph(id).unwrap().is_empty());
                }
                let pdf = session.pdf(rev).unwrap();
                if let Some(first) = &before {
                    assert_eq!(first == &pdf, !active);
                } else {
                    before = Some(pdf)
                }
            }
        })
        .unwrap()
        .join()
        .unwrap();
}
