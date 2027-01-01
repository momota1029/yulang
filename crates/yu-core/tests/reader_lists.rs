//! Exercise the optional reader view independently of print and source view.
//! Run this test in its own process with YUMARK_READER_LABELS=1 and YUMARK_FONTS.
#![cfg(all(feature = "syntax", feature = "pdf", not(target_arch = "wasm32")))]
use std::{env, fs, path::PathBuf, sync::Arc};
use yu_core::yumark::{Fonts, Session};

const SAMPLE: &str = r#"use std::mark::format::*
use std::mark::article::*
use std::mark::jlreq::*
use std::mark::print::{link_to, anchor, jump}

write_japanese(running="例", manuscript::get())

...

\anchor("top")目次

\contents(depth=2)()

#:chapter 比較

##:first 条件

\jump("top")[全体目次]　\link_to("red")[赤]　\link_to("blue")[青]

###:red 赤い札を数える

\link_to("blue")[別の色]にも同じ方法を使う。

###:blue 青い札を数える

\link_to("first")[前へ　条件]　\jump("top")[全体目次]　\link_to("last")[次へ　結果]

##:last 結果

一方だけを数える。
"#;

#[test]
#[ignore = "requires YUMARK_READER_LABELS=1 and the three standard YUMARK_FONTS"]
fn directory_rows_do_not_move_anchors_or_rewrite_prose() {
    assert_eq!(env::var("YUMARK_READER_LABELS").unwrap(), "1");
    std::thread::Builder::new()
        .stack_size(32 << 20)
        .spawn(|| {
            let dir = PathBuf::from(env::var_os("YUMARK_FONTS").unwrap());
            let read = |name: &str| fs::read(dir.join(name)).unwrap();
            let fonts = Fonts {
                math: read("latinmodern-math.otf"),
                regular: read("HaranoAjiMincho-Regular.otf"),
                bold: read("HaranoAjiGothic-Medium.otf"),
            };
            let mut session = Session::new("example.yu", fonts, "").unwrap();
            let mut previous = None;
            for (rev, source) in [SAMPLE.to_owned(), format!("// nav-local: off\n{SAMPLE}")]
                .into_iter()
                .enumerate()
            {
                let rev = rev as u64;
                let changes = [(PathBuf::from("example.yu"), Some(Arc::<str>::from(source)))];
                let pages = session.build(rev, changes, false, None).unwrap().count;
                let nav = session.navigation(rev, 0..pages).unwrap();
                let targets = nav["targets"].as_array().unwrap();
                let get = |name: &str| targets.iter().find(|t| t["labels"][0] == name).unwrap();
                let chapter = get("chapter");
                assert_eq!(chapter["title"].as_str().unwrap().trim(), "1　比較");
                let first = get("first");
                assert_eq!(
                    first["contents"].as_array().unwrap().len(),
                    if rev == 0 { 2 } else { 1 }
                );
                let red = get("red");
                let blue = get("blue");
                if let Some(id) = previous.take() {
                    assert_eq!(red["id"], id);
                }
                previous = Some(red["id"].clone());
                let a = &red["uses"][0]["site"];
                let b = &blue["uses"][0]["site"];
                assert!(a["bottom"].as_f64().unwrap() < b["top"].as_f64().unwrap());
                assert_eq!(a["left"], b["left"]);
                assert_eq!(a["right"], b["right"]);
                assert!(a["right"].as_f64().unwrap() - a["left"].as_f64().unwrap() > 300.);
                assert_eq!(blue["uses"][1]["caption"], "別の色");
                assert!(blue["contents"].as_array().unwrap().is_empty());
                assert!(
                    first["uses"][0]["site"]["right"].as_f64().unwrap()
                        < get("last")["uses"][0]["site"]["left"].as_f64().unwrap()
                );
            }
        })
        .unwrap()
        .join()
        .unwrap();
}
