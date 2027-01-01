use super::*;
use serde_json::Value;

const ARTICLE: &str = r#"use std::mark::format::*
use std::mark::typeset::*
use std::mark::*
use std::mark::js::*
use std::mark::print::*
use std::mark::ams::theorem::*

jsarticle(manuscript::get())
...

\contents(depth=2, within="first")()

#:first 最初の節

##:detail 補足

\theorem:odd{奇数の平方は奇数である。}

\proof{\odd;から第一項、再び\odd;より第二項。}

#:second 次の節

\theorem:other{偶数の平方は偶数である。}

\proof{二の倍数と書く。}
"#;

fn target<'a>(nav: &'a Value, label: &str) -> &'a Value {
    nav["targets"]
        .as_array()
        .unwrap()
        .iter()
        .find(|t| t["labels"].as_array().unwrap().iter().any(|l| l == label))
        .unwrap_or_else(|| panic!("missing label {label}"))
}

#[test]
#[ignore = "needs YUMARK_FONTS containing the three standard fonts"]
fn repeated_references_and_scoped_contents_follow_the_displayed_revision() {
    std::thread::Builder::new()
        .stack_size(32 << 20)
        .spawn(|| {
            let dir = PathBuf::from(env::var_os("YUMARK_FONTS").unwrap());
            let mut session = Session::from_font_directory("main.yu", &dir, "").unwrap();
            let files = |s: &str| [(PathBuf::from("main.yu"), Some(Arc::<str>::from(s)))];
            let count = session.build(1, files(ARTICLE), false, None).unwrap().count;
            let nav = session.navigation(1, 0..count).unwrap();
            let view = session
                .canvas(1, 0..count, None, &mut Default::default())
                .unwrap();
            assert_eq!(nav, view["navigation"]);
            assert_eq!(nav["version"], 1);
            let rows = nav["rows"].as_array().unwrap();
            assert!(!rows.is_empty());
            let detail = &target(&nav, "detail")["id"];
            assert!(rows.iter().all(|r| r["target"] == *detail));

            let odd = target(&nav, "odd");
            let uses = odd["uses"].as_array().unwrap();
            assert_eq!(uses.len(), 2);
            assert_eq!(uses[0]["source"], uses[1]["source"]);
            assert_ne!(uses[0]["site"], uses[1]["site"]);
            for (usage, word) in uses.iter().zip(["第一項", "第二項"]) {
                assert!(usage["context"].as_str().unwrap().contains(word));
            }
            let passages = nav["passages"].as_array().unwrap();
            let proof = passages
                .iter()
                .find(|p| p["id"] == uses[0]["source"])
                .unwrap();
            assert_eq!(proof["claim"], odd["id"]);
            assert!(!proof["bounds"].as_array().unwrap().is_empty());
            assert_eq!(
                passages.iter().filter(|p| p.get("claim").is_some()).count(),
                1
            );

            assert!(session.navigation(1, 0..count + 1).is_err());
            let edit = ARTICLE.replace(r"、再び\odd;より第二項", "");
            let pages = session.build(2, files(&edit), false, None).unwrap().count;
            assert!(session.navigation(1, 0..pages).is_err());
            let next = session.navigation(2, 0..pages).unwrap();
            assert_eq!(target(&next, "odd")["uses"].as_array().unwrap().len(), 1);
        })
        .unwrap()
        .join()
        .unwrap();
}
