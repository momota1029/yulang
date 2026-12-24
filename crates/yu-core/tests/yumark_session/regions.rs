//! Edit ordinary document regions, then read pages out of order from the
//! accepted edition. The PDF and LaTeX should describe the same revision.
use super::*;

const ARTICLE: &str = r#"use std::mark::format::*
use std::mark::typeset::*
use std::mark::*
use std::mark::article::*
use std::mark::print::*

article(chars=40,lines=37,manuscript::get())

...

\callout[Estimate $ d $]{

Input \dotfill() $ x $

}

\multicols(2){

Left $ a $.

\column_break()

Right $ b $.

}

\fit(8){

$$ a + b = c $$

}

$$ x & = a + b + c + d + e + f + g + h + i + j + k + l + m + n + o + p + q + r + s + t + u + v + w + y + z + a + b + c + d + e + f + g + h + i + j + k + l $$

\algorithm(numbered=true)[Iteration]{

\requirement[$ x $]

\state[$ y = f(x) $]

\return_value[$ y $]

}
"#;

const TALK: &str = r#"use std::mark::beamer::theme::*
use std::mark::beamer::talk::*
use std::mark::format::*
use std::mark::typeset::*
use std::mark::*
use std::mark::beamer::*
use std::mark::print::*

talk(manuscript::get())

...

\frame[Outline]{

\running_title[Map $ f $]

}

\frame[Construction]{

\tbox[Input]{

\badge("1") $ x $

}

}
"#;

const DECK: &str = r#"use std::mark::beamer::theme::*
use std::mark::beamer::flow::*
use std::mark::format::*
use std::mark::typeset::*
use std::mark::*
use std::mark::beamer::*
use std::mark::print::*

flow(manuscript::get())

...

\frame[Outline]{

\running_title[Map $ f $]

}

\frame[Construction]{

\pipeline{

\stage[Input]{

\badge("1") $ x $

}

\stage[Result]{

\badge("2") $ f(x) $

}

}

}
"#;

#[test]
#[ignore = "needs YUMARK_FONTS containing the standard fonts"]
fn editable_regions_and_running_labels_survive_an_edit() {
    std::thread::Builder::new()
        .stack_size(32 << 20)
        .spawn(|| {
            let dir = PathBuf::from(env::var_os("YUMARK_FONTS").expect("set YUMARK_FONTS"));
            for (source, pages) in [(ARTICLE, 1), (DECK, 2), (TALK, 2)] {
                let mut session = Session::from_font_directory("main.yu", &dir, "").unwrap();
                let mut before = Vec::new();
                for id in 1..=2 {
                    let text = if id == 1 {
                        source.to_string()
                    } else {
                        source.replace("Input", "Sample").replace("Map", "Action")
                    };
                    let files = [(PathBuf::from("main.yu"), Some(Arc::<str>::from(text)))];
                    assert_eq!(session.build(id, files, false, None).unwrap().count, pages);
                    let mut known = Default::default();
                    for i in (0..pages).rev() {
                        let page = session.canvas(id, i..i + 1, None, &mut known).unwrap();
                        let part: serde_json::Value =
                            serde_json::from_str(page["view"].as_str().unwrap()).unwrap();
                        assert_eq!(part["first"], i);
                        assert_eq!(part["pages"].as_array().unwrap().len(), 1);
                    }
                    let pdf = session.pdf(id).unwrap();
                    assert!(pdf.starts_with(b"%PDF-") && pdf != before);
                    before = pdf;
                    let tex = session.latex(id).unwrap();
                    if pages == 1 {
                        for cmd in [
                            "textwidth=400bp,textheight=622bp",
                            r"\begingroup\footnotesize",
                            r"\begingroup\tiny",
                            r"\begin{tcolorbox}",
                            r"\begin{multicols}{2}",
                            r"\columnbreak",
                            r"\begin{algorithmic}[1]",
                            r"\State",
                            r"\Return",
                        ] {
                            assert!(tex.contains(cmd), "missing {cmd}");
                        }
                        assert!(tex.contains(if id == 1 { "Input" } else { "Sample" }));
                    } else {
                        assert_eq!(tex.matches(r"\begin{frame}").count(), 2);
                    }
                }
            }
        })
        .unwrap()
        .join()
        .unwrap();
}
