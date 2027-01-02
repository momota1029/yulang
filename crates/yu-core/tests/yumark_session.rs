//! Exercise the native library as a downstream editor, without JSON or a child process.
#![cfg(all(feature = "syntax", feature = "pdf", not(target_arch = "wasm32")))]
use std::{
    collections::HashMap,
    env, fs,
    path::{Path, PathBuf},
    sync::Arc,
};
use yu_core::yumark::{self, Fonts, Item, Reveal, Session};

#[path = "yumark_session/bibliography.rs"]
mod bibliography;
#[path = "yumark_session/navigation.rs"]
mod navigation;
#[path = "yumark_session/optical.rs"]
mod optical;
#[path = "yumark_session/regions.rs"]
mod regions;

const MANUSCRIPT: &str = r#"use std::mark::format::*
use std::mark::article::*

write_article manuscript::get()

...

A length of $sqrt(9)$ units.
"#;

const DECK: &str = r#"use std::mark::format::*
use std::mark::beamer::*

write_screen 498.897638 280.629921 498 280 11 25 25 4 manuscript::get()

...

\slide[Intro]{An introduction.}

\slide[One]{
\place(x=340, y=62, width=150, height=93, wrap=false){\image("plot.png")}
}

\slide[Two]{
\place(x=70, y=62, width=150, height=93, wrap=false){\image("plot.png")}
}
"#;

#[test]
#[ignore = "needs YUMARK_FONTS containing the three standard fonts"]
fn ams_diagrams_and_run_in_titles_survive_an_edit_and_a_page_break() {
    const INPUT: &str = include_str!("../../../notes/verification/yumark-ams-sections-figures.yu");
    std::thread::Builder::new()
        .stack_size(32 << 20)
        .spawn(|| {
            let folder = PathBuf::from(env::var_os("YUMARK_FONTS").expect("set YUMARK_FONTS"));
            let read = |name| fs::read(folder.join(name)).unwrap();
            let fonts = Fonts {
                math: read("latinmodern-math.otf"),
                regular: read("HaranoAjiMincho-Regular.otf"),
                bold: read("HaranoAjiGothic-Medium.otf"),
            };
            let mut session = Session::new("article.yu", fonts, "").unwrap();
            let delta = |text: &str| [(PathBuf::from("article.yu"), Some(Arc::<str>::from(text)))];
            assert_eq!(
                session.build(0, delta(INPUT), false, None).unwrap().count,
                2
            );
            for i in 0..2 {
                let page = session.page(0, i).unwrap();
                assert!(page.items.iter().any(|item| matches!(item, Item::Path(_))));
                assert!(
                    page.items
                        .iter()
                        .any(|item| matches!(item, Item::Glyph(..)))
                );
            }
            let pdf = session.pdf(0).unwrap();
            let edit = INPUT
                .replace(r"\newpage()", "")
                .replace("L^2", "L^3")
                .replace("tags=\"left\"", "tags=\"right\"");
            assert_eq!(
                session.build(1, delta(&edit), false, None).unwrap().count,
                1
            );
            assert_ne!(session.pdf(1).unwrap(), pdf);
            assert_eq!(
                session.build(2, delta(INPUT), false, None).unwrap().count,
                2
            );
            assert_eq!(session.pdf(2).unwrap(), pdf);
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
#[ignore = "needs YUMARK_FONTS containing the standard fonts"]
fn linked_math_reflows_when_the_target_moves_past_nine_pages() {
    const HEAD: &str = r#"use std::mark::format::*
use std::mark::typeset::*
use std::mark::*
use std::mark::js::*
use std::mark::print::*

jsarticle(manuscript::get())
...

# 準備

$$ a xrightarrow(\mathlink(page=true, "last", "比較")) b $$

"#;
    std::thread::Builder::new()
        .stack_size(32 << 20)
        .spawn(|| {
            let folder = PathBuf::from(env::var_os("YUMARK_FONTS").expect("set YUMARK_FONTS"));
            let open = || Session::from_font_directory("main.yu", &folder, "").unwrap();
            let mut live = open();
            let mut left = Vec::new();
            for (i, pages) in [2, 10, 11, 3].into_iter().enumerate() {
                let text = format!(
                    "{HEAD}{}\\next_page:\n    #:last 比較\n\n末尾。\n",
                    "\\next_page:\n    本文。\n\n".repeat(pages - 2)
                );
                let first_page = |session: &mut Session| {
                    let file = (
                        PathBuf::from("main.yu"),
                        Some(Arc::<str>::from(text.as_str())),
                    );
                    let rev = i as u64 + 1;
                    assert_eq!(
                        session.build(rev, [file], false, None).unwrap().count,
                        pages
                    );
                    session
                        .canvas(rev, 0..1, None, &mut Default::default())
                        .unwrap()
                };
                let view = first_page(&mut live);
                let fresh = first_page(&mut open());
                assert_eq!(view["view"], fresh["view"]);
                assert_eq!(view["links"], fresh["links"]);
                let links = view["links"].as_array().unwrap();
                assert_eq!(links.len(), 1);
                assert_eq!(links[0]["to"], pages - 1);
                left.push(links[0]["left"].as_f64().unwrap());
            }
            // One more digit widens the centered arrow by about 4 pt.
            assert!((1.8..2.2).contains(&(left[0] - left[1])), "{left:?}");
            assert_eq!((left[0], left[1]), (left[3], left[2]));
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
#[ignore = "needs YUMARK_FONTS containing the three standard fonts"]
fn repeated_math_after_edits_has_the_same_pages_sites_and_pdf_as_a_fresh_session() {
    std::thread::Builder::new()
        .stack_size(32 << 20)
        .spawn(|| {
            let folder = PathBuf::from(env::var_os("YUMARK_FONTS").expect("set YUMARK_FONTS"));
            let open = || Session::from_font_directory("main.yu", &folder, "").unwrap();
            let mut live = open();
            let render = |s: &mut Session, id, input: &str| {
                let files = [(PathBuf::from("main.yu"), Some(Arc::<str>::from(input)))];
                let count = s.build(id, files, false, None).unwrap().count;
                let view = s.canvas(id, 0..count, None, &mut Default::default()).unwrap();
                (view, s.pdf(id).unwrap())
            };
            for (i, (before, first)) in [
                ("前", "x"), ("前文", "x"), ("本文", "sqrt(9)"),
                // Reuse a measured formula, then draw ordinary nodes after it.
                ("前", "widehat(widetilde(x+y))"), ("後", "widehat(widetilde(x+y))"),
                ("後", "x^2+y^2"), ("後", "x"), ("戻る", "x"),
            ].into_iter().enumerate() {
                let text = format!("{before} $ {first} $ と $sqrt(9)$、$x^2+y^2=1$ と $sqrt(9)$。\n\n$$ (x+1)/(x-1) $$\n");
                let input = MANUSCRIPT.replace("A length of $sqrt(9)$ units.", &text);
                let (a, pdf) = render(&mut live, i as u64, &input);
                let (b, fresh) = render(&mut open(), 0, &input);
                assert_eq!(a["view"], b["view"], "revision {i}");
                assert_eq!(a["selection"], b["selection"], "revision {i}");
                assert!(pdf == fresh, "revision {i}");
            }
        })
        .unwrap().join().unwrap();
}

#[test]
fn rounded_corners_keep_their_tangents_and_clamp_to_the_shorter_side() {
    const SOURCE: &str = r#"use std::mark::drawing::*
use std::mark::beamer::theme::*
use std::mark::format::*
use std::mark::typeset::*
use std::mark::print::*

beamer(manuscript::get())
...
\frame[Diagram]:
    \fit(10):
        \drawing(28300,7400,{
            paint(pen(width=45,ink(10,27,92)),rounded_rect(pt(120,3400),pt(11200,100),400))
            paint(pen(width=45,ink(12,152,116)),rounded_rect(pt(28100,200),pt(18000,3400),7000))
            paint(pen(width=80,ink(233,118,0)),bezier(pt(23000,3400),pt(17000,7000),pt(11000,7000),pt(5800,3400)))
            paint(pen(width=40,ink(80,119,130)),rounded_rect(pt(14500,1600),pt(17400,2100),0))
        })
"#;
    std::thread::Builder::new()
        .stack_size(32 << 20)
        .spawn(|| {
            let path = Path::new("main.yu");
            let inputs = HashMap::from([(path.to_owned(), Arc::from(SOURCE))]);
            let tex = yumark::latex(path, &inputs).unwrap();
            let diagram = tex.split_once(r"\begin{tikzpicture}").unwrap().1;
            assert_eq!(diagram.matches(".. controls").count(), 9, "{diagram}");
            assert!(diagram.contains("(0.52,3.4)") && diagram.contains("(11.2,3)"));
            assert!(diagram.contains("(26.5,0.2)") && diagram.contains("(18,1.8)"));
            assert!(diagram.contains(".. controls (17,7) and (11,7) .. (5.8,3.4)"));
            assert!(diagram.contains("(14.5,1.6)") && diagram.contains("(17.4,2.1)"));
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
fn export_from_a_buffer_without_installing_fonts() {
    std::thread::Builder::new()
        .stack_size(32 << 20)
        .spawn(|| {
            let path = Path::new("drafts/main.yu");
            let inputs = HashMap::from([(path.to_owned(), Arc::from(MANUSCRIPT))]);
            let tex = yumark::latex(path, &inputs).unwrap();
            assert!(tex.contains(r"\sqrt{9}"));
            assert!(tex.starts_with("% !TeX program = pdflatex"));
            let slides = HashMap::from([(path.to_owned(), Arc::from(DECK))]);
            let tex = yumark::latex(path, &slides).unwrap();
            assert!(tex.contains(r"\geometry{paperwidth=498.897638bp,paperheight=280.629921bp}"));
            assert!(tex.contains(r"\begin{textblock*}{150bp}(340bp,62bp)"));
            assert_eq!(tex.matches("plot.png").count(), 2);
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
#[ignore = "needs YUMARK_FONTS containing the three standard fonts"]
fn slide_insertions_follow_the_outer_delimiter_across_indent_edits() {
    std::thread::Builder::new()
        .stack_size(32 << 20)
        .spawn(|| {
            let folder = PathBuf::from(env::var_os("YUMARK_FONTS").expect("set YUMARK_FONTS"));
            let mut session = Session::from_font_directory("talk.yu", &folder, "").unwrap();
            let header = r"use std::mark::format::*
use std::mark::slides::*
use std::mark::print::*

write_presentation manuscript::get()

...

";
            let mut revision = 0;
            let mut positions = |source: &str| {
                revision += 1;
                let inputs = [(PathBuf::from("talk.yu"), Some(Arc::from(source)))];
                session
                    .build(revision, inputs, false, None)
                    .unwrap()
                    .slides
                    .iter()
                    .map(|s| s.insertions.clone())
                    .collect::<Vec<_>>()
            };
            let title = r"\slide[区間 $[a,b)$]";
            let braced = format!("{header}{title}{{\\small:\n    本文\n}}\n");
            let nested = format!("{header}{title}:\n    \\small{{本文}}\n");
            for s in [&braced, &nested, &braced] {
                let pos = if s == &braced {
                    s.rfind('}').unwrap()
                } else {
                    s.trim_end().len()
                };
                assert_eq!(positions(s), [vec![pos]]);
            }
            let steps = format!(
                r"{header}\slide[最初]:
    説明

    \pause()

    \place(x=42, y=55, width=140, height=70, wrap=false){{本文}}

\slide[次]:
    終り
"
            );
            for s in [
                steps.clone(),
                steps.replace("    ", "\t").replace('\n', "\r\n"),
            ] {
                assert_eq!(
                    positions(&s),
                    [
                        vec![s.find("\\pause()").unwrap(), s.find('}').unwrap() + 1],
                        vec![s.trim_end().len()],
                    ]
                );
            }
            let repeated = format!(
                "{header}\\my deck:\n    \\slide[同じ]:\n        本文\n\n\\deck\n\n\\deck\n"
            );
            assert_eq!(positions(&repeated), [Vec::<usize>::new(), vec![]]);
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
#[ignore = "needs YUMARK_FONTS containing the three standard fonts"]
fn slide_export_uses_only_the_image_buffers_of_the_requested_revision() {
    std::thread::Builder::new()
        .stack_size(32 << 20)
        .spawn(|| {
            let folder = PathBuf::from(env::var_os("YUMARK_FONTS").expect("set YUMARK_FONTS"));
            let mut session = Session::from_font_directory("main.yu", &folder, "").unwrap();
            let delta = |text: &str| [(PathBuf::from("main.yu"), Some(Arc::<str>::from(text)))];
            let frame = session.build(1, delta(DECK), true, None).unwrap();
            assert_eq!(frame.count, 3);
            assert_eq!(session.pdf_image_names(1).unwrap(), ["plot.png"]);
            let entry = PathBuf::from("main.yu");
            let tex =
                yumark::latex(&entry, &HashMap::from([(entry.clone(), Arc::from(DECK))])).unwrap();
            assert_eq!(session.latex(1).unwrap(), tex);
            assert!(session.pdf(1).is_err());
            assert!(session.pdf_with_images(1, HashMap::new()).is_err());
            let mut image = Vec::new();
            png::Encoder::new(&mut image, 2, 1)
                .write_header()
                .unwrap()
                .write_image_data(&[0, 255])
                .unwrap();
            let files = HashMap::from([("plot.png".to_owned(), image.clone())]);
            let mut extra = files.clone();
            extra.insert("other.png".to_owned(), image.clone());
            assert!(session.pdf_with_images(1, extra).is_err());
            image.truncate(image.len() / 2);
            let broken = HashMap::from([("plot.png".to_owned(), image)]);
            assert!(session.pdf_with_images(1, broken).is_err());
            let pdf = session.pdf_with_images(1, files.clone()).unwrap();
            assert!(pdf.windows(6).any(|w| w == b"/Image"));
            assert_eq!(session.latex(1).unwrap(), tex);
            assert_eq!(session.pdf_with_images(1, files.clone()).unwrap(), pdf);
            assert!(session.pdf(1).is_err());
            session.build(2, delta(MANUSCRIPT), true, None).unwrap();
            assert!(session.pdf_image_names(1).is_err());
            assert!(session.pdf_image_names(2).unwrap().is_empty());
            assert!(session.pdf_with_images(1, files.clone()).is_err());
            assert!(session.pdf_with_images(2, files).is_err());
            assert!(session.pdf(2).is_ok());
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
#[ignore = "needs YUMARK_FONTS containing the three standard fonts"]
fn read_typed_pages_and_recover_an_unsaved_edit() {
    std::thread::Builder::new()
        .stack_size(32 << 20)
        .spawn(|| {
            let folder = PathBuf::from(env::var_os("YUMARK_FONTS").expect("set YUMARK_FONTS"));
            let read = |name| fs::read(folder.join(name)).unwrap();
            let fonts = Fonts {
                math: read("latinmodern-math.otf"),
                regular: read("HaranoAjiMincho-Regular.otf"),
                bold: read("HaranoAjiGothic-Medium.otf"),
            };
            let mut session = Session::new("main.yu", fonts, "").unwrap();
            let delta = |text: &str| [(PathBuf::from("main.yu"), Some(Arc::<str>::from(text)))];
            let frame = session.build(0, delta(MANUSCRIPT), true, None).unwrap();
            assert_eq!(frame.count, 1);
            assert!(frame.area.width < frame.width);
            let page = session.page(0, 0).unwrap();
            let site = page.entries.iter().find(|e| e.kind == "embedding").unwrap();
            assert_eq!(site.file(), None);
            assert_eq!(&MANUSCRIPT[site.source.clone()], "$sqrt(9)$");
            let reveal = Reveal {
                file: "main.yu".into(),
                start: site.source.start,
                end: site.source.end,
            };
            let id = page
                .items
                .iter()
                .find_map(|item| match item {
                    Item::Glyph(key, ..) => Some(*key),
                    _ => None,
                })
                .unwrap();
            assert!(!session.glyph(id).unwrap().is_empty());
            let pdf = session.pdf(0).unwrap();
            let tex = session.latex(0).unwrap();
            session.build(1, [], true, Some(&reveal)).unwrap();
            assert!(
                session
                    .page(1, 0)
                    .unwrap()
                    .entries
                    .iter()
                    .any(|e| e.kind == "spelling")
            );
            assert_eq!(session.pdf(1).unwrap(), pdf);
            assert_eq!(session.latex(1).unwrap(), tex);
            assert!(session.latex(0).is_err());
            assert!(session.build(2, delta("missing_name"), true, None).is_err());
            assert!(session.latex(1).is_err());
            assert!(session.latex(2).is_err());
            assert!(session.page(1, 0).is_ok());
            assert!(session.build(1, delta(MANUSCRIPT), true, None).is_err());
            let changed = MANUSCRIPT.replace("sqrt(9)", "sqrt(16)");
            session.build(3, delta(&changed), true, None).unwrap();
            assert!(session.latex(3).unwrap().contains(r"\sqrt{16}"));
            assert!(!session.latex(3).unwrap().contains(r"\sqrt{9}"));
            assert!(session.page(3, 1).is_err());
            assert!(session.page(1, 0).is_err());
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
#[ignore = "needs YUMARK_FONTS containing the three standard fonts"]
fn session_print_matches_fresh_compile_across_chapter_and_bibliography_edits() {
    std::thread::Builder::new()
        .stack_size(32 << 20)
        .spawn(|| {
            let dir = PathBuf::from(env::var_os("YUMARK_FONTS").expect("set YUMARK_FONTS"));
            let entry = PathBuf::from("book/main.yu");
            let chapter = PathBuf::from("book/chapter.yu");
            let refs = PathBuf::from("book/refs.bib");
            let mut session = Session::from_font_directory("book/main.yu", &dir, "").unwrap();
            let main = r#"use std::mark::format::*
use std::mark::typeset::*
use std::mark::article::*
use std::mark::journal::{*, write_journal as publish}

publish manuscript::get()

...

\title: Field notes

\embed mod chapter

\bibliography("refs.bib")
"#;
            let mut files = HashMap::from([(entry.clone(), Arc::<str>::from(main))]);
            for (i, title, book) in [
                (0, "Shore", "High water"),
                (1, "Coast", "Neap tide"),
                (2, "Inlet", "Neap tide"),
            ] {
                files.insert(
                    chapter.clone(),
                    format!(
                        "emit manuscript::get()\n\n...\n\n#:shore {title}\nSee \\bib(\"tide\").\n"
                    )
                    .into(),
                );
                files.insert(
                    refs.clone(),
                    format!("@misc{{tide,title={{{book}}}}}").into(),
                );
                let changes = files
                    .iter()
                    .filter(|(p, _)| i == 0 || **p == chapter || (i == 1 && **p == refs))
                    .map(|(path, text)| (path.clone(), Some(text.clone())));
                session.build(i, changes, true, None).unwrap();
                let fresh = yumark::latex(&entry, &files).unwrap();
                let pdf = session.pdf(i).unwrap();
                for _ in 0..2 {
                    let tex = session.latex(i).unwrap();
                    assert_eq!(tex, fresh);
                    assert!(tex.contains(title) && tex.contains(book));
                }
                assert_eq!(session.pdf(i).unwrap(), pdf);
            }
            assert!(session.build(3, [(chapter, None)], true, None).is_err());
            assert!(session.latex(2).is_err() && session.latex(3).is_err());
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
#[ignore = "needs YUMARK_FONTS containing the three standard fonts"]
fn changing_only_composition_settings_matches_reopening_the_document() {
    const HEAD: &str = r#"use std::mark::format::*
use std::mark::typeset::*
use std::mark::ams::article::*
amsart(margin=76.0, SETTINGmanuscript::get())

...

\title: Notes on intervals

# Introduction

"#;
    std::thread::Builder::new()
        .stack_size(32 << 20)
        .spawn(|| {
            let folder = PathBuf::from(env::var_os("YUMARK_FONTS").expect("set YUMARK_FONTS"));
            let open = || Session::from_font_directory("main.yu", &folder, "").unwrap();
            let mut live = open();
            // Zero demerits permit a long chain of divided words. Keeping
            // the whole chain on one page would exceed this text frame.
            let body = "The continuous representation of this sequence of approximations gives a compactification of a family of distributions. ".repeat(17);
            let render = |s: &mut Session, rev, setting: &str| {
                let text = HEAD.replace("SETTING", setting) + &body;
                let files = [(PathBuf::from("main.yu"), Some(Arc::<str>::from(text)))];
                let frame = s.build(rev, files, true, None)
                    .unwrap_or_else(|error| panic!("rev {rev} [{setting}] {error:?}"));
                if setting.starts_with("hyphen_limit=1, double") {
                    assert_eq!(frame.count, 2);
                }
                let (pages, hits) = (frame.count, frame.paragraphs);
                let view = s.canvas(rev, 0..pages, None, &mut Default::default()).unwrap();
                (view, s.pdf(rev).unwrap(), hits)
            };
            let decode = |canvas: &serde_json::Value| {
                serde_json::from_str::<serde_json::Value>(canvas["view"].as_str().unwrap()).unwrap()
            };
            let (original, original_pdf, _) = render(&mut live, 0, "");
            let baseline = decode(&original);
            for (i, setting) in [
                "hyphen_pages=true, ", "", "emergency_stretch=2, ",
                "line_breaks=\"yumark\", ", "", "page_breaks=\"yumark\", ",
                "microtype=true, ", "expansion=true, ", "protrusion=true, ", "",
                "lmodern=true, microtype=true, ", "lmodern=true, ", "",
                "club_penalty=0, widow_penalty=150, display_widow_penalty=10000, ", "",
                "hyphen_penalty=10000, ", "", "pretolerance=-1, tolerance=600, ",
                "double_hyphen_demerits=0, adjacent_demerits=0, ", "",
                "hyphen_penalty=10000, overfull=\"tex\", ",
                "hyphen_penalty=10000, overfull=\"reflow\", ", "",
                "line_breaks=\"yumark\", ",
                "line_breaks=\"yumark\", balance=line_balance(hyphen=0, consecutive=0), ",
                "line_breaks=\"yumark\", balance=line_balance(hyphen=4000, consecutive=15000), ",
                "balance=line_balance(hyphen=4000, consecutive=15000), ", "",
                "hyphen_limit=1, double_hyphen_demerits=0, ",
                "hyphen_limit=0, ", "hyphen_limit=3, ", "",
                "line_breaks=\"yumark\", hyphen_limit=1, ", "",
                "hyphen_patterns=\"yumark\", ", "hyphen_patterns=\"tex\", ",
                "hyphen_patterns=\"ams\", ", "line_breaks=\"yumark\", hyphen_patterns=\"ams\", ", "",
                "double_hyphen_demerits=0, adjacent_demerits=0, ",
                "double_hyphen_demerits=0, adjacent_demerits=0, hyphen_pages=true, ",
                "double_hyphen_demerits=0, adjacent_demerits=0, ",
            ].iter().enumerate() {
                let (view, pdf, hits) = render(&mut live, (i+1) as u64, setting);
                let (fresh, expected, _) = render(&mut open(), 0, setting);
                assert!(view["view"] == fresh["view"], "view {setting}");
                assert!(view["selection"] == fresh["selection"], "selection {setting}");
                assert!(pdf == expected, "pdf {setting}");
                if setting.starts_with("balance=") {
                    // The rendered pages stay fixed. The byte ranges in
                    // the source map necessarily move with the preamble.
                    let next = decode(&view);
                    assert!(next["pages"] == baseline["pages"], "native balance changed TeX lines");
                    assert!(pdf == original_pdf, "native balance changed the TeX PDF");
                    let old = baseline["map"]["entries"].as_array().unwrap();
                    let new = next["map"]["entries"].as_array().unwrap();
                    assert!(!old.is_empty());
                    assert_eq!(new.len(), old.len());
                    for (a, b) in old.iter().zip(new) {
                        assert_eq!(a["placement"], b["placement"]);
                        for end in ["start", "end"] {
                            assert_eq!(a["source"][end].as_u64().unwrap() + setting.len() as u64,
                                b["source"][end].as_u64().unwrap());
                        }
                    }
                }
                if matches!(i, 0 | 1 | 5 | 13 | 14) {
                    assert!(hits > 0, "lost prepared lines for {setting}");
                }
                if setting.starts_with("double_hyphen_demerits=0, adjacent_demerits=0,") {
                    let count = decode(&view)["pages"].as_array().unwrap().len();
                    assert_eq!(count, if setting.contains("hyphen_pages=true") { 2 } else { 3 });
                }
                if i == 6 || i == 15 {
                    assert!(decode(&view)["pages"] != baseline["pages"], "unchanged layout {setting}");
                }
            }
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
#[ignore = "needs YUMARK_FONTS containing the three standard fonts"]
fn a_deferred_figure_keeps_source_locations_across_live_page_settings() {
    const HEAD: &str = r#"use std::mark::format::*
use std::mark::typeset::*
use std::mark::sketch::{*, sketch, segment}
use std::mark::ams::article::*
amsart(size=12, SETTINGmanuscript::get())

...

"#;
    const FIGURE: &str = r#"\figure_block(place="htbp"):
    \sketch:
        \segment((0, 0), (4, 0))

        \segment((0, 0), (0, 3))

    \figcaption(ref="axes"):
        Two perpendicular axes.

Continuation with $sqrt(25)$ after the figure.

\figure_block(place="t"):
    \sketch:
        \segment((0, 0), (1, 1))

    \figcaption(ref="diagonal"):
        The diagonal.

Another line with $sqrt(36)$ after the second figure.

"#;
    std::thread::Builder::new()
        .stack_size(32 << 20)
        .spawn(|| {
            let folder = PathBuf::from(env::var_os("YUMARK_FONTS").expect("set YUMARK_FONTS"));
            let open = || Session::from_font_directory("main.yu", &folder, "").unwrap();
            let mut live = open();
            let body = "A line before the figure.\n\n".repeat(36)
                + FIGURE
                + &"Another line of text.\n\n".repeat(15);
            let render = |s: &mut Session, rev, setting: &str| {
                let source = HEAD.replace("SETTING", setting) + &body;
                let files = [(
                    PathBuf::from("main.yu"),
                    Some(Arc::<str>::from(source.as_str())),
                )];
                let frame = s.build(rev, files, true, None).unwrap();
                assert_eq!(frame.count, 2);
                // The first formula sits between two calls and the second
                // follows both. Check their individual source ranges after
                // moving the figures together to the top of the next page.
                let expected = usize::from(setting.contains("yumark"));
                let mut pages = vec![];
                for i in 0..2 {
                    let page = s.page(rev, i).unwrap();
                    for formula in ["$sqrt(25)$", "$sqrt(36)$"] {
                        if page.entries.iter().any(|entry| {
                            entry.kind == "embedding" && &source[entry.source.clone()] == formula
                        }) {
                            pages.push((i as usize, formula));
                        }
                    }
                }
                assert_eq!(
                    pages,
                    [(expected, "$sqrt(25)$"), (expected, "$sqrt(36)$")],
                    "{setting}"
                );
                let view = s.canvas(rev, 1..2, None, &mut Default::default()).unwrap();
                (view, s.pdf(rev).unwrap())
            };
            let (_, baseline) = render(&mut live, 0, "");
            for (i, setting) in ["text_float_sep=26, ", "page_breaks=\"yumark\", ", ""]
                .into_iter()
                .enumerate()
            {
                let (edited, pdf) = render(&mut live, i as u64 + 1, setting);
                let (fresh, expected) = render(&mut open(), 0, setting);
                assert!(
                    edited["view"] == fresh["view"] && edited["selection"] == fresh["selection"]
                );
                assert!(pdf == expected);
                assert_eq!(pdf == baseline, setting.is_empty());
            }
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
#[ignore = "needs YUMARK_FONTS containing the three standard fonts"]
fn changing_ams_math_fonts_reflows_a_live_formula_and_restores_the_original() {
    const SOURCE: &str = r#"use std::mark::format::*
use std::mark::typeset::*
use std::mark::ams::article::*
amsart(size=12, lmodern=LATIN, manuscript::get())

...

$$ sum_(i=1)^n frac(1,i^2) + sqrt(X^2+Y^2) $$
"#;
    std::thread::Builder::new()
        .stack_size(32 << 20)
        .spawn(|| {
            let folder = PathBuf::from(env::var_os("YUMARK_FONTS").expect("set YUMARK_FONTS"));
            let open = || Session::from_font_directory("main.yu", &folder, "").unwrap();
            let render = |session: &mut Session, revision, latin: bool| {
                let source = SOURCE.replace("LATIN", if latin { "true" } else { "false" });
                let files = [(PathBuf::from("main.yu"), Some(Arc::<str>::from(source)))];
                session.build(revision, files, true, None).unwrap();
                let canvas = session
                    .canvas(revision, 0..1, None, &mut Default::default())
                    .unwrap();
                (canvas, session.pdf(revision).unwrap())
            };
            let mut live = open();
            let (first, ordinary) = render(&mut live, 0, false);
            let (edited, latin) = render(&mut live, 1, true);
            let (fresh, expected) = render(&mut open(), 0, true);
            assert!(edited["view"] != first["view"]);
            assert!(edited["view"] == fresh["view"]);
            assert!(latin != ordinary && latin == expected);
            let (restored, pdf) = render(&mut live, 2, false);
            assert!(restored["view"] == first["view"] && pdf == ordinary);
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
#[ignore = "needs YUMARK_FONTS containing the three standard fonts"]
fn ams_authors_share_the_byline_but_export_as_separate_fields() {
    use yu_core::typeset::pdf::mixed::measurement;
    const SOURCE: &str = r#"use std::mark::format::*
use std::mark::typeset::*
use std::mark::*
use std::mark::ams::article::*
use std::mark::print::*
amsart(manuscript::get())
...
\title: An example

\author: Ada

\author: Bea
"#;
    std::thread::Builder::new()
        .stack_size(32 << 20)
        .spawn(|| {
            let folder = PathBuf::from(env::var_os("YUMARK_FONTS").expect("set YUMARK_FONTS"));
            let mut session = Session::from_font_directory("main.yu", &folder, "").unwrap();
            for (rev, suffix, expected) in [
                (1, "", "ADA AND BEA"),
                (2, "\n\\author: Cal\n", "ADA, BEA, AND CAL"),
            ] {
                let text = format!("{SOURCE}{suffix}\nBody.");
                let source = (PathBuf::from("main.yu"), Some(Arc::from(text)));
                let result =
                    measurement::capture(|| session.build(rev, [source], false, None).map(drop))
                        .unwrap();
                let lines: Vec<String> = result["lines"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .map(|line| {
                        line["glyphs"]
                            .as_array()
                            .unwrap()
                            .iter()
                            .map(|g| g[0].as_str().unwrap())
                            .collect()
                    })
                    .collect();
                assert!(lines.iter().any(|s| s.trim() == expected), "{lines:?}");
                let tex = session.latex(rev).unwrap();
                assert_eq!(tex.matches(r"\author{").count(), rev as usize + 1, "{tex}");
                assert!(tex.contains(r"\author{Ada}") && tex.contains(r"\author{Bea}"));
            }
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
#[ignore = "needs YUMARK_FONTS containing the three standard fonts"]
fn measured_ams_article_keeps_title_notes_and_drops_stale_measurements() {
    use yu_core::typeset::pdf::mixed::measurement;
    const SOURCE: &str = r#"use std::mark::format::*
use std::mark::typeset::*
use std::mark::*
use std::mark::ams::article::*
use std::mark::print::*

amsart(manuscript::get())

...

\title{Two short proofs}

\author: A. Writer

\keywords: proofs

This proof uses the second lemma on page \page_ref:proof;.

#:proof The proof
"#;
    std::thread::Builder::new()
        .stack_size(32 << 20)
        .spawn(|| {
            let folder = PathBuf::from(env::var_os("YUMARK_FONTS").expect("set YUMARK_FONTS"));
            let mut session = Session::from_font_directory("main.yu", &folder, "").unwrap();
            let source = (PathBuf::from("main.yu"), Some(Arc::from(SOURCE)));
            let raw =
                measurement::capture(|| session.build(1, [source], false, None).map(drop)).unwrap();
            assert_eq!(raw["movable"], true);
            assert_eq!(raw["pages"], 1);
            let lines = raw["lines"].as_array().unwrap();
            let credit = lines.iter().find(|line| line["bottom"] == true).unwrap();
            let mut body = Vec::new();
            for line in lines.iter().filter(|line| line["bottom"] == false) {
                let n = line["glyphs"].as_array().unwrap().len();
                if n > 0 {
                    body.push(format!(
                        "{}.{}.{}.{}.{}.5000~{n}",
                        line["p"], line["a"], line["b"], line["y"], line["x"]
                    ));
                }
            }
            let key = raw["key"].as_str().unwrap();
            let guide = |data: String| (PathBuf::from(".yumark-reference"), Some(Arc::from(data)));
            // Moving the title away from its credits must abort the entire guide.
            let wrong_page = guide(format!("{key}||{}", body.join(",")));
            let rejected =
                measurement::capture(|| session.build(2, [wrong_page], false, None).map(drop))
                    .unwrap();
            assert_eq!(rejected["guided"], false);
            assert_eq!(rejected["pages"], 1);
            let paragraph = body.pop().unwrap();
            let edit = guide(format!("{key}|{}|{paragraph}", body.join(",")));
            let measured =
                measurement::capture(|| session.build(3, [edit], false, None).map(drop)).unwrap();
            assert_eq!(measured["guided"], true);
            assert_eq!(measured["pages"], 2);
            assert!(measured["lines"].as_array().unwrap().contains(credit));
            let view = session
                .canvas(3, 0..2, None, &mut Default::default())
                .unwrap();
            assert!(
                view["links"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .any(|link| { link["page"] == 0 && link["to"] == 1 })
            );
            assert!(session.pdf(3).unwrap().starts_with(b"%PDF"));
            let changed = (
                PathBuf::from("main.yu"),
                Some(Arc::from(SOURCE.replace("second", "third"))),
            );
            let edited =
                measurement::capture(|| session.build(4, [changed], false, None).map(drop))
                    .unwrap();
            assert_eq!(edited["guided"], false);
            assert_eq!(edited["pages"], 1);
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
#[ignore = "needs YUMARK_FONTS containing the three standard fonts"]
fn measured_slides_keep_the_destination_of_a_link_to_an_empty_frame_anchor() {
    use yu_core::typeset::pdf::mixed::measurement;
    const SOURCE: &str = r#"use std::mark::format::*
use std::mark::typeset::*
use std::mark::*
use std::mark::beamer::*
use std::mark::beamer::theme::*
use std::mark::print::*

beamer(manuscript::get())

...

\frame[Start]{

\slide_link("goal")[Proof]

}

\frame[Goal]{

\slide_label("goal")

Done.

}
"#;
    std::thread::Builder::new()
        .stack_size(32 << 20)
        .spawn(|| {
            let folder = PathBuf::from(env::var_os("YUMARK_FONTS").expect("set YUMARK_FONTS"));
            let mut session = Session::from_font_directory("main.yu", &folder, "").unwrap();
            let source = (PathBuf::from("main.yu"), Some(Arc::from(SOURCE)));
            let raw =
                measurement::capture(|| session.build(1, [source], false, None).map(drop)).unwrap();

            // Guides describe visible glyph spans only. Reuse the measured
            // origins, giving each glyph a fixed width of five points.
            let mut pages = [Vec::new(), Vec::new()];
            for line in raw["lines"].as_array().unwrap() {
                let n = line["glyphs"].as_array().unwrap().len();
                if n != 0 {
                    pages[line["page"].as_u64().unwrap() as usize].push(format!(
                        "{}.{}.{}.{}.{}.5000~{n}",
                        line["p"], line["a"], line["b"], line["y"], line["x"]
                    ));
                }
            }
            let guide = format!(
                "{}|{}|{}",
                raw["key"].as_str().unwrap(),
                pages[0].join(","),
                pages[1].join(",")
            );
            let edit = (PathBuf::from(".yumark-reference"), Some(Arc::from(guide)));
            let measured =
                measurement::capture(|| session.build(2, [edit], false, None).map(drop)).unwrap();
            assert_eq!(measured["guided"], true);
            let view = session
                .canvas(2, 0..2, None, &mut Default::default())
                .unwrap();
            assert_eq!(view["links"][0]["page"], 0);
            assert_eq!(view["links"][0]["to"], 1);
            assert!(session.pdf(2).unwrap().starts_with(b"%PDF"));
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
#[ignore = "needs YUMARK_FONTS containing the three standard fonts"]
fn japanese_openers_keep_their_full_advance_between_slide_links() {
    const SOURCE: &str = r#"use std::mark::format::*
use std::mark::typeset::*
use std::mark::*
use std::mark::beamer::*
use std::mark::beamer::theme::*
use std::mark::print::*

beamer(classic=true, size=11, font=slide_font(japanese="medium"), manuscript::get())

...

\frame[Question]:
    \ref:goal;（\page_ref:goal;）

    \ref:goal;「\page_ref:goal;」

    \ref:goal;〜\page_ref:goal;

    \ref:goal;～\page_ref:goal;

    \ref:goal;…\page_ref:goal;

    \ref:goal;―\page_ref:goal;

\frame[Answer]:
    \slide_label("goal")

    Done.
"#;
    std::thread::Builder::new()
        .stack_size(32 << 20)
        .spawn(|| {
            let folder = PathBuf::from(env::var_os("YUMARK_FONTS").expect("set YUMARK_FONTS"));
            let mut session = Session::from_font_directory("main.yu", &folder, "").unwrap();
            for (revision, style) in [(1, "classic=true"), (2, r#"theme="Boadilla""#)] {
                let source = SOURCE.replace("classic=true", style);
                let files = [(PathBuf::from("main.yu"), Some(Arc::from(source.as_str())))];
                session.build(revision, files, false, None).unwrap();
                let view = session
                    .canvas(revision, 0..1, None, &mut Default::default())
                    .unwrap();
                let links = view["links"].as_array().unwrap();
                assert_eq!(links.len(), 12);
                // Beamer's 11pt class uses 10.95 TeX points. Neither hit box
                // includes the intervening bracket or its left side bearing.
                let zw = 10.95 * 72. / 72.27 * 0.962216;
                for pair in links.chunks_exact(2) {
                    let gap =
                        pair[1]["left"].as_f64().unwrap() - pair[0]["right"].as_f64().unwrap();
                    assert!((gap - zw).abs() < 0.02, "{style}: {gap} {pair:?}");
                }
            }
        })
        .unwrap()
        .join()
        .unwrap();
}

// Without the complete Latin Modern families, the reference number
// falls back to Harano Aji Gothic and the first formula wraps too.
#[test]
#[ignore = "needs YUMARK_FONTS with the three standard fonts and the ROMAN and JAPANESE sets in math_pdf/texts.rs"]
fn ptex_slide_inline_sums_keep_their_elastic_spaces_and_following_number() {
    const SOURCE: &str = r#"use std::mark::format::*
use std::mark::typeset::*
use std::mark::*
use std::mark::beamer::*
use std::mark::beamer::theme::*
use std::mark::print::*

beamer(theme="Boadilla", size=10, margin=7.0, font=slide_font(japanese="ptex"), manuscript::get())

...

\frame[]:
    PREFIX$ f(x+y)=g(m+r) $\ref:goal;1の組を比べて次の関係式が得られる。

    PREFIXと$ f(x+y)=g(m+r) $\ref:goal;1の組を比べて次の関係式が得られる。

\frame[]:
    \slide_label("goal")

    Answer
"#;
    std::thread::Builder::new()
        .stack_size(32 << 20)
        .spawn(|| {
            let folder = PathBuf::from(env::var_os("YUMARK_FONTS").expect("set YUMARK_FONTS"));
            let mut session = Session::from_font_directory("main.yu", &folder, "").unwrap();
            let source = SOURCE.replace("PREFIX", &"あ".repeat(33));
            let files = [(PathBuf::from("main.yu"), Some(Arc::from(source.as_str())))];
            session.build(1, files, false, None).unwrap();
            let view = session
                .canvas(1, 0..1, None, &mut Default::default())
                .unwrap();
            let links = view["links"].as_array().unwrap();
            assert_eq!(links.len(), 2);
            // upLaTeX, 160 mm paper with 7 mm margins. A two-digit
            // number fits at the end with 33 full-width characters.
            // One more character moves the formula and number together.
            for (link, x) in links.iter().zip([423.74, 108.49]) {
                assert!(
                    (link["left"].as_f64().unwrap() - x).abs() < 0.05,
                    "{links:?}"
                );
            }
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
#[ignore = "needs YUMARK_FONTS containing the three standard fonts"]
fn ptex_slides_keep_the_format_skip_and_the_bearings_at_box_edges() {
    const SOURCE: &str = r#"use std::mark::format::*
use std::mark::typeset::*
use std::mark::*
use std::mark::beamer::*
use std::mark::beamer::theme::*
use std::mark::print::*

my red = textcolor(255, 0, 0)
beamer(theme="Boadilla", size=11, font=slide_font(japanese="ptex"), manuscript::get())

...

\frame[]:
    \ref:goal;本\ref:goal;

    （\ref:goal;）

    \table[c]:
        \row[0000000000]

        \row[2（\ref:goal;）]

        \row[\red[2（\ref:goal;）]]

\frame[Answer]:
    \slide_label("goal")

    Done.
"#;
    std::thread::Builder::new()
        .stack_size(32 << 20)
        .spawn(|| {
            let folder = PathBuf::from(env::var_os("YUMARK_FONTS").expect("set YUMARK_FONTS"));
            let mut session = Session::from_font_directory("main.yu", &folder, "").unwrap();
            for (revision, size, points) in [(1, "11", 10.95), (2, "9", 9.)] {
                let source = SOURCE.replace("size=11", &format!("size={size}"));
                let files = [(PathBuf::from("main.yu"), Some(Arc::from(source.as_str())))];
                session.build(revision, files, false, None).unwrap();
                let view = session
                    .canvas(revision, 0..1, None, &mut Default::default())
                    .unwrap();
                let links = view["links"].as_array().unwrap();
                assert_eq!(links.len(), 5);
                let left = |i: usize| links[i]["left"].as_f64().unwrap();
                let pt = 72. / 72.27;
                let zw = points * pt * 0.962216;
                let gap = left(1) - links[0]["right"].as_f64().unwrap();
                assert!((gap - zw - 2. * 2.40555 * pt).abs() < 0.02, "{size}: {gap}");
                assert!((left(2) - left(0) - zw).abs() < 0.02, "{size}: {links:?}");
                // The color pop retains the outer half of the closing
                // bracket. Centering translates the text by half that.
                assert!(
                    (left(3) - left(4) - zw / 4.).abs() < 0.02,
                    "{size}: {links:?}"
                );
            }
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
#[ignore = "needs YUMARK_FONTS containing the three standard fonts"]
fn slide_list_at_column_start_keeps_topsep_and_the_empty_first_line() {
    const SOURCE: &str = r#"use std::mark::format::*
use std::mark::typeset::*
use std::mark::*
use std::mark::article::*
use std::mark::beamer::*
use std::mark::beamer::theme::*
use std::mark::print::*

my small = size 10
beamer(size=11,manuscript::get())

...

\frame[Columns]:
    \columns(align = "ALIGN", size = 10, text_only = true):
        \column(0.48):
            \itemize(spacing = small_list):
                \small:
                    \item()West

        \column(0.48):
            \small:
                East
"#;
    // size11.clo gives \small a 6pt list separation and a 12pt baseline.
    check_column_opening(SOURCE, 12.);
}

#[test]
#[ignore = "needs YUMARK_FONTS containing the three standard fonts"]
fn slide_block_at_column_start_keeps_its_medskip_and_top_reference() {
    const SOURCE: &str = r#"use std::mark::format::*
use std::mark::typeset::*
use std::mark::*
use std::mark::article::*
use std::mark::beamer::*
use std::mark::beamer::theme::*
use std::mark::print::*

my large = size 12
my box = plain_block(ink(0,0,0))
beamer(size=11,manuscript::get())

...

\frame[Columns]:
    \columns(align = "ALIGN", text_only = true):
        \column(0.48):
            \box[West]:
                Body

        \column(0.48):
            \large:
                East
"#;
    // The default block begins with \par\vskip\medskipamount.
    check_column_opening(SOURCE, 13.6);
}

// Both examples have 6pt of vertical glue. Only 't' also retains
// the empty initial line at the surrounding font's baseline skip.
fn check_column_opening(document: &'static str, pitch: f32) {
    std::thread::Builder::new()
        .stack_size(32 << 20)
        .spawn(move || {
            let fonts = PathBuf::from(env::var_os("YUMARK_FONTS").unwrap());
            let mut session = Session::from_font_directory("main.yu", &fonts, "").unwrap();
            for (rev, align, expected) in [(1, "T", 6.), (2, "t", 6. + pitch)] {
                let source = document.replace("ALIGN", align);
                let inputs = [(PathBuf::from("main.yu"), Some(Arc::<str>::from(source)))];
                session.build(rev, inputs, false, None).unwrap();
                let tex = session.latex(rev).unwrap();
                let [west, east] = ["West", "East"].map(|word| {
                    let row = tex.lines().find(|line| line.contains(word)).unwrap();
                    row.split("}{").nth(1).unwrap().parse::<f32>().unwrap()
                });
                let pt = (west - east) * 72.27 / 72.;
                assert!((pt - expected).abs() < 0.01, "{align}: {pt}");
            }
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
#[ignore = "needs YUMARK_FONTS containing the three standard fonts"]
fn slide_space_before_columns_moves_both_cells_and_the_next_paragraph_once() {
    const SOURCE: &str = r#"use std::mark::format::*
use std::mark::typeset::*
use std::mark::*
use std::mark::article::*
use std::mark::beamer::*
use std::mark::beamer::theme::*
use std::mark::print::*

beamer(margin=7.0,size=10,manuscript::get())

...

\frame(align = "top")[Measurements]:
    Above

    \vspace(OUTER)

    \columns(align = "T", text_only = true):
        \column(0.48):
            \vspace(INNER)

            West

        \column(0.48):
            East

    Below
"#;
    std::thread::Builder::new()
        .stack_size(32 << 20)
        .spawn(|| {
            let folder = PathBuf::from(env::var_os("YUMARK_FONTS").expect("set YUMARK_FONTS"));
            let mut session = Session::from_font_directory("main.yu", &folder, "").unwrap();
            let mut positions = |revision, outer, inner| {
                let text = SOURCE.replace("OUTER", outer).replace("INNER", inner);
                let inputs = [(PathBuf::from("main.yu"), Some(Arc::<str>::from(text)))];
                assert_eq!(
                    session.build(revision, inputs, false, None).unwrap().count,
                    1
                );
                let tex = session.latex(revision).unwrap();
                let body = tex.split_once(r"\begin{document}").unwrap().1;
                ["Above", "West", "East", "Below"].map(|word| {
                    let before = body.split_once(word).unwrap_or_else(|| panic!("{body}")).0;
                    before
                        .rsplit_once(r"\yuAt{")
                        .unwrap()
                        .1
                        .split_once("}{")
                        .unwrap()
                        .1
                        .split_once('}')
                        .unwrap()
                        .0
                        .parse::<f32>()
                        .unwrap()
                })
            };
            let initial = positions(1, "0.0", "0.0");
            for (shifted, delta) in [
                (positions(2, "5.0", "0.0"), [0., 5., 5., 5.]),
                (positions(3, "-1.0", "0.0"), [0., -1., -1., -1.]),
            ] {
                for i in 0..4 {
                    let mm = (shifted[i] - initial[i]) * 25.4 / 72.;
                    assert!((mm - delta[i]).abs() < 0.01, "{initial:?} -> {shifted:?}");
                }
            }
            let inside = positions(4, "0.0", "2.0");
            assert_eq!(initial[0], inside[0]);
            assert!(((inside[1] - initial[1]) * 25.4 / 72. - 2.).abs() < 0.01);
            assert_eq!(initial[2], inside[2]);
            // The outer paragraph still has its own minimum baseline skip.
            assert!(inside[3] > initial[3] && inside[3] <= initial[3] + 2. * 72. / 25.4 + 0.01);
            let both = positions(5, "5.0", "2.0");
            for i in 1..4 {
                assert!(((both[i] - inside[i]) * 25.4 / 72. - 5.).abs() < 0.01);
            }
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
#[ignore = "needs YUMARK_FONTS containing the three standard fonts"]
fn slide_title_rule_and_balanced_panels_keep_their_geometry_after_an_edit() {
    const SOURCE: &str = r#"use std::mark::format::*
use std::mark::typeset::*
use std::mark::*
use std::mark::article::*
use std::mark::beamer::*
use std::mark::beamer::theme::*
use std::mark::print::*

my panel = callout(radius=3.0, balanced=true, weight=1.0, padding=(5.0,5.0,5.0,5.0))
my bar = title_rule(width=220.0, before=3.0, color=ink(32,64,96))
beamer(size=11,margin=10.0,font=slide_font(family="ja-latin",japanese="full"),title=title_style(inset=8.0,underline=bar),manuscript::get())

...

\frame(align="top")[Findings]:
    本文

    \panel[]:
        First

    \vspace(2.0)

    \columns(align = "T", text_only = true):
        \column(0.48):
            \panel[]:
                Left

        \column(0.48):
            \panel[]:
                Right
"#;
    std::thread::Builder::new()
        .stack_size(32 << 20)
        .spawn(|| {
            let folder = PathBuf::from(env::var_os("YUMARK_FONTS").expect("set YUMARK_FONTS"));
            let mut session = Session::from_font_directory("main.yu", &folder, "").unwrap();
            let mut previous = 0.;
            for (revision, text) in [
                (1, SOURCE.to_owned()),
                (2, SOURCE.replace("First", "First\n\n        Second")),
            ] {
                let input = (PathBuf::from("main.yu"), Some(Arc::from(text)));
                assert_eq!(
                    session.build(revision, [input], false, None).unwrap().count,
                    1
                );
                assert!(session.pdf(revision).unwrap().starts_with(b"%PDF"));
                let tex = session.latex(revision).unwrap();
                let body = tex.split_once(r"\begin{document}").unwrap().1;
                assert!(body.contains(r"\frametitle{Findings}"), "{body}");
                assert!(body.contains(r"\yuLatinFull"), "{body}");
                assert_eq!(body.matches("Findings").count(), 1);
                assert!(body.contains(r"\insertframetitle"), "{body}");
                assert!(
                    !body.contains(r"\yuStart"),
                    "a measured heading would print twice: {body}"
                );
                assert!(
                    body.contains(r"\yuAt{36.346}") && body.contains("red,32;green,64;blue,96"),
                    "{body}"
                );
                let panels: Vec<_> = body
                    .split(r"\yuPanelFill{")
                    .skip(1)
                    .map(|rest| {
                        let fields: Vec<_> = rest.lines().next().unwrap().split("}{").collect();
                        let dim =
                            |i: usize| fields[i].trim_end_matches('}').parse::<f32>().unwrap();
                        assert_eq!(dim(5), dim(6));
                        (dim(1), dim(3), dim(5))
                    })
                    .collect();
                assert_eq!(panels.len(), 6, "{body}");
                assert_eq!((panels[0].2, panels[1].2), (4., 3.));
                assert_eq!(panels[2].0, panels[4].0);
                let gap = panels[2].0 - panels[0].0 - panels[0].1;
                let expected = (0.5 + 0.7 + 0.5) * 13.6 * 72. / 72.27 + 2. * 72. / 25.4;
                assert!((gap - expected).abs() < 0.01, "{body}");
                assert!(panels[2].0 > previous);
                previous = panels[2].0;
            }
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
#[ignore = "needs YUMARK_FONTS containing the three standard fonts"]
fn slide_figure_follows_the_title_and_moves_the_caption_when_replaced() {
    const SOURCE: &str = r#"use std::mark::format::*
use std::mark::typeset::*
use std::mark::*
use std::mark::article::*
use std::mark::beamer::*
use std::mark::beamer::theme::*
use std::mark::print::*

beamer(margin=7.0,size=10,manuscript::get())

...

\frame[Measurements]:
    \centering()

    \graphic(width=50, "plot.png")

    \small:
        Caption
"#;
    std::thread::Builder::new()
        .stack_size(32 << 20)
        .spawn(|| {
            let folder = PathBuf::from(env::var_os("YUMARK_FONTS").expect("set YUMARK_FONTS"));
            let mut session = Session::from_font_directory("main.yu", &folder, "").unwrap();
            let mut previous = 0.;
            for (revision, height) in [(1, 100), (2, 200)] {
                let sizes = format!(r#"{{"plot.png":[400,{height}]}}"#);
                let inputs = [
                    (PathBuf::from("main.yu"), Some(Arc::<str>::from(SOURCE))),
                    (PathBuf::from(".yumark-media"), Some(Arc::from(sizes))),
                ];
                assert_eq!(
                    session.build(revision, inputs, false, None).unwrap().count,
                    1
                );
                assert_eq!(session.pdf_image_names(revision).unwrap(), ["plot.png"]);
                let tex = session.latex(revision).unwrap();
                let body = tex.split_once(r"\begin{document}").unwrap().1;
                let (before, after) = body.split_once(r"\includegraphics[").unwrap();
                assert!(
                    before.contains("Measurements") && after.contains("Caption"),
                    "{body}"
                );
                let width = after
                    .strip_prefix("width=")
                    .unwrap()
                    .split_once("bp]")
                    .unwrap()
                    .0
                    .parse::<f32>()
                    .unwrap();
                assert!((205.0..=208.0).contains(&width), "{body}");
                let baseline = |s: &str| {
                    s.split_once("}{")
                        .unwrap()
                        .1
                        .split_once('}')
                        .unwrap()
                        .0
                        .parse::<f32>()
                        .unwrap()
                };
                let y = baseline(before.rsplit_once(r"\yuAt{").unwrap().1);
                let caption = baseline(after.split_once(r"\yuAt{").unwrap().1);
                assert!(
                    caption > y && caption > previous && caption < 251.,
                    "{body}"
                );
                previous = caption;
            }
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
#[ignore = "needs YUMARK_FONTS containing the three standard fonts"]
fn slide_table_inside_a_rounded_block_keeps_its_grid_and_its_background() {
    const SOURCE: &str = r#"use std::mark::format::*
use std::mark::typeset::*
use std::mark::*
use std::mark::ams::math::{*, tfrac}
use std::mark::article::*
use std::mark::beamer::*
use std::mark::beamer::theme::*
use std::mark::print::*

my block = rounded_block(ink(14, 27, 39), ink(89, 194, 184), ink(146, 161, 170))

beamer(manuscript::get())

...

\frame[Symbols]:
    \block[Two inclusions]:
        \table(left=0, right=0)[32mm,X]:
            \row(above="top")[\strong[記号] & 意味]

            \row(above="mid", below="bottom")[$ X $ & Metric space]

    Final paragraph.
"#;
    std::thread::Builder::new()
        .stack_size(32 << 20)
        .spawn(|| {
            let folder = PathBuf::from(env::var_os("YUMARK_FONTS").expect("set YUMARK_FONTS"));
            let mut session = Session::from_font_directory("main.yu", &folder, "").unwrap();
            for (revision, label) in [(1, "Metric space"), (2, "Space after editing")] {
                let text = SOURCE.replace("Metric space", label);
                let source = (PathBuf::from("main.yu"), Some(Arc::from(text)));
                session.build(revision, [source], false, None).unwrap();
                let tex = session.latex(revision).unwrap();
                let (_, body) = tex.split_once(r"\begin{document}").unwrap();
                let (before, after) = body.split_once(r"\begin{tabularx}").unwrap();
                assert!(before.contains(r"\yuPanelFill{"), "{before}");
                let (grid, end) = after.split_once(r"\end{tabularx}").unwrap();
                assert!(grid.contains(r"\textbf{記号} & 意味 \\"), "{grid}");
                assert!(grid.contains(&format!(r"$ X $ & {label} \\")), "{grid}");
                for mark in [r"\toprule", r"\midrule", r"\bottomrule"] {
                    assert_eq!(body.matches(mark).count(), 1, "{body}");
                }
                assert!(!grid.contains(r"\yuAt{"));
                assert!(end.contains("Final paragraph."));
                assert_eq!(body.matches(label).count(), 1);
            }
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
#[ignore = "needs YUMARK_FONTS containing the three standard fonts"]
fn tabular_moves_as_one_box_but_long_and_oversized_tables_can_split() {
    const HEAD: &str = r#"use std::mark::format::*
use std::mark::typeset::*
use std::mark::*
use std::mark::js::*
use std::mark::print::*

jsarticle(size=11, manuscript::get())

...

"#;
    std::thread::Builder::new()
        .stack_size(32 << 20)
        .spawn(|| {
            let folder = PathBuf::from(env::var_os("YUMARK_FONTS").expect("set YUMARK_FONTS"));
            let mut session = Session::from_font_directory("main.yu", &folder, "").unwrap();
            let prose = "Prose.\n\n".repeat(29);
            for (rev, option, n) in [
                (1, "", 12),
                (2, r#", long="c""#, 12),
                (3, "", 86),
                (4, "", 36),
            ] {
                let prose = if rev == 4 {
                    "\\section_title[Test]\n\n"
                } else {
                    &prose
                };
                let mut text =
                    format!("{HEAD}{prose}\\table(grid=true{option})[l:30%,l:40%]{{\n\n");
                for i in 0..n {
                    text.push_str(&format!("\\row[Row {i} & Entry {i}]\n\n"));
                }
                text.push_str("}\n\nAfterwards.\n");
                let path = Path::new("main.yu");
                let delta = [(path.to_owned(), Some(Arc::<str>::from(text.as_str())))];
                session.build(rev, delta, false, None).unwrap();
                let page = |needle: &str| {
                    let at = text.find(needle).unwrap();
                    session
                        .locate(rev, path, at)
                        .unwrap()
                        .unwrap()
                        .placement
                        .page
                };
                // The page has room for part of a table, but not all of it.
                let first = page("Row 0");
                let last = page(&format!("Row {}", n - 1));
                if rev == 1 || rev == 4 {
                    assert_eq!((first, last), (1, 1));
                } else {
                    assert_eq!(first, 0);
                    assert!(last > first);
                }
                for i in 0..n {
                    assert_eq!(page(&format!("Row {i}")), page(&format!("Entry {i}")));
                }
            }
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
#[ignore = "needs YUMARK_FONTS containing the three standard fonts"]
fn opening_article_gathered_rows_keep_local_pitch_and_below_skip() {
    const SOURCE: &str = r#"use std::mark::format::*
use std::mark::typeset::*
use std::mark::*
use std::mark::js::*
use std::mark::print::*

article(manuscript::get())

...

$$ gathered(x; rowgap(2); x; x; x) $$

Inline
"#;
    std::thread::Builder::new()
        .stack_size(32 << 20)
        .spawn(|| {
            let dir = PathBuf::from(env::var_os("YUMARK_FONTS").unwrap());
            let mut session = Session::from_font_directory("main.yu", &dir, "").unwrap();
            let files = [(PathBuf::from("main.yu"), Some(Arc::<str>::from(SOURCE)))];
            session.build(1, files, false, None).unwrap();
            let mut lines: Vec<_> = session
                .page(1, 0)
                .unwrap()
                .items
                .iter()
                .filter_map(|item| match item {
                    Item::Glyph(_, _, y, ..) => Some(*y * 72.27 / 72.),
                    _ => None,
                })
                .collect();
            lines.sort_by(f32::total_cmp);
            lines.dedup_by(|a, b| (*a - *b).abs() < 0.01);
            // The first gap adds 2pt to the 12pt baseline plus 3pt jot.
            // After the last 3.6pt strut depth come 6pt of short glue,
            // 1pt of lineskip and the height of the lowercase l.
            assert_eq!(lines.len(), 6, "{lines:?}"); // includes the footer
            for (pair, step) in lines
                .windows(2)
                .zip([17., 15., 15., 3.6 + 6. + 1. + 6.94444])
            {
                assert!((pair[1] - pair[0] - step).abs() < 0.02, "{lines:?}");
            }
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
#[ignore = "needs YUMARK_FONTS containing the three standard fonts"]
fn japanese_paragraph_skips_follow_headings_centered_lines_and_pictures() {
    const SOURCE: &str = r#"use std::mark::format::*
use std::mark::typeset::*
use std::mark::*
use std::mark::js::*
use std::mark::print::*

jsarticle(parskip=0, folio="none", manuscript::get())

...

\section_title[Alpha]

First.

\subsection_title(page=true)[Beta]

Second.

\subsubsection_title(page=true)[Gamma]

Third.

\newpage()

Final.

\center:
    \strong[\LARGE[Alpha]]

    \vspace(3)

    \large[Beta]

    \vspace(2)

    Gamma

\newpage()

Above.

\center:
    \graphic(points=60, height=15, "test.png")

\noindent()

Below.

\newpage()

Before.

\table[l,l]:
    \row(above="top")[Kind & Author]

    \row(above="mid", below="bottom")[Book & Ada]

After.

\newpage()

Before.

\table[l,l]:
    \row(above="top")[Kind & Author]

    \row(above="mid", below="bottom")[Book & Ada]

\runin()

After.

\newpage()

\runin()

Top.

$$ x=2 $$

\runin()

Following.
"#;
    std::thread::Builder::new()
        .stack_size(32 << 20)
        .spawn(|| {
            let folder = PathBuf::from(env::var_os("YUMARK_FONTS").expect("set YUMARK_FONTS"));
            let mut session = Session::from_font_directory("main.yu", &folder, "").unwrap();
            let path = Path::new("main.yu");
            let mut baselines = |rev, text: &str| {
                let delta = [(path.to_owned(), Some(Arc::<str>::from(text)))];
                session.build(rev, delta, false, None).unwrap();
                // The selection box includes the preceding paragraph glue.
                // Compare the actual baselines that go into the PDF.
                let line_positions = |page| {
                    let mut lines = session
                        .page(rev, page)
                        .unwrap()
                        .items
                        .iter()
                        .filter_map(|item| match item {
                            Item::Glyph(_, _, y, ..) => Some(*y),
                            _ => None,
                        })
                        .collect::<Vec<_>>();
                    lines.sort_by(f32::total_cmp);
                    lines.dedup_by(|a, b| (*a - *b).abs() < 0.01);
                    lines
                };
                let heading = [0, 1, 2].map(|page| line_positions(page)[0]);
                let centered = line_positions(3);
                let picture = line_positions(4);
                assert_eq!(centered.len(), 4);
                assert_eq!(picture.len(), 2);
                // jsclasses uses \addvspace after center. Starting a
                // run-in heading does not add a second half-line.
                let ordinary = line_positions(5);
                let runin = line_positions(6);
                assert_eq!(ordinary.len(), 4);
                assert_eq!(ordinary[..3], runin[..3]);
                let offset = runin[3] - ordinary[3];
                let first = line_positions(7);
                assert_eq!(first.len(), 3);
                if text.contains("parskip=0") {
                    assert!(offset.abs() < 0.02, "table skip: {offset}");
                }
                // The two explicit line breaks add 3 and 2 mm to the
                // enclosing baseline skip, including after a sized run.
                for (pair, mm) in centered[1..].windows(2).zip([3., 2.]) {
                    let pitch = 16. * 72. / 72.27 + mm * 72. / 25.4;
                    assert!((pair[1] - pair[0] - pitch).abs() < 0.02, "{pair:?}");
                }
                heading
                    .into_iter()
                    .chain(centered)
                    .chain(picture)
                    .chain([offset, first[0], first[2] - first[1]])
                    .collect::<Vec<_>>()
            };
            for (rev, class, extra) in [(1, "jsarticle", 1.), (3, "ltjsarticle", 0.)] {
                let source = SOURCE.replace("jsarticle", class);
                let tight = baselines(rev, &source);
                let spaced = baselines(rev + 1, &source.replace("parskip=0", "parskip=6"));
                let skips = [
                    1.,
                    1.,
                    1.,
                    0.,
                    1.,
                    1.,
                    1.,
                    0.,
                    2.,
                    extra,
                    1. + extra,
                    1. + extra,
                ];
                for (i, (y, z)) in tight.into_iter().zip(spaced).enumerate() {
                    let skip = skips[i] * 6.0 * 72.0 / 72.27;
                    assert!((z - y - skip).abs() < 0.02, "{class} line {i}: {y} -> {z}");
                }
            }
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
#[ignore = "needs YUMARK_FONTS containing the three standard fonts"]
fn table_script_designs_follow_the_cell_and_restore_the_body_size() {
    const ARTICLE: &str = r#"use std::mark::format::*
use std::mark::typeset::*
use std::mark::*
use std::mark::js::*
use std::mark::print::*

jsarticle(size=11, manuscript::get())

...

Start $ x_2 $

\body_font(9)

Body $ x_2 $

\table(size=8, grid=true)[l:60%]{

\row[Text $ x_2 $ and \scriptsize[$ x_2 $]]

}

After $ x_2 $

\body_font(10)

End $ x_2 $
"#;
    std::thread::Builder::new()
        .stack_size(32 << 20)
        .spawn(|| {
            let folder = PathBuf::from(env::var_os("YUMARK_FONTS").expect("set YUMARK_FONTS"));
            let mut session = Session::from_font_directory("main.yu", &folder, "").unwrap();
            let changes = [(PathBuf::from("main.yu"), Some(Arc::<str>::from(ARTICLE)))];
            assert_eq!(session.build(1, changes, false, None).unwrap().count, 1);
            let page = session.page(1, 0).unwrap();
            // The canvas reserves face 2 for mathematics. jsarticle magnifies
            // all sizes equally here. Compare optical designs in that unit.
            let sizes: Vec<_> = page
                .items
                .iter()
                .filter_map(|item| match item {
                    Item::Glyph(key, _, _, size, _) if key >> 16 == 2 => Some(*size),
                    _ => None,
                })
                .collect();
            // Each pair is x and its subscript. The table selects 8pt,
            // the explicit scriptsize inside it 7pt. Both 8pt and 9pt
            // use 6pt scripts; the enclosing 10pt text uses 7pt scripts.
            let expected = [10., 7., 9., 6., 8., 6., 7., 5., 9., 6., 10., 7.];
            assert_eq!(sizes.len(), expected.len());
            let unit = sizes[0] / 10.;
            for (size, pt) in sizes.iter().zip(expected) {
                assert!((size / unit - pt).abs() < 0.01, "{sizes:?}");
            }

            // Left-aligned paragraph cells can leave slack on the right.
            // A relation at the margin must not split off the final digit.
            let head = ARTICLE.split_once("...").unwrap().0;
            let text = format!("{head}...\n\n{}", r#"\table(size=8, padding=3, left=0, right=0, grid=true)[l:31%]{

\row[ある場合は $ cal(P)_("Gauss") $。fixed $ 0<epsilon<1 $ では $ sqrt(tau_(n,beta))slash (1+2 tau_(n,beta)) -> 0 $ なら $ cal(P)_("Gauss") $、$ tau_(n,beta) -> theta in (0,+oo) $ なら $ cal(P)_(theta,epsilon) $]

}
"#);
            let path = Path::new("main.yu");
            let changes = [(path.to_owned(), Some(Arc::<str>::from(text.as_str())))];
            session.build(2, changes, false, None).unwrap();
            let row = |needle: &str| {
                session.locate(2, path, text.find(needle).unwrap()).unwrap().unwrap().placement.row
            };
            assert!(row("fixed") < row("0<"));
            assert_eq!(row("0<"), row("では"));
        })
        .unwrap()
        .join()
        .unwrap();
}
