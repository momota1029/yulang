//! Exercise the native library as a downstream editor, without JSON or a child process.
#![cfg(all(feature = "syntax", feature = "pdf", not(target_arch = "wasm32")))]
use std::{
    collections::HashMap,
    env, fs,
    path::{Path, PathBuf},
    sync::Arc,
};
use yu_core::yumark::{self, Fonts, Item, Reveal, Session};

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
            assert!(session.build(2, delta("missing_name"), true, None).is_err());
            assert!(session.latex(1).is_err());
            assert!(session.page(1, 0).is_ok());
            assert!(session.build(1, delta(MANUSCRIPT), true, None).is_err());
            let changed = MANUSCRIPT.replace("sqrt(9)", "sqrt(16)");
            session.build(3, delta(&changed), true, None).unwrap();
            assert!(session.latex(3).unwrap().contains(r"\sqrt{16}"));
            assert!(session.page(3, 1).is_err());
            assert!(session.page(1, 0).is_err());
        })
        .unwrap()
        .join()
        .unwrap();
}
