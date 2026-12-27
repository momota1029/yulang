//! A fresh print job for a closed manuscript revision. A native session
//! can already own the checked program. Standalone exports compile first.
use super::{
    latex,
    proof::{Problem, diagnostic},
};
use std::{
    collections::HashMap,
    io,
    path::{Path, PathBuf},
    sync::Arc,
};
use yu_core::effect::nominal::syntax::script::{ManuscriptSession, PrintJob, RunError, Script};

pub(crate) fn latex(entry: &Path, files: &HashMap<PathBuf, Arc<str>>) -> Result<String, Problem> {
    let source = files
        .get(entry)
        .ok_or_else(|| format!("missing {}", entry.display()))?;
    let mut session = ManuscriptSession::new(entry, "paper", "site");
    let (script, _) = session
        .compile_with_sources(source.clone(), files, |_| {})
        .map_err(|e| {
            let path = e.source.as_deref().unwrap_or(entry);
            let message = e
                .yumark_body_message(true)
                .unwrap_or_else(|| format!("{:?}", e.cause));
            match files.get(path).filter(|s| s.get(e.range.clone()).is_some()) {
                Some(file) => diagnostic(&message, path, file, e.range),
                None => Problem::Message(message),
            }
        })?;

    print(script, entry, files, &[], &[], &[], &[])
}

pub(super) fn print(
    script: &Script,
    entry: &Path,
    files: &HashMap<PathBuf, Arc<str>>,
    slides: &[latex::Placed<'_>],
    displays: &[(&str, Option<f32>)],
    labels: &[(String, String)],
    aliases: &[(String, String)],
) -> Result<String, Problem> {
    // Keep say output separate. The suggested name is visible to the writer,
    // but a returned path never authorizes a file write here.
    let mut documents = Vec::new();
    let mut location = None;
    script
        .run_preview_print_job(
            &mut io::sink(),
            65_536,
            |name| {
                files
                    .get(&entry.with_file_name(name))
                    .cloned()
                    .ok_or_else(|| format!("missing manuscript resource {name:?}"))
            },
            |name, input, range| {
                // Only a resource supplied by this map has a navigable origin.
                if let Some((path, file)) = files.get_key_value(&entry.with_file_name(name))
                    && Arc::ptr_eq(input, file)
                {
                    location = Some((path, file, range));
                }
            },
            PrintJob {
                destination: &entry.with_extension("tex").display().to_string(),
                options: Ok(&["--latex".into()]),
                documents: &mut documents,
            },
        )
        .map_err(|e| match (e, location) {
            (RunError::Abort(message), Some((path, file, range))) => {
                diagnostic(&message, path, file, range)
            }
            (RunError::Abort(message), _) => Problem::Message(message.to_string()),
            (e, _) => Problem::Message(format!("run: {e:?}")),
        })?;
    let [(_, commands)] = documents.as_slice() else {
        return Err(format!("expected one LaTeX document, got {}", documents.len()).into());
    };
    let source = commands
        .strip_prefix("latex\n")
        .ok_or_else(|| "expected LaTeX source".to_owned())?;
    let media = files
        .get(Path::new(".yumark-media"))
        .filter(|_| source.contains("slide-picture "))
        .map(|data| super::scene::graphic::dimensions(data))
        .unwrap_or_default();
    if !labels.is_empty() {
        latex::with_labels(source, slides, media, displays, labels, aliases)
    } else if !displays.is_empty() || !media.is_empty() {
        latex::with_media(source, slides, media, displays)
    } else if slides.is_empty() {
        latex::export(source)
    } else {
        latex::placed(source, slides)
    }
    .map_err(|e| Problem::Message(format!("LaTeX: {e}")))
}

#[cfg(test)]
mod tests {
    use super::*;

    // Match the native editor's stack for a whole manuscript.
    fn on_editor_stack<T: Send + 'static>(f: impl FnOnce() -> T + Send + 'static) -> T {
        std::thread::Builder::new()
            .stack_size(32 * 1024 * 1024)
            .spawn(f)
            .unwrap()
            .join()
            .unwrap()
    }

    fn render(main: &str, more: &[(&str, &str)]) -> Result<String, Problem> {
        let mut files = HashMap::from([(PathBuf::from("book/main.yu"), Arc::<str>::from(main))]);
        for &(name, text) in more {
            files.insert(Path::new("book").join(name), text.into());
        }
        on_editor_stack(move || latex(Path::new("book/main.yu"), &files))
    }

    #[test]
    fn missing_yumark_body_keeps_the_insertion_point_and_repair_example() {
        let main = "...\r\n[図]:wrap:  \r\n本文";
        let at = main.find("本文").unwrap();
        let Problem::Located(message, path, start, end, line) = render(main, &[]).unwrap_err()
        else {
            panic!("expected a source location");
        };
        assert_eq!(path, Path::new("book/main.yu"));
        assert_eq!((start, end, line), (at, at, 3));
        assert!(message.contains("Indent"), "{message}");
        assert!(message.contains("[図]:wrap:\n        Text"), "{message}");
    }

    #[test]
    fn program_arguments_do_not_select_a_tex_job() {
        use yu_core::effect::nominal::syntax::{Prelude, script::Host};
        on_editor_stack(|| {
            let main = r#"use std::mark::format::*
use std::mark::article::*

write_article manuscript::get()

...

Body
"#;
            let script = Prelude::standard()
                .unwrap()
                .compile_script(main.into())
                .unwrap();
            let mut out = Vec::new();
            let result = script.run_with_args(&mut out, 65_536, Host::Preview, &["--latex".into()]);
            assert!(
                matches!(result, Err(RunError::Abort(message)) if message.contains("expected math_pdf"))
            );
            assert!(out.is_empty());
        });
    }

    #[test]
    fn aliased_writer_reads_only_open_chapters_and_resources() {
        let main = r#"use std::mark::format::*
use std::mark::typeset::*
use std::mark::article::*
use std::mark::journal::{*, write_journal as publish}

say "console only"
publish manuscript::get()

...

\title: Field notes

\embed mod chapter

\bibliography("refs.bib")
"#;
        let chapter = r#"emit manuscript::get()

...

#:shore Shore
See \bib("tide").
"#;
        let tex = render(
            main,
            &[
                ("chapter.yu", chapter),
                ("refs.bib", "@misc{tide,title={High water}}"),
            ],
        )
        .unwrap();
        assert!(tex.contains(r"\title{Field notes}"));
        assert!(tex.contains(r"\section{Shore}"));
        assert!(tex.contains(r"\cite{tide}") && tex.contains("High water"));
        assert!(!tex.contains("console only"));
        let missing = render(main, &[("chapter.yu", chapter)]).unwrap_err();
        assert!(
            matches!(&missing, Problem::Message(s) if s.contains("missing manuscript resource") && s.contains("refs.bib")),
            "{missing:?}"
        );
    }

    #[test]
    fn writer_style_is_visible_to_the_manuscript() {
        let main = r#"use std::mark::format::*
use std::mark::typeset::*
use std::mark::jlreq::*

my size_text() = current().size.show
write_japanese(em=13, manuscript::get())

...

Size \size_text().
"#;
        let tex = render(main, &[]).unwrap();
        assert!(tex.contains("Size 13."), "{tex}");
    }

    #[test]
    fn explicit_latex_writer_works_without_fonts() {
        let main = include_str!("../../../../examples/yumark_latex/main.yu");
        let tex = render(main, &[]).unwrap();
        assert!(tex.contains(r"\eqref{total}"));
        assert!(tex.contains(r"\bibitem{data}"));
    }

    #[test]
    fn export_never_grants_ambient_file_io() {
        let main = r#"use std::mark::format::*
use std::mark::article::*

my path = std::text::path::of_bytes: std::text::str::to_bytes "private.txt"
my _ = std::io::file::file::load path
write_article manuscript::get()

...

Body
"#;
        let error = render(main, &[]).unwrap_err();
        assert!(
            matches!(&error, Problem::Message(s) if s.contains("unsupported-host-capability") && s.contains("std::io::file::file")),
            "{error:?}"
        );
    }
}
