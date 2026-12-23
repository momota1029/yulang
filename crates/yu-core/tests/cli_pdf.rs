#![cfg(feature = "syntax")]
//! File execution has a console, program arguments and a separate print job.
use std::{
    fs,
    path::PathBuf,
    process::{Command, Output},
};

struct Book(PathBuf);

impl Book {
    fn new(name: &str) -> Self {
        let dir = std::env::temp_dir().join(format!("yu-cli-{name}-{}", std::process::id()));
        fs::create_dir(&dir).unwrap();
        fs::create_dir(dir.join("src")).unwrap();
        Self(dir)
    }

    fn source(&self, body: &str) {
        fs::write(self.0.join("src/main.yu"), body).unwrap();
    }

    fn cli(&self) -> Command {
        let mut run = Command::new(env!("CARGO_BIN_EXE_yulang"));
        run.current_dir(&self.0);
        run
    }
}

impl Drop for Book {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn stdout(output: Output) -> String {
    assert!(output.status.success(), "{output:?}");
    String::from_utf8(output.stdout).unwrap()
}

const PREAMBLE: &str =
    "use std::mark::format::*\nuse std::mark::typeset::*\nuse std::mark::article::*\n";
const BODY: &str = "\n\n...\n\n式$x$の値。\n";

#[test]
fn ordinary_files_ignore_the_proposal_and_keep_program_arguments() {
    let book = Book::new("ordinary");
    book.source("say args::get()\nsay \"spacing body smaller\"");
    for mut args in [vec![], vec!["run"]] {
        args.extend(["src/main.yu", "-o", "out.pdf", "--", "-o", "a b"]);
        assert_eq!(
            stdout(book.cli().args(args).output().unwrap()),
            "[-o, a b]\nspacing body smaller\n"
        );
    }
    for args in [
        vec!["src/main.yu", "-o"],
        vec!["-o", "a", "src/main.yu", "-o", "b"],
    ] {
        let output = book.cli().args(args).output().unwrap();
        assert!(
            !output.status.success() && output.stdout.is_empty(),
            "{output:?}"
        );
    }
    assert!(!book.0.join("out.pdf").exists());
    assert!(!book.0.join("src/main.pdf").exists());
}

#[test]
fn only_an_executed_writer_requires_fonts_and_commands_are_private() {
    let book = Book::new("private");
    book.source(&format!("{PREAMBLE}say output_path()\ncase args::get():\n    [\"print\"] -> write_article manuscript::get()\n    _ -> say \"spacing body smaller\"{BODY}"));
    let mut run = book.cli();
    run.env("YUMARK_FONTS", book.0.join("missing"))
        .args(["-o", "a b.pdf", "src/main.yu", "--"]);
    assert_eq!(
        stdout(run.output().unwrap()),
        "a b.pdf\nspacing body smaller\n"
    );
    let output = run.arg("print").output().unwrap();
    assert!(!output.status.success(), "{output:?}");
    assert_eq!(output.stdout, b"a b.pdf\n");
    let reason = if cfg!(feature = "pdf") {
        "latinmodern-math.otf"
    } else {
        "syntax,pdf"
    };
    assert!(
        String::from_utf8_lossy(&output.stderr).contains(reason),
        "{output:?}"
    );
    assert!(!book.0.join("a b.pdf").exists());
    book.source(&format!("{PREAMBLE}print_job::start \"forged.pdf\""));
    let output = book.cli().args(["check", "src/main.yu"]).output().unwrap();
    assert!(
        !output.status.success() && String::from_utf8_lossy(&output.stderr).contains("print_job"),
        "{output:?}"
    );
}

#[cfg(feature = "pdf")]
#[test]
#[ignore = "requires the three Yumark fonts"]
fn proposals_and_author_paths_do_not_leak_to_the_console_or_replace_sources() {
    let book = Book::new("print");
    let article = format!(
        "{PREAMBLE}say output_path()\nsay args::get()\nwrite_article manuscript::get()\nsay \"done\"{BODY}"
    );
    book.source(&article);
    let out = book
        .cli()
        .args(["src/main.yu", "--", "--html"])
        .output()
        .unwrap();
    assert_eq!(stdout(out), "src/main.pdf\n[--html]\ndone\n");
    let bytes = fs::read(book.0.join("src/main.pdf")).unwrap();
    assert!(bytes.starts_with(b"%PDF-"));
    let out = book
        .cli()
        .args(["run", "src/main.yu", "-o", "別名.pdf"])
        .output()
        .unwrap();
    assert_eq!(stdout(out), "別名.pdf\n[]\ndone\n");
    assert_eq!(fs::read(book.0.join("別名.pdf")).unwrap(), bytes);

    let output = book
        .cli()
        .args(["src/main.yu", "-o", "src/main.yu"])
        .output()
        .unwrap();
    assert!(
        !output.status.success()
            && String::from_utf8_lossy(&output.stderr).contains("refusing to overwrite"),
        "{output:?}"
    );
    assert_eq!(
        fs::read_to_string(book.0.join("src/main.yu")).unwrap(),
        article
    );
    book.source(&format!("{PREAMBLE}use std::mark::jlreq::*\nwrite_japanese(path=\"author.pdf\", manuscript::get()){BODY}"));
    let out = book
        .cli()
        .args(["-o", "ignored.pdf", "src/main.yu"])
        .output()
        .unwrap();
    assert_eq!(stdout(out), "");
    assert!(!book.0.join("ignored.pdf").exists());
    assert!(
        fs::read(book.0.join("author.pdf"))
            .unwrap()
            .starts_with(b"%PDF-")
    );
    book.source(&format!(
        "{PREAMBLE}write_article manuscript::get()\nbuiltin::abort \"stop\"{BODY}"
    ));
    let output = book.cli().args(["src/main.yu"]).output().unwrap();
    assert!(
        !output.status.success() && String::from_utf8_lossy(&output.stderr).contains("stop"),
        "{output:?}"
    );
    assert_eq!(fs::read(book.0.join("src/main.pdf")).unwrap(), bytes);
}

#[cfg(feature = "pdf")]
#[test]
#[ignore = "requires the Yumark fonts"]
fn notes_typeset_the_manuscript_and_respect_explicit_body_font_paths() {
    let book = Book::new("notes");
    book.source(include_str!("../../../examples/yumark_notes/quickstart.yu"));
    let mut run = book.cli();
    run.args(["run", "src/main.yu", "-o", "note.pdf"]);
    let missing = std::env::join_paths(["face one.otf", "face two.otf"]).unwrap();
    let out = run.env("YUMARK_BODY_FONTS", missing).output().unwrap();
    assert!(!out.status.success());
    assert!(
        String::from_utf8_lossy(&out.stderr).contains("face one.otf"),
        "{out:?}"
    );
    assert!(!book.0.join("note.pdf").exists());

    let out = run.env_remove("YUMARK_BODY_FONTS").output().unwrap();
    assert_eq!(stdout(out), "");
    assert!(
        fs::read(book.0.join("note.pdf"))
            .unwrap()
            .starts_with(b"%PDF-")
    );
}

#[cfg(feature = "pdf")]
#[test]
#[ignore = "requires the Yumark fonts"]
fn inline_code_in_a_table_keeps_literal_pipes_and_undefined_commands() {
    let book = Book::new("notes-inline");
    book.source(include_str!("../../../examples/yumark_notes/inline.yu"));
    let out = book
        .cli()
        .args(["run", "src/main.yu", "-o", "inline.pdf"])
        .env_remove("YUMARK_BODY_FONTS")
        .output()
        .unwrap();
    assert_eq!(stdout(out), "");
    let pdf = fs::read(book.0.join("inline.pdf")).unwrap();
    assert!(pdf.starts_with(b"%PDF-"));
    let objects = String::from_utf8_lossy(&pdf);
    assert!(objects.contains("yulang-inference-ja.pdf)"));
    assert!(!objects.contains("/URI(url)"));
}
