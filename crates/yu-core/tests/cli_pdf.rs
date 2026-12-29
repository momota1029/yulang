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

#[cfg(feature = "pdf")]
#[test]
fn a_tex_destination_selects_structured_export_without_pdf_fonts() {
    let book = Book::new("tex-output");
    book.source(
        r#"use std::mark::format::*
use std::mark::typeset::*
use std::mark::ams::article::*
amsart(manuscript::get())

...

\title: A short note

# Introduction

The equation is $x=1$.
"#,
    );
    let mut run = book.cli();
    run.env("YUMARK_FONTS", book.0.join("missing"))
        .args(["src/main.yu", "-o", "a note.TeX"]);
    assert_eq!(stdout(run.output().unwrap()), "");
    let tex = fs::read_to_string(book.0.join("a note.TeX")).unwrap();
    assert!(tex.contains(r"\documentclass{amsart}"), "{tex}");
    assert!(tex.contains(r"\section{Introduction}"), "{tex}");
    assert!(tex.contains(r"\end{document}"), "{tex}");
    assert!(!book.0.join("src/main.pdf").exists());
}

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

#[test]
fn movie_score_is_a_yulang_value_without_python_or_pdf() {
    let book = Book::new("movie-score-values");
    book.source(include_str!("fixtures/movie-score.yu"));
    let run = book
        .cli()
        .env("YUMARK_MOVIE_PYTHON", book.0.join("missing-python"))
        .args(["test", "src/main.yu"])
        .output()
        .unwrap();
    assert_eq!(stdout(run), "test result: 27 passed; 0 failed\n");
}

#[test]
fn movie_retunes_scores_and_held_voices_without_python_or_pdf() {
    let book = Book::new("movie-retune");
    book.source(include_str!("fixtures/movie-retune.yu"));
    let run = book
        .cli()
        .env("YUMARK_MOVIE_PYTHON", book.0.join("missing-python"))
        .args(["test", "src/main.yu"])
        .output()
        .unwrap();
    assert_eq!(stdout(run), "test result: 15 passed; 0 failed\n");
}

#[test]
fn movie_composes_patterns_and_sections_without_python_or_pdf() {
    let book = Book::new("movie-compose");
    book.source(include_str!("fixtures/movie-compose.yu"));
    let run = book
        .cli()
        .env("YUMARK_MOVIE_PYTHON", book.0.join("missing-python"))
        .args(["test", "src/main.yu"])
        .output()
        .unwrap();
    assert_eq!(stdout(run), "test result: 26 passed; 0 failed\n");
}

#[test]
fn movie_music_interprets_notes_and_scores_without_audio_or_pdf() {
    let book = Book::new("movie-music-effect");
    book.source(include_str!("fixtures/movie-music.yu"));
    let run = book
        .cli()
        .env("PATH", "")
        .args(["test", "src/main.yu"])
        .output()
        .unwrap();
    assert_eq!(stdout(run), "test result: 17 passed; 0 failed\n");
}

#[test]
fn movie_harmonizes_open_slots_and_keeps_written_basses_and_durations() {
    let book = Book::new("movie-harmonize");
    book.source(include_str!("fixtures/movie-harmonize.yu"));
    let run = book
        .cli()
        .env("PATH", "")
        .args(["test", "src/main.yu"])
        .output()
        .unwrap();
    assert_eq!(stdout(run), "test result: 14 passed; 0 failed\n");
}

#[test]
fn movie_harmonization_rejects_invalid_chords_and_plans() {
    let book = Book::new("movie-harmonize-errors");
    for (expr, reason) in [
        (r#"harmonize(0,["C"],line)"#, "positive number of cells"),
        ("harmonize(1,[],line)", "at least one chord"),
        (r#"harmonize(1,["C","G Am"],line)"#, "Invalid chord 'G Am'"),
        (
            r#"harmonize(plan="?",1,["C"],line)"#,
            "needs 2 slots in plan, got 1",
        ),
        (
            r#"harmonize(plan="- ?",1,["C"],line)"#,
            "before the tie at slot 0",
        ),
        (
            r#"harmonize(plan=". -",1,["C"],line)"#,
            "before the tie at slot 1",
        ),
        (
            r#"harmonize(plan="? G/",1,["C"],line)"#,
            "Invalid chord 'G/'",
        ),
    ] {
        book.source(&format!(
            "use std::mark::score::*\nuse std::mark::improv::*\nmy line = read_score(\"0 -\")\nmy part = {expr}\n"
        ));
        let run = book
            .cli()
            .env("PATH", "")
            .args(["run", "src/main.yu"])
            .output()
            .unwrap();
        let err = String::from_utf8_lossy(&run.stderr);
        assert!(
            !run.status.success() && err.contains(reason),
            "{expr}: {err}"
        );
    }
}

#[test]
fn movie_consonance_uses_tuned_pitches_and_actual_overlaps() {
    let book = Book::new("movie-consonance");
    book.source(include_str!("fixtures/movie-consonance.yu"));
    let run = book
        .cli()
        .env("PATH", "")
        .args(["test", "src/main.yu"])
        .output()
        .unwrap();
    assert_eq!(stdout(run), "test result: 12 passed; 0 failed\n");
}

#[test]
fn movie_trades_phrases_on_one_random_stream_without_python_or_pdf() {
    let book = Book::new("movie-trade");
    book.source(include_str!("fixtures/movie-trade.yu"));
    let run = book
        .cli()
        .env("PATH", "")
        .args(["test", "src/main.yu"])
        .output()
        .unwrap();
    assert_eq!(stdout(run), "test result: 11 passed; 0 failed\n");
}

#[test]
fn movie_trading_rejects_invalid_rounds_and_missing_replies() {
    let book = Book::new("movie-trade-errors");
    for (expr, reason) in [
        ("turns 0: trade 1 copy copy intro", "seed outside"),
        ("turns 1: trade 0 copy copy intro", "at least one round"),
        (
            "turns 1: trade 1 copy noop intro",
            "at least one note, phrase or pause",
        ),
        (
            "turns 1: trade 2 copy retrograde intro",
            "required shape `()`",
        ),
        ("alternate keys bass []", "at least one performance"),
    ] {
        book.source(&format!(
            "use std::mark::music::*\nuse std::mark::score::*\nuse std::mark::improv::*\nuse std::mark::performance::*\nmy intro = read_score(\"0\")\nmy copy heard = phrase heard\nmy noop _ = ()\nmy result = {expr}\n"
        ));
        let run = book
            .cli()
            .env("PATH", "")
            .args(["run", "src/main.yu"])
            .output()
            .unwrap();
        let err = String::from_utf8_lossy(&run.stderr);
        assert!(
            !run.status.success() && err.contains(reason),
            "{expr}: {err}"
        );
    }
}

#[test]
fn movie_improvisation_branches_and_rates_independent_scores() {
    let book = Book::new("movie-improvisation");
    book.source(include_str!("fixtures/movie-improv.yu"));
    let run = book
        .cli()
        .env("PATH", "")
        .args(["test", "src/main.yu"])
        .output()
        .unwrap();
    assert_eq!(stdout(run), "test result: 11 passed; 0 failed\n");
}

#[test]
fn movie_improvisation_rejects_missing_handlers_and_incomplete_searches() {
    let book = Book::new("movie-improvisation-errors");
    for (expr, reason) in [
        ("transcribe: solo()", "Unhandled"),
        ("seeded 0: solo()", "seed outside"),
        ("seeded 1: note (choose []) 1", "choose needs at least one"),
        ("takes 1 0: solo()", "takes needs a positive count"),
        ("all_takes 0: solo()", "all_takes needs a positive limit"),
        ("all_takes 3: solo()", "all_takes exceeds its limit"),
        ("best_by (\\p -> 0) []", "best_by needs at least one take"),
    ] {
        book.source(&format!(
            "use std::mark::music::*\nuse std::mark::improv::*\nmy solo() =\n    for _ in 0..<2: note (choose [0,7]) 1\nmy result = {expr}\n"
        ));
        let run = book.cli().args(["run", "src/main.yu"]).output().unwrap();
        let err = String::from_utf8_lossy(&run.stderr);
        assert!(
            !run.status.success() && err.contains(reason),
            "{expr}: {err}"
        );
    }
}

#[test]
fn movie_music_rejects_unhandled_requests_and_invalid_parts() {
    let book = Book::new("movie-music-errors");
    for (action, reason) in [
        ("note 7 2", "Unhandled"),
        (
            "transcribe: note 7 0",
            "note needs a positive number of cells",
        ),
        (
            "transcribe: pause (-1)",
            "pause needs a positive number of cells",
        ),
        ("transcribe: phrase 42", "score"),
        ("transcribe: ()", "transcribe needs at least one"),
        (
            "transcribe: playing::hit (0,1,false,[0],[])",
            "one frequency per pitch",
        ),
        (
            "transcribe: playing::hit (0,1,false,[],[])",
            "missing playing::advance",
        ),
        (
            "transcribe:\n    playing::hit (0,2,false,[],[])\n    playing::advance 1",
            "extends beyond the phrase",
        ),
    ] {
        book.source(&format!("use std::mark::music::*\nmy part = {action}\n"));
        let run = book.cli().args(["run", "src/main.yu"]).output().unwrap();
        let err = String::from_utf8_lossy(&run.stderr);
        assert!(
            !run.status.success() && err.contains(reason),
            "{action}: {err}"
        );
    }
}

#[test]
fn movie_timbre_is_a_yulang_value_without_python_or_pdf() {
    let book = Book::new("movie-timbre-values");
    book.source(include_str!("fixtures/movie-timbre.yu"));
    let run = book
        .cli()
        .env("YUMARK_MOVIE_PYTHON", book.0.join("missing-python"))
        .args(["test", "src/main.yu"])
        .output()
        .unwrap();
    assert_eq!(stdout(run), "test result: 10 passed; 0 failed\n");
}

#[test]
fn movie_instrument_dispatch_keeps_the_key_of_an_indexed_string_branch() {
    // In play_all the other arm is a literal. The call to perform
    // forwards the selected string through an optional record field.
    let book = Book::new("movie-clockwork-check");
    book.source(include_str!("../../../examples/yumark_movie/clockwork.yu"));
    stdout(book.cli().args(["check", "src/main.yu"]).output().unwrap());
}

#[test]
fn movie_timbre_rejects_a_number_as_an_instrument_at_check_time() {
    let book = Book::new("movie-timbre-check");
    book.source(
        r#"use std::mark::movie::*
use std::mark::score::*
my part = read_score("0")
write_movie(hosts=false,manuscript::get())

...

\scene:
    Sound

\perform(sound=42,part)
"#,
    );
    let out = book.cli().args(["check", "src/main.yu"]).output().unwrap();
    let error = String::from_utf8_lossy(&out.stderr);
    assert!(
        !out.status.success() && error.contains("sound_source") && error.contains("int"),
        "{error}"
    );
}

#[test]
fn movie_timbre_rejects_invalid_parameters_before_synthesis() {
    let book = Book::new("movie-timbre-errors");
    for (expr, message) in [
        ("harmonics []", "1..64 amplitudes"),
        ("harmonics [0.0,0.0]", "positive amplitude"),
        ("harmonics [1.01]", "amplitudes in 0..1"),
        ("envelope 0.1 5.1: harmonics [1.0]", "0..5 seconds"),
        ("decay 101.0: harmonics [1.0]", "rate in 0..100"),
        ("chorus 0: harmonics [1.0]", "1..9 voices"),
    ] {
        book.source(&format!("use std::mark::timbre::*\nmy patch = {expr}\n"));
        let run = book.cli().args(["run", "src/main.yu"]).output().unwrap();
        let error = String::from_utf8_lossy(&run.stderr);
        assert!(
            !run.status.success() && error.contains(message),
            "{expr}: {error}"
        );
    }
}

#[cfg(feature = "pdf")]
#[test]
#[ignore = "requires movie Python packages and Yumark fonts"]
fn movie_timbre_is_shared_by_the_drawing_and_all_playback_forms() {
    let book = Book::new("movie-timbre");
    book.source(
        r#"use std::mark::movie::*
use std::mark::score::*
my flute = harmonics [1.0,0.125]
my soft = envelope 0.0625 0.25 flute
my patch = chorus 3: decay 1.5 soft
my part = retune 53: read_score("4 -")
my pair = [part,part]
write_movie(bpm=120,hosts=false,manuscript::get())

...

\scene:
    \timbre_view(patch)

\perform(sound=patch,part)

\perform_all(sound=patch,pair)

\play(sound=patch,edo=53,"4 -")

\perform(part)
"#,
    );
    let out = book
        .cli()
        .args(["movie", "src/main.yu", "--plan", "-o", "sound.mp4"])
        .output()
        .unwrap();
    stdout(out);
    let timing: serde_json::Value =
        serde_json::from_slice(&fs::read(book.0.join("sound.movie/timing.json")).unwrap()).unwrap();
    let notes = timing["cues"][0]["notes"].as_array().unwrap();
    assert_eq!(timing["frames"], 15);
    assert_eq!(notes.len(), 5);
    for note in &notes[..4] {
        assert_eq!(
            note["sound"],
            serde_json::json!(["harmonics", [1.0, 0.125], 0.0625, 0.25, 1.5, 3])
        );
        assert_eq!(note["step"], 17);
        assert_eq!(note["hz"], notes[4]["hz"]);
        assert_eq!(note["end"], 24000);
    }
    assert_eq!(notes[4]["sound"], "keys");
}

#[test]
fn movie_chord_functions_and_voice_leading_without_python_or_pdf() {
    let book = Book::new("movie-harmony");
    book.source(include_str!("fixtures/movie-harmony.yu"));
    let run = book
        .cli()
        .env("YUMARK_MOVIE_PYTHON", book.0.join("missing-python"))
        .args(["test", "src/main.yu"])
        .output()
        .unwrap();
    assert_eq!(stdout(run), "test result: 34 passed; 0 failed\n");
}

#[test]
fn movie_chord_types_reject_bad_inputs_before_running() {
    let book = Book::new("movie-harmony-check");
    for (expr, message) in [
        (r#"progression "Cm" [maj7 0]"#, "required shape `tonic`"),
        ("progression 60 [maj7 0]", "required shape `tonic`"),
        ("progression c [42]", "InconsistentTypes"),
        ("progression f [maj7]", "InconsistentTypes"),
        (r"progression c [\t -> []]", "InconsistentTypes"),
        (r"progression c [\t -> [t,t+7]]", "InconsistentTypes"),
        (r"progression c [\t -> stack [] []]", "required shape `int`"),
    ] {
        book.source(&format!("use std::mark::compose::*\nmy part = {expr}\n"));
        let output = book.cli().args(["check", "src/main.yu"]).output().unwrap();
        let error = String::from_utf8_lossy(&output.stderr);
        assert!(
            !output.status.success() && error.contains(message),
            "{expr}: {error}"
        );
    }
}

#[test]
fn movie_composition_rejects_invalid_inputs() {
    let book = Book::new("movie-compose-errors");
    for (expr, message) in [
        (r#"chords "C | . Am77""#, "Invalid chord 'Am77' at cell 2"),
        (r#"smooth "C . -""#, "Invalid chord '-' at cell 2"),
        (r#"chord "G7/B/C""#, "Invalid chord 'G7/B/C'"),
        (r#"chord "C/""#, "Invalid chord 'C/'"),
        (
            r#"smooth: retune 53: chords "C G""#,
            "Expected a 12-EDO score",
        ),
        ("euclid 9 8", "0..cells hits"),
        ("spans [1,0,2]", "nonzero lengths"),
        (
            "pattern (rest 2) (euclid 1 4)",
            "at least one pitched attack",
        ),
        (
            "arp [3] (triads (major 60) [0])",
            "missing chord tone 3 at cell 0",
        ),
        (
            "fit_cells 4 (degrees (major 60) [0,1,2])",
            "not divisible by 3",
        ),
        ("variations 2 every(0,legato) (rest 4)", "positive period"),
        ("arrange [[]]", "a voice in each section"),
        (
            "chain [degrees (major 60) [0],euclid 1 4]",
            "separate voices",
        ),
    ] {
        book.source(&format!(
            "use std::mark::compose::*\nuse std::mark::score::*\nmy part = {expr}\n"
        ));
        let run = book.cli().args(["run", "src/main.yu"]).output().unwrap();
        let error = String::from_utf8_lossy(&run.stderr);
        assert!(
            !run.status.success() && error.contains(message),
            "{expr}: {error}"
        );
    }
}

#[test]
fn movie_score_rejects_invalid_cells_before_export() {
    let book = Book::new("movie-score-errors");
    for (part, message) in [
        (r#"read_score(" | ")"#, "empty score"),
        (r#"read_score(". -")"#, "Invalid play cell '-'"),
        (r#"read_score("2,,4")"#, "Invalid play cell '2,,4'"),
        (r#"read_score("+1")"#, "Invalid play cell '+1'"),
        (r#"read_drums("X..b")"#, "rhythm needs"),
        ("tune(edo=0,4)", "edo 1..1200"),
        (r#"retune 0: read_score(".")"#, "edo 1..1200"),
        (
            r#"retune 31: read_score(edo=53,"0,4,7")"#,
            "Expected a 12-EDO score",
        ),
        (
            r#"adaptive: read_score(edo=53,"4")"#,
            "Expected a 12-EDO score",
        ),
        ("tune(root=0,0)", "Note outside 16..16000 Hz"),
        (r#"augment 0: read_score("0")"#, "augment needs a positive"),
        (
            r#"diminish 0: read_score("0")"#,
            "diminish needs a positive",
        ),
        (
            r#"diminish 2: read_score(". . .")"#,
            "cell 3 is not divisible by 2",
        ),
        (
            r#"diminish 2: read_score(". 0")"#,
            "cell 1 is not divisible by 2",
        ),
        (
            r#"diminish 2: read_score("0 .")"#,
            "cell 1 is not divisible by 2",
        ),
        (
            r#"canon 0 1: read_score("0")"#,
            "canon needs at least one voice",
        ),
        (r#"canon(2,-1,read_score("0"))"#, "nonnegative gap"),
    ] {
        book.source(&format!("use std::mark::score::*\nmy part = {part}\n"));
        let run = book.cli().args(["run", "src/main.yu"]).output().unwrap();
        let error = String::from_utf8_lossy(&run.stderr);
        assert!(
            !run.status.success() && error.contains(message),
            "{part}: {error}"
        );
    }
}

#[cfg(feature = "pdf")]
#[test]
#[ignore = "requires movie Python packages and Yumark fonts"]
fn movie_labels_follow_the_same_notes_and_curves_across_tempo_restarts() {
    let book = Book::new("movie-labels-plan");
    book.source(include_str!("../../../examples/yumark_movie/labels.yu"));
    let run = book
        .cli()
        .args(["movie", "src/main.yu", "--plan", "-o", "marks.mp4"])
        .output()
        .unwrap();
    stdout(run);
    let timing: serde_json::Value =
        serde_json::from_slice(&fs::read(book.0.join("marks.movie/timing.json")).unwrap()).unwrap();
    let cue = &timing["cues"][0];
    let effects = cue["effects"].as_array().unwrap();
    let hits = |name: &str| {
        let op = effects.iter().find(|op| op[2] == name).unwrap();
        op[3].as_array().unwrap()
    };
    assert_eq!(hits("サビ").len(), 2);
    assert_eq!(hits("サビ")[1]["frame"], 134);
    assert_eq!(hits("ベル")[0]["frame"], 11); // The bell rests for half a beat.
    for (label, sound, count) in [("キック", "kick", 12), ("ベル", "tines", 16)] {
        let notes = cue["notes"].as_array().unwrap();
        let starts = notes.iter().filter(|n| n["sound"] == sound);
        assert_eq!(hits(label).len(), count);
        assert_eq!(starts.clone().count(), count);
        for (note, hit) in starts.zip(hits(label)) {
            let sample = note["start"].as_u64().unwrap();
            assert!(sample.abs_diff(hit["frame"].as_u64().unwrap() * 1600) <= 800);
        }
    }
    let orb = effects.iter().find(|op| op[0] == "orb").unwrap();
    let windows = orb[5].as_array().unwrap();
    assert_eq!(windows.len(), 2);
    for (i, window) in windows.iter().enumerate() {
        assert_eq!(window[0], hits("サビ")[i]["frame"]);
        for (path, curve) in [(2, 2 * i + 1), (3, 2 * i)] {
            let audio = &cue["curves"][curve];
            assert_eq!(window[path][1], audio[1]);
            for (j, sample) in audio[0].as_array().unwrap().iter().enumerate() {
                let frame = window[path][0][j].as_f64().unwrap();
                assert!((frame * 1600.0 - sample.as_f64().unwrap()).abs() < 1e-6);
            }
        }
    }
}

#[cfg(feature = "pdf")]
#[test]
#[ignore = "requires movie Python packages and Yumark fonts"]
fn movie_pattern_repetition_controls_phase_and_section_entries() {
    let book = Book::new("movie-compose-plan");
    book.source(include_str!("../../../examples/yumark_movie/compose.yu"));
    let run = book
        .cli()
        .args(["movie", "src/main.yu", "--plan", "-o", "band.mp4"])
        .output()
        .unwrap();
    stdout(run);
    let timing: serde_json::Value =
        serde_json::from_slice(&fs::read(book.0.join("band.movie/timing.json")).unwrap()).unwrap();
    assert_eq!(timing["frames"], 720);
    let cues = &timing["cues"];
    for (i, first_in_bar) in [[0, 0, 0], [0, 7, 3]].iter().enumerate() {
        let notes = cues[i]["notes"].as_array().unwrap();
        assert_eq!(notes.len(), 15);
        for (bar, step) in first_in_bar.iter().enumerate() {
            assert_eq!(notes[bar * 5]["step"], *step);
            assert_eq!(notes[bar * 5]["start"], (6 * i + 2 * bar) * 48000);
        }
    }
    let band = cues[2]["notes"].as_array().unwrap();
    let first_pluck = band.iter().find(|n| n["sound"] == "pluck").unwrap();
    assert_eq!(first_pluck["start"], 18 * 48000);
    assert_eq!(band.iter().filter(|n| n["sound"] == "kick").count(), 18);
}

#[cfg(feature = "pdf")]
#[test]
#[ignore = "requires the three Yumark fonts"]
fn movie_document_emits_each_cue_once_without_starting_python() {
    let book = Book::new("movie-document");
    book.source(
        r#"use std::mark::movie::*
write_movie(bpm=137, hosts=false, manuscript::get())

...

\card[題][副題]

\zunda(read = "いち")[1]

\chant(shikoku_metan, "に ご".split(" "))[2、5]

\hold(2)
"#,
    );
    let output = book
        .cli()
        .env("YUMARK_MOVIE_PYTHON", book.0.join("missing-python"))
        .args(["run", "-o", "movie.pdf", "src/main.yu"])
        .output()
        .unwrap();
    assert_eq!(
        stdout(output),
        concat!(
            "yumark.movie/1 [\"movie\",137,false]\n",
            "yumark.movie/1 [\"scene\"]\n",
            "yumark.movie/1 [\"speak\",3,1,108,\"1\",\"いち\"]\n",
            "yumark.movie/1 [\"chant\",2,118,[\"に\",\"ご\"],\"2、5\"]\n",
            "yumark.movie/1 [\"hold\",2,\"\"]\n",
        )
    );
    assert!(
        fs::read(book.0.join("movie.pdf"))
            .unwrap()
            .starts_with(b"%PDF")
    );
}

#[cfg(feature = "pdf")]
#[test]
#[ignore = "requires movie Python packages, Poppler, FFmpeg and Yumark fonts"]
fn movie_cli_exports_without_voicevox_and_plan_keeps_the_video() {
    let book = Book::new("movie-command");
    book.source(
        r#"use std::mark::movie::*
write_movie(bpm=120, manuscript::get())

...

\card[一拍][120 BPM]

\chapter[開始]

\subtitle(1)[一拍]

\hold(1)
"#,
    );
    let mut command = book.cli();
    command.args(["movie", "src/main.yu", "-o", "short film.mp4"]);
    stdout(command.output().unwrap());
    let film = book.0.join("short film.mp4");
    assert_eq!(&fs::read(&film).unwrap()[4..8], b"ftyp");
    let folder = book.0.join("short film.movie");
    let timing: serde_json::Value =
        serde_json::from_slice(&fs::read(folder.join("timing.json")).unwrap()).unwrap();
    assert_eq!(timing["frames"], 30);
    assert_eq!(timing["cues"][1]["start"], 15);
    assert_eq!(
        fs::read_to_string(folder.join("subtitles.srt")).unwrap(),
        "1\n00:00:00,000 --> 00:00:00,500\n一拍\n\n"
    );
    fs::write(&film, b"previous").unwrap();
    stdout(command.arg("--plan").output().unwrap());
    assert_eq!(fs::read(film).unwrap(), b"previous");
}

#[cfg(feature = "pdf")]
#[test]
#[ignore = "requires movie Python packages, Poppler, FFmpeg and Yumark fonts"]
fn movie_subdivisions_keep_their_hits_and_invalidate_only_changed_cues() {
    let book = Book::new("movie-beats");
    let script = r#"use std::mark::movie::*
use std::mark::drawing::ink
write_movie(bpm=120, hosts=false, manuscript::get())

...

\stage(ink 15 21 53)

\pop[音|楽]

\rhythm(division=3,"X.x")

\ripple(112)

\rhythm("x.")
"#;
    book.source(script);
    let mut command = book.cli();
    command.args(["movie", "src/main.yu", "-o", "rhythm.mp4"]);
    let first = stdout(command.output().unwrap());
    assert!(first.contains("Reused 0/2"), "{first}");
    let timing: serde_json::Value =
        serde_json::from_slice(&fs::read(book.0.join("rhythm.movie/timing.json")).unwrap())
            .unwrap();
    assert_eq!(timing["frames"], 23);
    assert_eq!(timing["cues"][0]["hits"][1]["frame"], 10);
    assert_eq!(timing["cues"][1]["start"], 15);
    let before = fs::read(book.0.join("rhythm.mp4")).unwrap();
    book.source(&script.replace("X.x", "Xx."));
    let changed = stdout(command.output().unwrap());
    assert!(changed.contains("Reused 1/2"), "{changed}");
    assert_ne!(before, fs::read(book.0.join("rhythm.mp4")).unwrap());
}

#[cfg(feature = "pdf")]
#[test]
#[ignore = "requires movie Python packages, Poppler, FFmpeg and Yumark fonts"]
fn movie_score_views_follow_the_parts_without_explicit_holds() {
    let book = Book::new("movie-score-views");
    book.source(include_str!("../../../examples/yumark_movie/score_view.yu"));
    let mut command = book.cli();
    command.args(["movie", "src/main.yu", "--score", "-o", "views.mp4"]);
    stdout(command.output().unwrap());
    let folder = book.0.join("views.movie");
    let timing: serde_json::Value =
        serde_json::from_slice(&fs::read(folder.join("timing.json")).unwrap()).unwrap();
    assert_eq!(timing["frames"], 150);
    let first = &timing["cues"][0];
    assert_eq!(first["end"], 60);
    assert_eq!(first["effects"][1][0], "markers");
    assert_eq!(first["effects"][1][2][0][2].as_array().unwrap().len(), 1);
    let trio = &timing["cues"][1];
    assert_eq!(trio["notes"].as_array().unwrap().len(), 24);
    for i in 0..3 {
        let marker = &trio["effects"][i + 1][2][0];
        let note = &trio["notes"][i * 8];
        assert_eq!(marker[0], i * 15);
        assert_eq!(marker[2].as_array().unwrap().len(), 2);
        assert_eq!(note["start"], 96000 + i * 24000);
        assert_eq!(note["pan"], i as i32 * 50 - 50);
    }
    assert_eq!(
        fs::metadata(folder.join("score.wav")).unwrap().len(),
        44 + 5 * 48000 * 4
    );
}

#[cfg(feature = "pdf")]
#[test]
#[ignore = "requires movie Python packages, Poppler, FFmpeg and Yumark fonts"]
fn movie_retunes_a_chord_and_reuses_the_same_drawn_performers() {
    let book = Book::new("movie-score");
    let script = r#"use std::mark::movie::*
use std::mark::drawing::ink
write_movie(bpm=120, manuscript::get())

...

\duo()

\stage(ink 16 23 53)

\play(edo=53,sync=true,"0,4,7 -")

\drum("kick","X...")

\hold(1)
"#;
    book.source(script);
    let mut command = book.cli();
    command.args(["movie", "src/main.yu", "--score", "-o", "out.mp4"]);
    stdout(command.output().unwrap());
    let dir = book.0.join("out.movie");
    let timing: serde_json::Value =
        serde_json::from_slice(&fs::read(dir.join("timing.json")).unwrap()).unwrap();
    let cue = &timing["cues"][0];
    assert_eq!(cue["notes"][1]["step"], 17);
    assert_eq!(cue["notes"][2]["step"], 31);
    assert_eq!(cue["hits"].as_array().unwrap().len(), 1);
    let score = fs::read(dir.join("score.wav")).unwrap();
    assert_eq!(score.len(), 44 + 24000 * 4);
    book.source(&script.replace("edo=53", "edo=12"));
    let log = stdout(command.output().unwrap());
    assert!(log.contains("Reused 1/1"), "{log}");
    assert_ne!(score, fs::read(dir.join("score.wav")).unwrap());
}
