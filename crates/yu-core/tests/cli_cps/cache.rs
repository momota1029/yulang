//! Real CLI processes with isolated cache roots. Compare diagnostics,
//! committed output and exit status against the same binary with reuse off.
use std::{
    fs,
    path::{Path, PathBuf},
    process::{Command, Output},
    time::{Duration, SystemTime},
};

struct Project {
    root: tempfile::TempDir,
    home: PathBuf,
}

impl Project {
    fn new(source: &str) -> Self {
        let root = tempfile::tempdir().unwrap();
        let home = root.path().join("home");
        #[cfg(unix)]
        {
            use std::os::unix::fs::DirBuilderExt;
            fs::DirBuilder::new().mode(0o700).create(&home).unwrap();
        }
        #[cfg(not(unix))]
        fs::create_dir(&home).unwrap();
        let project = Self { root, home };
        project.write("main.yu", source);
        project
    }

    fn write(&self, path: &str, text: &str) {
        let path = self.root.path().join(path);
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(path, text).unwrap();
    }

    fn run(&self, args: &[&str], share: bool) -> Output {
        let mut cmd = Command::new(env!("CARGO_BIN_EXE_yulang"));
        cmd.current_dir(self.root.path())
            .env("HOME", &self.home)
            .env("LOCALAPPDATA", &self.home)
            .env("XDG_CACHE_HOME", &self.home)
            .env_remove("YUAMI_CACHE")
            .env_remove("YULANG_CACHE");
        if !share {
            cmd.env("YULANG_CACHE", "off");
        }
        cmd.arg("run").args(args).output().unwrap()
    }

    fn compare(&self, args: &[&str]) -> Output {
        let expected = self.run(args, false);
        let result = self.run(args, true);
        assert_eq!(result, expected, "{args:?}");
        result
    }

    fn files(&self) -> Vec<PathBuf> {
        let mut root = self.home.clone();
        if cfg!(target_os = "macos") {
            root.push("Library/Caches");
        }
        fs::read_dir(root.join("yulang/checked"))
            .into_iter()
            .flatten()
            .map(|e| e.unwrap().path())
            .filter(|p| p.extension().is_some_and(|x| x == "yuc"))
            .collect()
    }

    fn mark(&self) -> PathBuf {
        let [image]: [PathBuf; 1] = self.files().try_into().unwrap();
        fs::File::options()
            .write(true)
            .open(&image)
            .unwrap()
            .set_modified(SystemTime::UNIX_EPOCH + Duration::from_secs(1_000_000_000))
            .unwrap();
        image
    }
}

fn modified(path: &Path) -> SystemTime {
    path.metadata().unwrap().modified().unwrap()
}

#[test]
fn transitive_body_shadow_and_unused_errors_invalidate_the_whole_image() {
    let p = Project::new("use mod middle::*\nsay: score 4\n");
    p.write("middle.yu", "use mod value::*\npub score x = f (x+1)\n");
    p.write("value.yu", "pub f x = x*2\n");
    let run = || p.compare(&["main.yu"]);
    assert_eq!(run().stdout, b"10\n");
    let image = p.mark();
    let time = modified(&image);
    assert_eq!(run().stdout, b"10\n");
    assert_eq!(modified(&image), time);

    // An unselected candidate below the importer has become a file.
    p.write("middle/value/mod.yu", "pub f x = 0\n");
    let conflict = run();
    assert!(!conflict.status.success() && conflict.stdout.is_empty());
    assert!(String::from_utf8_lossy(&conflict.stderr).contains("Conflict"));
    fs::remove_file(p.root.path().join("middle/value/mod.yu")).unwrap();
    p.write("value.yu", "pub f x = x*2\nmy bad(x:int):int = x + false\n");
    let bad = run();
    assert!(!bad.status.success() && bad.stdout.is_empty());
    assert!(String::from_utf8_lossy(&bad.stderr).contains("value.yu"));
    assert_eq!(modified(&image), time);

    // Same length and timestamp as a valid revision must not suffice.
    p.write("value.yu", "pub f x = x*2\n");
    let file = p.root.path().join("value.yu");
    let stamp = modified(&file);
    p.write("value.yu", "pub f x = x*3\n");
    fs::File::options()
        .write(true)
        .open(&file)
        .unwrap()
        .set_modified(stamp)
        .unwrap();
    // The argument to the changed function is (4+1), then (5+1).
    assert_eq!(run().stdout, b"15\n");
    assert_ne!(modified(&image), time);
    p.write("main.yu", "use mod middle::*\nsay: score 5\n");
    assert_eq!(run().stdout, b"18\n");
    fs::remove_file(file).unwrap();
    assert!(!run().status.success());
}

#[test]
fn inline_module_and_damaged_records_take_the_ordinary_path_on_a_miss() {
    let p = Project::new(
        "mod inner:\n    use mod leaf::*\n    pub score x = add x\nsay: inner::score 1\n",
    );
    p.write("inner/leaf.yu", "pub add x = x+20\n");
    assert_eq!(p.run(&["main.yu"], false).stdout, b"21\n");
    assert!(p.files().is_empty());
    assert_eq!(p.compare(&["main.yu"]).stdout, b"21\n");
    let image = p.mark();
    let time = modified(&image);
    assert_eq!(p.compare(&["main.yu"]).stdout, b"21\n");
    assert_eq!(modified(&image), time);
    let mut bytes = fs::read(&image).unwrap();
    let i = bytes.len() - 40;
    bytes[i] ^= 1;
    for broken in [&bytes[..], &bytes[..2]] {
        fs::write(&image, broken).unwrap();
        assert_eq!(p.compare(&["main.yu"]).stdout, b"21\n");
        assert_ne!(fs::read(&image).unwrap(), broken);
    }
    p.write("inner/leaf.yu", "pub add x = x+30\n");
    assert_eq!(p.compare(&["main.yu"]).stdout, b"31\n");
}

#[test]
fn invocation_depth_and_initialization_are_fresh_after_a_hit() {
    let p = Project::new(
        r#"mod box:
    pub seed = {say "open"; 1+2}
my fib n = if n < 2: n else: fib(n-1)+fib(n-2)
say: fib 10"#,
    );
    assert_eq!(p.compare(&["main.yu"]).stdout, b"open\n55\n");
    let image = p.mark();
    let time = modified(&image);
    let shallow = p.compare(&["--depth", "4", "main.yu"]);
    assert!(!shallow.status.success());
    assert_eq!(shallow.stdout, b"open\n");
    assert_eq!(p.compare(&["main.yu"]).stdout, b"open\n55\n");
    assert_eq!(modified(&image), time);
    assert!(p.compare(&["--print-roots", "main.yu"]).status.success());
    assert_eq!(modified(&image), time);
}

#[test]
fn deferred_diagnostics_and_host_actions_are_not_disk_images() {
    let p = Project::new("say 41\nmy bad(x:int):int = x + false\n");
    let bad = p.compare(&["main.yu"]);
    assert_eq!(bad.stdout, b"41\n");
    assert!(!bad.status.success());
    p.write("main.yu", "mod box:\n    pub seed = 3\nsay (args::get())\n");
    for arg in ["apple", "pear"] {
        assert_eq!(
            p.compare(&["main.yu", "--", arg]).stdout,
            format!("[{arg}]\n").as_bytes()
        );
    }
    assert!(p.files().is_empty());
}

#[cfg(unix)]
#[test]
fn changing_a_lexical_alias_rechecks_even_identical_files() {
    use std::os::unix::fs::symlink;
    let p = Project::new("use mod leaf::*\nsay: f 4\n");
    let path = |name: &str| p.root.path().join(name);
    let link = |from: &str, to: &str| symlink(from, path(to)).unwrap();
    for name in ["one.yu", "two.yu"] {
        p.write(name, "pub f x = x+2\n");
    }
    link("one.yu", "leaf.yu");
    link("main.yu", "start.yu");
    let run = || p.compare(&["start.yu"]);
    assert_eq!(run().stdout, b"6\n");
    let image = p.mark();
    let time = modified(&image);
    assert_eq!(run().stdout, b"6\n");
    assert_eq!(modified(&image), time);
    fs::remove_file(path("leaf.yu")).unwrap();
    link("two.yu", "leaf.yu");
    assert_eq!(run().stdout, b"6\n");
    assert_ne!(modified(&image), time);
    p.mark();
    fs::rename(path("main.yu"), path("new.yu")).unwrap();
    fs::remove_file(path("start.yu")).unwrap();
    link("new.yu", "start.yu");
    assert_eq!(run().stdout, b"6\n");
    assert_ne!(modified(&image), time);
}

#[cfg(unix)]
#[test]
fn a_shared_store_falls_back_to_full_checking_without_replacing_the_entry() {
    use std::os::unix::fs::PermissionsExt;
    let p = Project::new("use mod data::*\nsay: score 4\n");
    p.write("data.yu", "pub score x = x+2\n");
    let run = || p.compare(&["main.yu"]);
    assert_eq!(run().stdout, b"6\n");
    let image = p.mark();
    let time = modified(&image);
    let dir = image.parent().unwrap();
    fs::set_permissions(dir, fs::Permissions::from_mode(0o770)).unwrap();
    p.write("data.yu", "pub score x = x+3\n");
    assert_eq!(run().stdout, b"7\n");
    assert_eq!(modified(&image), time);
    fs::set_permissions(dir, fs::Permissions::from_mode(0o700)).unwrap();
    assert_eq!(run().stdout, b"7\n");
    assert_ne!(modified(&image), time);
}

#[test]
fn a_saved_collection_keeps_tag_projections_and_numeric_widths() {
    let p = Project::new(
        r#"mod seed:
    pub n = 1
my xs = [nil,just seed::n]
case xs:
    [nil,just a] -> say: [just a,nil] == [just 1,nil]
    _ -> say false
say: [9007199254740993,1.0].eq [9007199254740992,1.0]
say: [9007199254740993] == [9007199254740992]
"#,
    );
    let run = || p.compare(&["main.yu"]);
    assert_eq!(run().stdout, b"true\ntrue\nfalse\n");
    let image = p.mark();
    let time = modified(&image);
    assert_eq!(run().stdout, b"true\ntrue\nfalse\n");
    assert_eq!(modified(&image), time);
}

#[test]
fn a_saved_module_keeps_the_lexical_meaning_of_a_nullfix_use() {
    let p = Project::new("use mod tools::*\nsay: (last, read 4)\n");
    p.write("tools.yu", "pub last = 7\npub read x = x+last\n");
    assert_eq!(
        p.run(&["--print-roots", "main.yu"], false).stdout,
        b"(7, 11)\nrun roots [()]\n"
    );
    let run = || p.compare(&["main.yu"]);
    assert_eq!(run().stdout, b"(7, 11)\n");
    let image = p.mark();
    let time = modified(&image);
    assert_eq!(run().stdout, b"(7, 11)\n");
    assert_eq!(modified(&image), time);
}

#[test]
fn a_warning_is_repeated_by_every_run() {
    let rules = "struct user_id {raw:int}\ncast(x:user_id): int = x.raw\n\
                 my c = false\nmy x = if c: 1 else: user_id {raw:7}\n";
    let warned = Project::new(&format!("{rules}my y = x\nsay 3\n"));
    for _ in 0..2 {
        let result = warned.compare(&["main.yu"]);
        assert!(result.status.success(), "{result:?}");
        assert_eq!(result.stdout, b"3\n");
        assert!(result.stderr.starts_with(b"warning: "), "{result:?}");
    }
    // A program that reads another file is the kind that can be saved.
    let linked = Project::new(&format!("mod other;\n{rules}my y = x\nsay 3\n"));
    linked.write("other.yu", "pub value = 1\n");
    for _ in 0..2 {
        let result = linked.compare(&["main.yu"]);
        assert_eq!(result.stdout, b"3\n", "{result:?}");
        assert!(result.stderr.starts_with(b"warning: "), "{result:?}");
    }
    assert!(linked.files().is_empty());
}

#[cfg(feature = "pdf")]
#[test]
fn print_images_reexecute_the_writer_with_fresh_arguments_and_modules() {
    let source = r#"use std::mark::format::*
use std::mark::typeset::*
use std::mark::ams::article::*
use mod data::*
say output_path()
say args::get()
say paper_serial
amsart(manuscript::get())

...

\title: A short note

# Introduction

The equation is $x=1$.
"#;
    let p = Project::new(source);
    p.write("data.yu", "pub paper_serial = 42\n");
    let save = |name: &str, arg: &str| {
        let output = p.run(&["main.yu", "-o", name, "--", arg], true);
        assert!(output.status.success(), "{output:?}");
        let doc = fs::read_to_string(p.root.path().join(name)).unwrap();
        assert!(doc.contains(r"\section{Introduction}"));
        (output.stdout, doc)
    };
    let (first, tex) = save("first.tex", "one");
    assert_eq!(first, b"first.tex\n[one]\n42\n");
    let image = p.mark();
    let stamp = modified(&image);
    let (second, next) = save("second.tex", "two");
    assert_eq!(second, b"second.tex\n[two]\n42\n");
    assert_eq!(tex, next);
    assert_eq!(modified(&image), stamp);

    p.write("data.yu", "pub paper_serial = 43\n");
    assert_eq!(save("third.tex", "three").0, b"third.tex\n[three]\n43\n");
    assert_ne!(modified(&image), stamp);

    let stamp = modified(&p.mark());
    p.write("main.yu", &source.replace("A short note", "A longer note"));
    let (_, edited) = save("edited.tex", "four");
    assert!(edited.contains("A longer note"));
    assert!(!edited.contains("A short note"));
    assert_eq!(modified(&image), stamp);

    // Preserve the checked prefix across a different number of plain
    // paragraphs. Re-read the arguments and the linked value each time.
    p.write("main.yu", &format!("{source}\nAnother paragraph.\n"));
    let (out, extra) = save("extra.tex", "more");
    assert_eq!(out, b"extra.tex\n[more]\n43\n");
    assert!(extra.contains("Another paragraph."));
    assert_eq!(modified(&image), stamp);

    let fresh = source.replace("say paper_serial", "say: paper_serial + 1");
    p.write("main.yu", &fresh);
    assert_eq!(save("code.tex", "new").0, b"code.tex\n[new]\n44\n");
    assert_ne!(modified(&image), stamp);
}

#[cfg(feature = "pdf")]
#[test]
fn local_print_edits_check_the_whole_plan_and_preserve_the_new_sites() {
    let source = r#"use std::mark::format::*
use std::mark::typeset::*
use std::mark::ams::article::*
amsart(manuscript::get())

...

\title: Intro to intervals

# A map

The equation is $x=1$.
"#;
    let p = Project::new(source);
    let render = |entry: &str, reuse| {
        p.write("main.yu", entry);
        let target = p.root.path().join("now.tex");
        if target.exists() {
            fs::remove_file(&target).unwrap();
        }
        let out = p.run(&["main.yu", "-o", "now.tex"], reuse);
        assert!(out.status.success(), "{out:?}");
        (out.stdout, out.stderr, fs::read_to_string(&target).unwrap())
    };
    let initial = render(source, true);
    let image = p.mark();
    let stamp = modified(&image);
    let next = source
        .replace("Intro to intervals", "Notes")
        .replace("x=1", "w=234");
    let revised = render(&next, true);
    assert_ne!(revised, initial);
    assert_eq!(revised, render(&next, false));
    assert_eq!(modified(&image), stamp);

    // A changed prefix must not inherit the original program.
    let added = next.replace("amsart(manuscript", "say 91\namsart(manuscript");
    let changed = render(&added, true);
    assert_eq!(changed.0, b"91\n");
    assert_eq!(changed, render(&added, false));
    assert_ne!(modified(&image), stamp);
}

#[cfg(feature = "pdf")]
#[test]
fn printing_new_headings_and_display_math_reuses_only_literal_inputs() {
    let initial = r#"use std::mark::format::*
use std::mark::typeset::*
use std::mark::ams::article::*
amsart(manuscript::get())

...

\title: A map

# Introduction

First paragraph.

Last paragraph.
"#;
    let p = Project::new(initial);
    let render = |src: &str, cache| {
        p.write("main.yu", src);
        let target = p.root.path().join("paper.tex");
        if target.exists() {
            fs::remove_file(&target).unwrap();
        }
        let out = p.run(&["main.yu", "-o", "paper.tex"], cache);
        assert!(out.status.success(), "{out:?}");
        (out, fs::read_to_string(target).unwrap())
    };
    let before = render(initial, true);
    let image = p.mark();
    let stamp = modified(&image);
    let entry = initial.replace(
        "First paragraph.",
        "# Methods\n\n$$ x^2+y^2 $$\n\nFirst paragraph.\n\n# Results",
    );
    let new = render(&entry, true);
    assert_ne!(before, new);
    assert_eq!(new, render(&entry, false));
    assert!(new.1.contains(r"\section{Methods}"));
    assert!(new.1.contains(r"\section{Results}"));
    let deeper = entry.replace("# Methods", "##:probes Measurements");
    let named = render(&deeper, true);
    assert_ne!(new, named);
    assert_eq!(named, render(&deeper, false));
    assert!(named.1.contains(r"\subsection{Measurements}"));
    assert_eq!(modified(&image), stamp);
    // A non-literal expression in the display must be checked at the new site.
    let invalid = entry.replace("x^2+y^2", r"\missing_command()");
    p.write("main.yu", &invalid);
    let out = p.compare(&["main.yu", "-o", "paper.tex"]);
    assert!(!out.status.success(), "{out:?}");
    assert_eq!(modified(&image), stamp);
    assert_eq!(before, render(initial, true));
}

// Use the second stage's real compiler bytes, without an existing .yuc.
#[cfg(feature = "pdf")]
#[test]
#[ignore = "needs the second stage of scripts/release/build-checked.sh"]
fn precompiled_articles_rebind_the_first_document_and_decline_custom_code() {
    let p = Project::new("");
    let render = |src: &str, cache| {
        p.write("main.yu", src);
        let target = p.root.path().join("output.tex");
        if target.exists() {
            fs::remove_file(&target).unwrap();
        }
        let out = p.run(&["main.yu", "-o", "output.tex"], cache);
        assert!(out.status.success(), "{out:?}");
        (out, fs::read_to_string(target).unwrap())
    };
    for format in ["ams", "article"] {
        let prefix = format!(
            "use std::mark::format::*\nuse std::mark::typeset::*\nuse std::mark::{format}::*\n\
             write_article manuscript::get()\n\n...\n\n"
        );
        for body in [
            "Two.\n\nDifferent.\n\nParagraphs.",
            "# Results\n\nNew paragraph.\n\n$$ x^2+y^2 $$\n\n## Details\n\nFinal.",
            "\\title: The new title\n\\author: Alice\n\\abstract: New summary.\n\n# Results\n\nFinal.",
        ] {
            let text = format!("{prefix}{body}\n");
            let first = render(&text, true);
            assert!(p.files().is_empty(), "compiled from scratch: {text}");
            assert_eq!(first, render(&text, false));
        }
        // The header moves the manuscript. The new title, text, math and
        // heading sites must all come from this file.
        let spaced = prefix.replace("\nwrite_article", "\n\nwrite_article");
        let body =
            "\\title: Moved\n\\author: Bob\n\\abstract: Changed.\n\n# Next\n\n$$ x+2 $$\n\nEnd.\n";
        for text in [
            format!("{spaced}{body}"),
            format!("{prefix}{body}").replace('\n', "\r\n"),
        ] {
            let first = render(&text, true);
            assert!(p.files().is_empty(), "unexpected private image: {text}");
            assert_eq!(first, render(&text, false));
        }
        for header in [&prefix, &spaced] {
            p.write(
                "main.yu",
                &format!("{header}# Results\n\n$$ \\missing_command() $$\n"),
            );
            let bad = p.compare(&["main.yu", "-o", "output.tex"]);
            assert!(!bad.status.success());
            assert!(p.files().is_empty());
        }
    }

    // Ensure this cache is writable, and a prefix with an extra effect
    // still executes in full instead of picking a built-in writer.
    let custom = "use std::mark::format::*\nuse std::mark::typeset::*\nuse std::mark::ams::*\n\
                  say 42\nwrite_article manuscript::get()\n\n...\n\nOne.\n\nTwo.\n";
    let result = render(custom, true);
    assert_eq!(result.0.stdout, b"42\n");
    assert_eq!(result, render(custom, false));
    p.mark();
}

#[cfg(feature = "pdf")]
#[test]
#[ignore = "needs the second stage of scripts/release/build-checked.sh"]
fn precompiled_articles_check_the_full_header_and_fall_back_for_other_bodies() {
    let header = "use std::mark::format::*\nuse std::mark::typeset::*\nuse std::mark::ams::*\n\
                  \nwrite_article manuscript::get()\n\n...\n\n";
    let args = ["main.yu", "-o", "paper.tex"];
    // The same words in the prefilter must still pass tree equality.
    for source in [
        format!(
            "{}First.\n\nSecond.\n",
            header.replace("write_article ", "write_article  ")
        ),
        format!("{header}First.\n\nHere is $x+2$.\n"),
    ] {
        let p = Project::new(&source);
        let target = p.root.path().join("paper.tex");
        let plain = p.run(&args, false);
        assert!(plain.status.success(), "{plain:?}");
        let expected = fs::read(&target).unwrap();
        fs::remove_file(&target).unwrap();
        assert_eq!(plain, p.run(&args, true));
        assert_eq!(expected, fs::read(&target).unwrap());
        let image = p.mark();
        let stamp = modified(&image);
        fs::remove_file(&target).unwrap();
        assert_eq!(plain, p.run(&args, true));
        assert_eq!(expected, fs::read(&target).unwrap());
        assert_eq!(modified(&image), stamp);
    }

    let p = Project::new(&format!("{header}First.\n\n\\embed mod chapter\n"));
    let bad = p.compare(&args);
    assert!(!bad.status.success());
    assert!(p.files().is_empty());

    // The same entry can now link a child. Discard the entry-only
    // draft and re-read the child's columns on every revision.
    let target = p.root.path().join("paper.tex");
    for line in ["Initial chapter.", "Revised chapter."] {
        p.write(
            "chapter.yu",
            &format!("emit manuscript::get()\n\n...\n\n{line}\n"),
        );
        let plain = p.run(&args, false);
        assert!(plain.status.success(), "{plain:?}");
        let expected = fs::read_to_string(&target).unwrap();
        assert!(expected.contains(line));
        fs::remove_file(&target).unwrap();
        assert_eq!(plain, p.run(&args, true));
        assert_eq!(expected, fs::read_to_string(&target).unwrap());
        p.mark();
    }
}

#[test]
fn literal_rows_keep_their_cursor_and_constants_in_the_saved_program() {
    let p = Project::new(
        r#"mod seed:
    pub n = 0
my test () =
    my $n = seed::n
    for (i,x) in [(1,1099511627776),(0-1,4),(2,10)]:
        if i < 0: next
        &n += i*x
    say: $n
test()"#,
    );
    let run = || p.compare(&["main.yu"]);
    assert_eq!(run().stdout, b"1099511627796\n");
    let image = p.mark();
    let time = modified(&image);
    assert_eq!(run().stdout, b"1099511627796\n");
    assert_eq!(modified(&image), time);
}

#[test]
fn a_split_image_requires_both_checks_and_matches_even_the_unused_text() {
    let p = Project::new("my id x = x\nsay: id 41\nour spare x = id x\n");
    let run = || p.compare(&["main.yu"]);
    assert_eq!(run().stdout, b"41\n");
    let image = p.mark();
    let time = modified(&image);
    assert_eq!(run().stdout, b"41\n");
    assert_eq!(modified(&image), time);
    p.write(
        "main.yu",
        "my id x = x\nsay: id 41\nour spare x = id (1 2)\n",
    );
    for _ in 0..2 {
        let result = run();
        assert_eq!(result.stdout, b"41\n");
        assert!(!result.status.success());
        assert!(String::from_utf8_lossy(&result.stderr).contains("InconsistentTypes"));
        assert_eq!(modified(&image), time);
    }
}

#[test]
fn an_unused_method_cannot_authorize_a_cached_run_before_its_body_passes() {
    let source = |body: &str| {
        format!(
            "struct cell {{v:int}} with:
    our c.read = c.v
    our c.unused = {body}
say: (cell {{v:41}}).read\n"
        )
    };
    let p = Project::new(&source("c.v+1"));
    let run = || p.compare(&["main.yu"]);
    assert_eq!(run().stdout, b"41\n");
    let image = p.mark();
    let time = modified(&image);
    assert_eq!(run().stdout, b"41\n");
    assert_eq!(modified(&image), time);
    p.write("main.yu", &source("1 2"));
    for _ in 0..2 {
        let out = run();
        assert_eq!(out.stdout, b"41\n");
        assert!(!out.status.success());
        assert!(String::from_utf8_lossy(&out.stderr).contains("InconsistentTypes"));
        assert_eq!(modified(&image), time);
    }
}
