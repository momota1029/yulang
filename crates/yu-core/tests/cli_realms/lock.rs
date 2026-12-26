use super::*;

#[test]
fn pins_are_per_entry_and_include_indirect_requests() {
    let p = Project::new();
    p.install("ink", "2.0.4", "pub blue = 104\n");
    p.install("theme", "1.9.12", THEME);
    p.write("paper.yu", &PAPER.replace("v1.9", "v1.9.12"));
    p.write("trial.yu", PAPER);
    assert_eq!(p.ok(&["lock", "paper.yu"]), "");
    let before = p.lock();
    assert!(before.contains("2.0.4") && before.contains("1.9.12"));
    p.install("ink", "2.0.5", "pub blue = 105\n");
    p.install("ink", "3.0.0", "pub blue = 300\n");
    p.install("theme", "1.9.13", "pub palette = 13\n");
    assert_eq!(p.ok(&["run", "paper.yu"]), "104\n");
    assert_eq!(p.ok(&["run", "trial.yu"]), "13\n");
    assert_eq!(p.ok(&["lock", "paper.yu"]), "");
    assert_eq!(p.lock(), before);
    assert_eq!(p.ok(&["run", "--lock", "trial.yu"]), "13\n");
    let both = p.lock();
    p.write(
        "paper.yu",
        &format!("{}say undefined_name\n", PAPER.replace("v1.9", "v1.9.12")),
    );
    p.fails(&["lock", "--update", "paper.yu"], "undefined_name");
    assert_eq!(p.lock(), both);
    p.write("paper.yu", &PAPER.replace("v1.9", "v1.9.12"));
    assert_eq!(p.ok(&["lock", "--update", "paper.yu"]), "");
    assert_eq!(p.ok(&["run", "paper.yu"]), "105\n");
    assert_eq!(p.ok(&["run", "trial.yu"]), "13\n");
    assert!(!p.lock().contains("2.0.4"));
    let after = p.lock();
    p.write("lib/realms/local/theme/1.9.12/extra.yu", "pub x = 0\n");
    p.install("ink", "2.0.6", "pub blue = 106\n");
    p.fails(&["lock", "--update", "paper.yu"], "hash mismatch");
    assert_eq!(p.lock(), after);
}

#[test]
fn an_unavailable_pin_never_falls_back_or_downgrades() {
    let p = Project::new();
    p.install("theme", "1.9.12", "pub palette = 12\n");
    p.write("paper.yu", PAPER);
    p.ok(&["lock", "paper.yu"]);
    let before = p.lock();
    fs::remove_dir_all(p.root().join("lib/realms/local/theme/1.9.12")).unwrap();
    p.fails(&["run", "paper.yu"], "theme 1.9.12");
    p.install("theme", "1.9.11", "pub palette = 11\n");
    p.fails(&["run", "paper.yu"], "theme 1.9.12");
    p.fails(&["lock", "--update", "paper.yu"], "downgrade");
    assert_eq!(p.lock(), before);
    p.write("paper.yu", &PAPER.replace("v1.9", "v1.9.11"));
    p.ok(&["check", "paper.yu"]);
    assert_eq!(p.lock(), before);
    assert_eq!(p.ok(&["run", "paper.yu"]), "11\n");
    assert!(p.lock().contains("1.9.11"));
}

#[test]
fn only_success_publishes_and_empty_records_remain_opted_in() {
    let p = Project::new();
    p.install("theme", "1.9.2", "pub palette = 2\n");
    p.install("ink", "2.0.5", "pub blue = 5\n");
    p.write("paper.yu", "say: 1 / 0\n");
    p.fails(&["run", "--lock", "paper.yu"], "division by zero");
    assert!(!p.root().join("yulang.lock").exists());
    p.write("paper.yu", PAPER);
    assert_eq!(p.ok(&["run", "--lock", "paper.yu"]), "2\n");
    let original = p.lock();
    p.write("paper.yu", "use local/ink/colors::blue v2\nsay: blue / 0\n");
    p.fails(&["run", "paper.yu"], "division by zero");
    assert_eq!(p.lock(), original);
    p.write("paper.yu", "say 42\n");
    fs::remove_dir_all(p.root().join("lib/realms/local/theme")).unwrap();
    assert_eq!(p.ok(&["run", "paper.yu"]), "42\n");
    let empty = p.lock();
    assert!(empty.contains("paper.yu") && !empty.contains("theme"));
    p.write("paper.yu", "use local/ink/colors::blue v2\nsay blue\n");
    assert_eq!(p.ok(&["run", "paper.yu"]), "5\n");
    assert!(p.lock().contains("2.0.5"));
    p.write("trial.yu", "say 9\n");
    assert_eq!(p.ok(&["run", "trial.yu"]), "9\n");
    assert!(!p.lock().contains("trial.yu"));
}

#[test]
fn runs_in_one_project_merge_independent_records() {
    let p = Project::new();
    p.write("realm.toml", "[realm]\nname = \"reports\"\n");
    p.install("theme", "1.9.12", "pub palette = 12\n");
    p.write("shared.yu", "pub use local/theme/colors::palette v1.9\n");
    let names = (0..5)
        .map(|i| format!("docs/{i}/paper.yu"))
        .collect::<Vec<_>>();
    let children = names
        .iter()
        .map(|name| {
            p.write(name, "use realm/shared::palette\nsay palette\n");
            p.command().args(["lock", name]).spawn().unwrap()
        })
        .collect::<Vec<_>>();
    for mut child in children {
        assert!(child.wait().unwrap().success());
    }
    let before = p.lock();
    for name in &names {
        assert!(before.contains(name), "{before}");
    }
    p.install("theme", "1.9.13", "pub palette = 13\n");
    p.ok(&["lock", "--update", &names[1]]);
    for (i, name) in names.iter().enumerate() {
        assert_eq!(p.ok(&["run", name]), if i == 1 { "13\n" } else { "12\n" });
    }
}

#[test]
fn a_competing_change_after_start_is_preserved_without_repeating_output() {
    let p = Project::new();
    p.install("theme", "1.9.2", "pub palette = 2\n");
    p.write("paper.yu", PAPER);
    p.ok(&["lock", "paper.yu"]);
    let competing = p.lock();
    fs::rename(p.root().join("yulang.lock"), p.root().join("other.lock")).unwrap();
    p.install("theme", "1.9.12", "pub palette = 12\n");
    // Replace the lock after the CLI has selected 1.9.12, as a concurrent
    // invocation on the same script could do. No timing or sleep required.
    p.write(
        "paper.yu",
        &format!(
            "{PAPER}{}",
            r#"my path s = std::text::path::of_bytes (std::text::str::to_bytes s)
my next_lock = std::io::file::read_text (path "other.lock")
my _ = std::io::file::write_text (path "yulang.lock") next_lock
"#
        ),
    );
    let out = p.call(&["run", "--lock", "paper.yu"]);
    let err = String::from_utf8_lossy(&out.stderr);
    assert_eq!(out.stdout, b"12\n", "{out:?}");
    assert!(
        !out.status.success()
            && err.contains("program completed successfully")
            && err.contains("saving")
            && err.contains("failed")
            && err.contains("changed during resolution"),
        "{out:?}"
    );
    assert_eq!(p.lock(), competing);
}

#[test]
fn a_locked_path_cannot_silently_switch_to_another_realm_prefix() {
    let p = Project::new();
    p.install("group/theme", "1.9.12", "pub palette = 12\n");
    p.write("paper.yu", &PAPER.replace("theme", "group/theme"));
    p.ok(&["lock", "paper.yu"]);
    let before = p.lock();
    p.write("build/group/theme/colors.yu", "pub palette = 99\n");
    p.install("group", "1.9.13", "pub palette = 13\n");
    fs::remove_dir_all(p.root().join("lib/realms/local/group/theme")).unwrap();
    p.fails(&["run", "paper.yu"], "group/theme 1.9.12");
    assert_eq!(p.lock(), before);
}

#[test]
fn a_locking_run_checks_unused_declarations_before_output() {
    let p = Project::new();
    let late = "say 41\nmy bad(x:int):int = x + false\n";
    p.write("main.yu", late);
    p.fails(&["run", "--lock", "main.yu"], "type mismatch");
    assert!(!p.root().join("yulang.lock").exists());
    p.write("main.yu", "say 0\n");
    p.ok(&["lock", "main.yu"]);
    let before = p.lock();
    p.write("main.yu", late);
    p.fails(&["run", "main.yu"], "type mismatch");
    assert_eq!(p.lock(), before);
}

#[test]
fn identical_requests_share_a_band_and_the_longer_name_cannot_take_a_pin() {
    let p = Project::new();
    p.write(
        "src/realm.toml",
        "[realm]\nname=\"group\"\nversion=\"1.9.12\"\n",
    );
    p.write("src/theme/colors.yu", "say \"loaded\"\npub palette=42\n");
    p.ok(&["realm", "install", "src"]);
    p.write("paper.yu","use local/group/theme/colors::palette as first v1\nuse local/group/theme/colors::palette as second v1.9\nsay (first,second)\n");
    assert_eq!(p.ok(&["run", "--lock", "paper.yu"]), "loaded\n(42, 42)\n");
    let before = p.lock();
    p.install("group/theme", "1.9.13", "pub palette=13\n");
    assert_eq!(p.ok(&["run", "paper.yu"]), "loaded\n(42, 42)\n");
    assert_eq!(p.lock(), before);
    p.write("trial.yu", &PAPER.replace("theme", "group/theme"));
    assert_eq!(p.ok(&["run", "trial.yu"]), "13\n");
}

#[test]
fn reinstalling_a_different_valid_snapshot_at_the_same_version_cannot_repin_it() {
    let p = Project::new();
    p.install("theme", "1.9.12", "say 5\npub palette=12\n");
    p.write("paper.yu", PAPER);
    p.ok(&["lock", "paper.yu"]);
    let saved = p.lock();
    // Simulate replacing the whole registry, including its metadata.
    fs::rename(p.root().join("lib"), p.root().join("old-lib")).unwrap();
    fs::rename(p.root().join("build"), p.root().join("old-build")).unwrap();
    p.install("theme", "1.9.12", "say 7\npub palette=99\n");
    for spelling in ["v1.9", "v1.9.12", "v1"] {
        p.write("paper.yu", &PAPER.replace("v1.9", spelling));
        p.fails(&["run", "paper.yu"], "hash mismatch");
        p.fails(&["lock", "--update", "paper.yu"], "hash mismatch");
        assert_eq!(p.lock(), saved);
    }
}

#[test]
fn checking_and_running_tests_resolve_read_only_for_the_same_entry() {
    let p = Project::new();
    p.install("theme", "1.9.12", "pub palette=12\n");
    p.write("paper.yu", PAPER);
    p.ok(&["lock", "paper.yu"]);
    let saved = p.lock();
    p.install("theme", "1.9.13", "pub palette = \"red\"\n");
    p.write("paper.yu","use local/theme/colors::palette v1.9\npub code:int = palette\nmod test colors:\n    my selected = assert (palette == 12)\n");
    p.ok(&["check", "paper.yu"]);
    p.ok(&["check", "--types", "paper.yu"]);
    assert_eq!(
        p.ok(&["test", "paper.yu"]),
        "test result: 1 passed; 0 failed\n"
    );
    p.write("paper.yu","use local/theme/colors::palette v1.9.13\nmod test colors:\n    my selected = assert (palette == \"red\")\n");
    assert_eq!(
        p.ok(&["test", "paper.yu"]),
        "test result: 1 passed; 0 failed\n"
    );
    assert_eq!(p.lock(), saved);
}

#[cfg(feature = "cps-experiment")]
#[test]
fn the_experimental_runner_records_only_successful_selections() {
    let p = Project::new();
    p.install("theme", "1.9.12", "pub palette=12\n");
    p.write("paper.yu", "say 12\n");
    assert_eq!(
        p.ok(&["run", "--experimental-cps", "--lock", "paper.yu"]),
        "12\n"
    );
    let empty = p.lock();
    // The strict compiler deliberately excludes linked modules. A checked
    // import alone must not commit the pending dependency.
    p.write("paper.yu", PAPER);
    p.fails(
        &["run", "--experimental-cps", "paper.yu"],
        "outside the experimental CPS subset",
    );
    assert_eq!(p.lock(), empty);
    assert_eq!(p.ok(&["run", "paper.yu"]), "12\n");
    let saved = p.lock();
    assert_ne!(saved, empty);
    p.install("theme", "1.9.13", "pub palette=13\n");
    assert_eq!(p.ok(&["run", "paper.yu"]), "12\n");
    // Removing the import would erase the pin, but only on success.
    p.write("paper.yu", "say: 12 / 0\n");
    p.fails(
        &["run", "--experimental-cps", "paper.yu"],
        "division by zero",
    );
    assert_eq!(p.lock(), saved);
    p.write("paper.yu", "say 12\n");
    assert_eq!(p.ok(&["run", "--experimental-cps", "paper.yu"]), "12\n");
    assert_eq!(p.lock(), empty);
}

#[test]
fn interrupting_after_the_first_output_keeps_the_previous_record() {
    use std::{
        io::{BufRead, BufReader},
        process::Stdio,
        sync::mpsc,
        time::Duration,
    };
    let p = Project::new();
    p.install("theme", "1.9.12", "pub palette = 12\n");
    p.write("paper.yu", PAPER);
    p.ok(&["lock", "paper.yu"]);
    let before = p.lock();
    p.install("theme", "1.9.13", "pub palette = 13\n");
    // Stop reading after one line. A bounded output pipe prevents the
    // script from finishing successfully before the parent interrupts it.
    p.write(
        "paper.yu",
        "use local/theme/colors::palette v1.9.13\nsay palette\nfor i in 0..<1000000:\n    say i\n",
    );
    let mut child = p
        .command()
        .args(["run", "paper.yu"])
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    let mut output = BufReader::new(child.stdout.take().unwrap());
    let (send, recv) = mpsc::channel();
    let reader = std::thread::spawn(move || {
        let mut line = String::new();
        output.read_line(&mut line).unwrap();
        let _ = send.send((line, output));
    });
    let first = recv.recv_timeout(Duration::from_secs(20));
    let _ = child.kill();
    let status = child.wait().unwrap();
    reader.join().unwrap();
    assert_eq!(first.unwrap().0, "13\n");
    assert!(!status.success());
    assert_eq!(p.lock(), before);
}
