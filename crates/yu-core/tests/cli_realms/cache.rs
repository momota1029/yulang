use super::*;

#[test]
fn an_existing_image_cannot_bypass_version_or_snapshot_selection() {
    let p = Project::new();
    p.install("theme", "1.9.2", "pub palette = 2\n");
    p.write("paper.yu", PAPER);
    let run = || {
        p.command()
            .env_remove("YULANG_CACHE")
            .args(["run", "paper.yu"])
            .output()
            .unwrap()
    };
    for _ in 0..2 {
        assert_eq!(run().stdout, b"2\n");
    }
    p.install("theme", "1.9.12", "pub palette = 12\n");
    assert_eq!(run().stdout, b"12\n");
    p.ok(&["lock", "paper.yu"]);
    p.install("theme", "1.9.13", "pub palette = 13\n");
    assert_eq!(run().stdout, b"12\n");
    p.ok(&["lock", "--update", "paper.yu"]);
    assert_eq!(run().stdout, b"13\n");
    p.write(
        "lib/realms/local/theme/1.9.13/colors.yu",
        "pub palette = 99\n",
    );
    let result = run();
    assert!(!result.status.success() && result.stdout.is_empty());
    assert!(String::from_utf8_lossy(&result.stderr).contains("hash mismatch"));
}

#[test]
fn a_warm_image_replays_nested_files_aliases_and_transitive_requests() {
    use std::time::{Duration, SystemTime};
    let p = Project::new();
    p.install("ink", "2.0.1", "pub blue=42\n");
    p.write(
        "build/theme/shared.yu",
        "use local/ink/colors::blue v2\npub number=blue\n",
    );
    p.write(
        "build/theme/private.yu",
        "use realm/shared::number\nour base=number\n",
    );
    p.install(
        "theme",
        "1.9.12",
        "mod private;\npub palette=private::base\n",
    );
    p.write("paper.yu","use local/theme/colors::palette as a v1\nuse local/theme/colors::palette as b v1.9\nsay (a,b)\n");
    let run = |lock| {
        let mut c = p.command();
        c.env_remove("YULANG_CACHE").arg("run");
        if lock {
            c.arg("--lock");
        }
        c.arg("paper.yu").output().unwrap()
    };
    let cold = run(false);
    assert!(cold.status.success(), "{cold:?}");
    assert_eq!(cold.stdout, b"(42, 42)\n");
    assert!(!p.root().join("yulang.lock").exists());
    let image = p.image();
    let marker = SystemTime::UNIX_EPOCH + Duration::from_secs(1_000_000_000);
    fs::File::options()
        .write(true)
        .open(&image)
        .unwrap()
        .set_modified(marker)
        .unwrap();
    let warm = run(true);
    assert_eq!(warm, cold);
    assert_eq!(image.metadata().unwrap().modified().unwrap(), marker);
    let locked = p.lock();
    let book: serde_json::Value = serde_json::from_str(&locked).unwrap();
    let entry = book["entries"]["paper.yu"].as_object().unwrap();
    assert_eq!(entry.len(), 3);
    for key in ["local/theme v1", "local/theme v1.9", "local/ink v2"] {
        assert!(entry.contains_key(key), "{locked}");
    }
    p.install("ink", "2.0.2", "pub blue=99\n");
    assert_eq!(run(false), cold);
    assert_eq!(image.metadata().unwrap().modified().unwrap(), marker);
    p.ok(&["lock", "--update", "paper.yu"]);
    assert_eq!(run(false).stdout, b"(99, 99)\n");
    assert_ne!(image.metadata().unwrap().modified().unwrap(), marker);
    p.write("lib/realms/local/ink/2.0.2/unused.yu", "pub value=10\n");
    let err = run(false);
    assert!(
        !err.status.success()
            && err.stdout.is_empty()
            && String::from_utf8_lossy(&err.stderr).contains("hash mismatch"),
        "{err:?}"
    );
}

#[test]
fn a_failed_cache_lookup_does_not_leave_obsolete_requests_in_the_plan() {
    let p = Project::new();
    p.install("theme", "1.9.2", "pub palette=1\n");
    p.install("ink", "2.0.1", "pub blue=2\n");
    p.write("paper.yu", "mod data;\nsay data::value\n");
    p.write(
        "data.yu",
        "use local/theme/colors::palette v1.9\npub value=palette\n",
    );
    let run = || {
        p.command()
            .env_remove("YULANG_CACHE")
            .args(["run", "--lock", "paper.yu"])
            .output()
            .unwrap()
    };
    assert_eq!(run().stdout, b"1\n");
    let _ = p.image();
    p.write("data.yu", "use local/ink/colors::blue v2\npub value=blue\n");
    assert_eq!(run().stdout, b"2\n");
    let saved = p.lock();
    assert!(
        saved.contains("local/ink") && !saved.contains("local/theme"),
        "{saved}"
    );
}
