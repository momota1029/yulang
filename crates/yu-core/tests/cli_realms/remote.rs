use super::*;
use serde_json::Value;
use sha2::{Digest, Sha256};

const PACK: &[&str] = &["realm", "pack", "theme", "--out", "public/theme"];

fn theme(p: &Project, version: &str) {
    p.write(
        "theme/realm.toml",
        &format!("[realm]\nname=\"theme\"\nversion=\"{version}\"\n"),
    );
    p.write("theme/tools/colors.yu", "pub palette = \"色\"\n");
    p.write("theme/colors.yu", "pub use realm/tools/colors::palette\n");
}

#[test]
fn pack_appends_utf8_releases_and_never_replaces_a_version() {
    let p = Project::new();
    theme(&p, "1.9.12");
    p.write("theme/password.txt", "not part of the public release");
    for hidden in [
        ".git/cache.yu",
        "target/build.yu",
        ".yulang/versions/past.yu",
    ] {
        p.write(&format!("theme/{hidden}"), "not part of the public release");
    }
    p.ok(PACK);
    let read = |name: &str| {
        fs::read_to_string(p.root().join(format!("public/theme/{name}.json"))).unwrap()
    };
    let old = read("1.9.12");
    let list = read("yulang");
    assert!(old.contains("色") && !old.contains("not part"));
    let doc: Value = serde_json::from_str(&old).unwrap();
    assert_eq!(doc["format"], 2);
    for member in doc["files"].as_array().unwrap() {
        let source = member["path"].as_str().unwrap().ends_with(".yu");
        assert_eq!(member.get("syntax").is_some(), source);
        if source {
            assert!(!member["syntax"].as_str().unwrap().is_empty());
        }
    }
    assert_eq!(doc["version"], "1.9.12");
    let paths: Vec<_> = doc["files"]
        .as_array()
        .unwrap()
        .iter()
        .map(|f| f["path"].as_str().unwrap())
        .collect();
    assert_eq!(paths, ["colors.yu", "realm.toml", "tools/colors.yu"]);
    p.write("theme/colors.yu", "pub palette = 33\n");
    p.fails(PACK, "already exists");
    assert_eq!(list, read("yulang"));
    theme(&p, "1.9.13");
    p.ok(PACK);
    let list: Value = serde_json::from_str(&read("yulang")).unwrap();
    assert_eq!(list["format"], 1);
    let versions = list["versions"].as_array().unwrap();
    assert_eq!(versions.len(), 2);
    for (release, v) in versions.iter().zip(["1.9.12", "1.9.13"]) {
        assert_eq!(release["version"], v);
        assert_eq!(release["sha256"], format!("{:x}", Sha256::digest(read(v))));
    }
    assert_eq!(old, read("1.9.12"));
    assert!(!p.root().join("lib").exists());
    assert!(!p.root().join("yulang.lock").exists());
}

#[test]
fn invalid_remote_versions_identify_the_provider_before_any_download() {
    let p = Project::new();
    p.write(
        "paper.yu",
        "use packages.example.org/nested/theme/colors::palette v1.01\nsay palette\n",
    );
    p.fails(
        &["check", "paper.yu"],
        "packages.example.org/nested/theme: invalid remote realm version",
    );
    assert!(!p.root().join("lib").exists());
    assert!(!p.root().join("yulang.lock").exists());
}

#[test]
fn a_broken_index_or_invalid_source_cannot_be_published() {
    let p = Project::new();
    theme(&p, "1.0.0");
    let index = "public/theme/yulang.json";
    p.write(index, r#"{"format":99,"versions":[]}"#);
    p.fails(PACK, "unsupported");
    assert!(!p.root().join("public/theme/1.0.0.json").exists());
    fs::write(p.root().join("theme/bad.yu"), [0xff]).unwrap();
    p.fails(PACK, "UTF-8");
    assert_eq!(
        fs::read_to_string(p.root().join(index)).unwrap(),
        r#"{"format":99,"versions":[]}"#
    );
}

#[test]
fn inline_and_virtual_inputs_report_the_remote_without_loading_it() {
    use yu_core::effect::nominal::syntax::Prelude;
    let p = Project::new();
    let src = "use packages.example.org/team/theme/colors::palette v1.9\nsay palette\n";
    let msg = "remote library packages.example.org/team/theme needs a file on disk";
    p.fails(&["run", "-e", src], msg);
    let lib = Prelude::standard().unwrap();
    let path = p.root().join("paper.yu");
    let sources = std::collections::HashMap::new();
    let closed = lib.analyze(&path, src.into(), Some(&sources));
    assert!(
        closed.files[0]
            .problems
            .iter()
            .any(|p| p.message.contains(msg))
    );
    assert_eq!(closed.files.len(), 1);
    assert!(!p.root().join("lib").exists());
    assert!(!p.root().join("yulang.lock").exists());
}

#[test]
fn file_checks_and_offline_runs_do_not_fetch_or_use_lexical_lookalikes() {
    let p = Project::new();
    p.write(
        "paper.yu",
        "use 127.0.0.1:8443/nested/theme/colors::palette v1.9\nsay palette\n",
    );
    for (mode, hint) in [
        ("check", "yuami fetch"),
        ("test", "yuami fetch"),
        ("wav", "yuami fetch"),
        #[cfg(feature = "playback")]
        ("play", "yuami fetch"),
        ("run", "YUAMI_PRIVATE_HOSTS"),
    ] {
        let out = p
            .command()
            .args([mode, "paper.yu"])
            .env_remove("YULANG_OFFLINE")
            .env_remove("YULANG_PRIVATE_HOSTS")
            .output()
            .unwrap();
        assert!(
            !out.status.success()
                && out.stdout.is_empty()
                && String::from_utf8_lossy(&out.stderr).contains(hint),
            "{mode}: {out:?}"
        );
    }
    assert!(!p.root().join("paper.wav").exists());
    let offline = p
        .command()
        .args(["run", "paper.yu"])
        .env("YUAMI_OFFLINE", "1")
        .env("YULANG_OFFLINE", "0")
        .output()
        .unwrap();
    assert!(!offline.status.success());
    assert!(String::from_utf8_lossy(&offline.stderr).contains("yuami fetch"));
    for args in [
        &["run", "paper.yu"][..],
        &["lock", "paper.yu"],
        &["fetch", "paper.yu"],
        &["lock", "--update", "paper.yu"],
    ] {
        let out = p
            .command()
            .args(args)
            .env("YULANG_OFFLINE", "1")
            .output()
            .unwrap();
        assert!(
            !out.status.success() && String::from_utf8_lossy(&out.stderr).contains("yuami fetch"),
            "{out:?}"
        );
    }
    assert!(!p.root().join("lib").exists());
    assert!(!p.root().join("yulang.lock").exists());
}

#[test]
fn fetch_is_a_check_and_does_not_publish_a_lock_or_execute_initializers() {
    let p = Project::new();
    p.install("theme", "1.9.12", "pub palette=12\n");
    p.write("paper.yu", &format!("{PAPER}say: 1 / 0\n"));
    assert_eq!(p.ok(&["fetch", "paper.yu"]), "");
    assert!(!p.root().join("yulang.lock").exists());
    p.ok(&["lock", "paper.yu"]);
    let saved = p.lock();
    p.install("theme", "1.9.13", "pub palette=13\n");
    assert_eq!(p.ok(&["fetch", "paper.yu"]), "");
    assert_eq!(p.lock(), saved);
    p.fails(&["fetch", "--update", "paper.yu"], "usage:");
}

#[test]
fn packed_syntax_is_optional_and_does_not_validate_unreachable_files() {
    let p = Project::new();
    theme(&p, "1.0.0");
    p.write("theme/bad.yu", "pub broken = (\n");
    p.write("theme/large.yu", &" ".repeat(256 * 1024 + 1));
    p.ok(PACK);
    let data = fs::read(p.root().join("public/theme/1.0.0.json")).unwrap();
    let doc: Value = serde_json::from_slice(&data).unwrap();
    for file in doc["files"].as_array().unwrap() {
        match file["path"].as_str().unwrap() {
            "bad.yu" | "large.yu" => assert!(file.get("syntax").is_none()),
            "tools/colors.yu" => assert!(file["syntax"].is_string()),
            _ => {}
        }
    }
}
