use super::{Access, Error, Library, Server, check};
use std::{fs, process::Command};

fn git(s: &Server, args: &[&str]) -> String {
    let repo = s.root.join("git");
    let out = Command::new("git")
        .current_dir(&repo)
        .env_remove("GIT_DIR")
        .env_remove("GIT_WORK_TREE")
        .env_remove("GIT_INDEX_FILE")
        .env("GIT_CONFIG_NOSYSTEM", "1")
        .env("GIT_CONFIG_GLOBAL", repo.join("no-config"))
        .args(["-c", "user.name=Test", "-c", "user.email=test@example.org"])
        .args(args)
        .output()
        .unwrap();
    assert!(out.status.success(), "{out:?}");
    String::from_utf8(out.stdout).unwrap()
}

fn publish(s: &Server, tag: &str, n: i32) {
    let repo = s.root.join("git");
    fs::create_dir_all(&repo).unwrap();
    let git = |args: &[&str]| git(s, args);
    git(&["init", "--quiet", "--template=", "."]);
    fs::write(repo.join("realm.toml"), "[realm]\nname=\"theme\"\n").unwrap();
    fs::write(repo.join("colors.yu"), format!("pub palette={n}\n")).unwrap();
    git(&["add", "realm.toml", "colors.yu"]);
    git(&["commit", "-qm", "test"]);
    git(&["tag", "-a", "-m", "tag", tag]);
}

#[test]
fn only_404_selects_public_git_and_the_lock_preserves_its_commit() {
    let s = Server::new();
    publish(&s, "v1.9.12", 4);
    let repo = s.root.join("git");
    let git = |args: &[&str]| git(&s, args);
    let commit = git(&["rev-parse", "HEAD"]);
    let source = format!("use {}/git/colors::palette v1.9\nsay palette\n", s.host);
    assert_eq!(check(&s, &source, Access::Missing, true), "4\n");
    let saved = fs::read_to_string(s.dir.path().join("yulang.lock")).unwrap();
    assert!(saved.contains(commit.trim_end()) && saved.contains("\"method\": \"git\""));
    assert_eq!(
        s.take(),
        [
            "/git/yulang.json",
            "/git/info/refs?service=git-upload-pack",
            "/git/git-upload-pack"
        ]
    );
    assert_eq!(check(&s, &source, Access::Missing, false), "4\n");
    assert!(s.take().is_empty());
    s.evict();
    assert_eq!(check(&s, &source, Access::Missing, false), "4\n");
    assert_eq!(
        s.take(),
        [
            "/git/info/refs?service=git-upload-pack",
            "/git/git-upload-pack"
        ]
    );
    fs::write(repo.join("colors.yu"), "pub palette=5\n").unwrap();
    git(&["commit", "-qam", "different"]);
    git(&["tag", "-f", "v1.9.12"]);
    git(&["tag", "v1.9.13"]);
    let mut plan = s.plan(Access::Refresh);
    assert!(matches!(
        Library::default().remote(
            &mut plan,
            &format!("{}/git", s.host),
            "colors",
            Some("v1.9")
        ),
        Err(Error::Changed { .. })
    ));
    assert_eq!(s.take(), ["/git/info/refs?service=git-upload-pack"]);
    assert_eq!(
        fs::read_to_string(s.dir.path().join("yulang.lock")).unwrap(),
        saved
    );
}

const RESTORE: [&str; 2] = [
    "/git/info/refs?service=git-upload-pack",
    "/git/git-upload-pack",
];

#[test]
fn a_cold_restore_uses_the_pinned_commit_after_a_tag_move_or_deletion() {
    let s = Server::new();
    publish(&s, "v1.9.12", 4);
    let source = format!("use {}/git/colors::palette v1.9\nsay palette\n", s.host);
    assert_eq!(check(&s, &source, Access::Missing, true), "4\n");
    let path = s.dir.path().join("yulang.lock");
    let saved = fs::read(&path).unwrap();
    s.take();
    // The server still offers the old object through an unrelated branch.
    git(&s, &["branch", "retained"]);
    fs::write(s.root.join("git/colors.yu"), "pub palette=5\n").unwrap();
    git(&s, &["commit", "-qam", "new version"]);
    git(&s, &["tag", "1.9.13"]);
    git(&s, &["tag", "-f", "v1.9.12"]);
    let restore = || {
        s.evict();
        assert_eq!(check(&s, &source, Access::Missing, true), "4\n");
        assert_eq!(s.take(), RESTORE);
        assert_eq!(fs::read(&path).unwrap(), saved);
    };
    restore();
    // This pair would be ambiguous for a new resolution. It cannot
    // change the identity of an already pinned release.
    git(&s, &["tag", "1.9.12", "retained"]);
    restore();
    git(&s, &["tag", "-d", "v1.9.12", "1.9.12"]);
    restore();
}

#[test]
fn unavailable_commit_cannot_be_replaced_by_a_newer_release() {
    let s = Server::new();
    publish(&s, "v1.9.12", 4);
    let source = format!("use {}/git/colors::palette v1.9\nsay palette\n", s.host);
    assert_eq!(check(&s, &source, Access::Missing, true), "4\n");
    let path = s.dir.path().join("yulang.lock");
    let saved = fs::read(&path).unwrap();
    s.take();
    s.evict();
    // Replace the test repository with an independent history without the
    // pinned object, even as an ancestor.
    fs::rename(s.root.join("git"), s.root.join("gone")).unwrap();
    publish(&s, "1.9.13", 5);
    let mut lock = s.plan(Access::Missing);
    let name = format!("{}/git", s.host);
    let error = Library::default()
        .remote(&mut lock, &name, "colors", Some("v1.9"))
        .err()
        .expect("cannot restore an object absent from the server");
    assert_eq!(s.take(), RESTORE);
    assert!(
        error
            .to_string()
            .contains(&format!("yulang.lock requires {name} 1.9.12")),
        "{error}"
    );
    assert!(!s.dir.path().join("installed").exists());
    assert_eq!(fs::read(&path).unwrap(), saved);
}

#[test]
fn the_right_commit_still_needs_the_locked_source_digest() {
    let s = Server::new();
    publish(&s, "v1.9.12", 4);
    let name = format!("{}/git", s.host);
    let source = format!("use {name}/colors::palette v1.9\nsay palette\n");
    assert_eq!(check(&s, &source, Access::Missing, true), "4\n");
    s.take();
    s.evict();
    let path = s.dir.path().join("yulang.lock");
    let mut book: serde_json::Value = serde_json::from_slice(&fs::read(&path).unwrap()).unwrap();
    let pin = &mut book["entries"]["paper.yu"][format!("{name} v1.9")];
    assert!(pin["source"]["commit"].is_string());
    pin["sha256"] = "0".repeat(64).into();
    let saved = serde_json::to_vec(&book).unwrap();
    fs::write(&path, &saved).unwrap();
    assert!(matches!(
        Library::default().remote(&mut s.plan(Access::Missing), &name, "colors", Some("v1.9")),
        Err(Error::Changed { .. })
    ));
    assert_eq!(s.take(), RESTORE);
    assert!(!s.dir.path().join("installed").exists());
    assert_eq!(fs::read(&path).unwrap(), saved);
}
