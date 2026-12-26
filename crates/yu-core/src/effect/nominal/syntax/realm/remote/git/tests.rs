use super::*;
use std::{
    fs,
    io::Write,
    process::{Command, Stdio},
};

fn git(root: &Path, args: &[&str], input: &[u8]) -> Vec<u8> {
    let mut c = Command::new("git");
    c.current_dir(root)
        .env("GIT_CONFIG_GLOBAL", root.join(".test-global"))
        .env("GIT_CONFIG_NOSYSTEM", "1")
        .env_remove("GIT_DIR")
        .env_remove("GIT_WORK_TREE")
        .env_remove("GIT_INDEX_FILE")
        .args([
            "-c",
            "user.email=test@example.org",
            "-c",
            "user.name=Fixture",
        ])
        .args(args);
    let mut child = c
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    child.stdin.take().unwrap().write_all(input).unwrap();
    let result = child.wait_with_output().unwrap();
    assert!(result.status.success(), "{args:?} {result:?}");
    result.stdout
}

fn refs(root: &Path) -> Vec<u8> {
    let mut data = b"001e# service=git-upload-pack\n0000".to_vec();
    data.extend(git(
        root,
        &["upload-pack", "--stateless-rpc", "--advertise-refs", "."],
        &[],
    ));
    data
}

#[test]
fn native_git_supplies_both_tag_forms_and_a_shallow_checked_source_tree() {
    let d = tempfile::tempdir().unwrap();
    let root = d.path();
    let run = |args: &[&str]| git(root, args, &[]);
    run(&["init", "--template=", "--quiet", "."]);
    fs::write(root.join("realm.toml"), "[realm]\nname = \"tool\"\n").unwrap();
    fs::write(root.join("README.txt"), "private note").unwrap();
    fs::create_dir(root.join("internal")).unwrap();
    fs::write(root.join("internal/part.yu"), "pub intro = 1\n").unwrap();
    run(&["add", "--all"]);
    run(&["commit", "-qm", "first"]);
    run(&["tag", "v1.9.12"]);
    run(&["tag", "ignore-this"]);
    fs::write(root.join("colors.yu"), "pub palette = 13\n").unwrap();
    run(&["add", "colors.yu"]);
    run(&["commit", "-qm", "second"]);
    run(&["tag", "-a", "-m", "release", "v1.9.13"]);
    run(&["tag", "1.9.13"]);
    run(&["tag", "-a", "-m", "annotated", "1.9.14-rc.1"]);
    let ad = wire::advertisement(&refs(root), None).unwrap();
    let names: Vec<_> = ad.entries().keys().map(Version::to_string).collect();
    assert_eq!(names, ["1.9.12", "1.9.13", "1.9.14-rc.1"]);
    let head = String::from_utf8(run(&["rev-parse", "HEAD"])).unwrap();
    let commit = head.trim_end();
    assert_eq!(ad.tags[&Version::parse("1.9.13").unwrap()].commit, commit);
    for v in ["1.9.12", "1.9.13"] {
        let revision = &ad.tags[&Version::parse(v).unwrap()].commit;
        let request = wire::want(&ad, revision).unwrap();
        let response = git(root, &["upload-pack", "--stateless-rpc", "."], &request);
        let pack = wire::pack(&response).unwrap();
        let files = objects::sources("code.example.org/team/tool", revision, &pack).unwrap();
        assert_eq!(files.contains_key("colors.yu"), v == "1.9.13");
        assert_eq!(files["internal/part.yu"], b"pub intro = 1\n");
        assert!(files.contains_key("realm.toml"));
        assert!(!files.contains_key("README.txt"));
        assert!(objects::sources("code.example.org/team/tool", &"4".repeat(40), &pack).is_err());
    }
    run(&["tag", "1.9.12"]);
    assert!(matches!(
        wire::advertisement(&refs(root), None),
        Err("conflicting Git tags for the same release")
    ));
}

#[test]
fn reject_incomplete_or_error_packets_and_never_treat_server_text_as_a_pack() {
    for data in [
        &b"0008NAK\n0009\x01PACK"[..],
        b"0008NAK\n0009\x03PACK0000",
        b"000800",
        b"0008NAK\n0004",
        b"0008NAK\n0009\x01PACK0000ab",
        b"ffff",
        b"0000",
    ] {
        assert!(wire::pack(data).is_err(), "{data:?}");
    }
    assert!(wire::advertisement(b"not a Git response", None).is_err());
    assert_eq!(prefix("github.com/team/name"), ".git");
    assert_eq!(prefix("github.com/team/name.git"), "");
    assert_eq!(prefix("example.org/team/name"), "");
}
