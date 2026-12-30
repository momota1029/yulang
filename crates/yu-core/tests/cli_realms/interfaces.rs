use super::*;
use std::{
    path::PathBuf,
    time::{Duration, SystemTime},
};

fn library(body: &str) -> Project {
    let p = Project::new();
    p.write(
        "theme/realm.toml",
        "[realm]\nname=\"theme\"\nversion=\"1.0.0\"\n",
    );
    p.write("theme/main.yu", "pub mod child;\npub use child::f\n");
    p.write("theme/child.yu", body);
    p.write("theme/other.yu", "pub broken = (\n");
    p.ok(&["realm", "install", "theme"]);
    p
}

fn interfaces(p: &Project) -> Vec<PathBuf> {
    let mut root = p.root().join("cache");
    if cfg!(target_os = "macos") {
        root.push("Library/Caches");
    }
    let dir = root.join("yulang/checked");
    if !dir.exists() {
        return Vec::new();
    }
    fs::read_dir(dir)
        .unwrap()
        .map(|f| f.unwrap().path())
        .filter(|p| p.extension().is_some_and(|s| s == "yuf"))
        .collect()
}

fn run(p: &Project, entry: &str, arg: &str) -> Output {
    p.write(entry, &format!("use local/theme/main::f\nsay: f {arg}\n"));
    p.command()
        .env("YUAMI_CACHE", "on")
        .args(["run", entry])
        .output()
        .unwrap()
}

#[test]
fn different_clients_share_verified_headers_and_recheck_arguments() {
    let p = library("pub f (x:int) = x+1\n");
    let failure = run(&p, "bad.yu", "\"oops\"");
    assert!(!failure.status.success(), "{failure:?}");
    assert!(interfaces(&p).is_empty());
    let first = run(&p, "first.yu", "7");
    assert_eq!(first.stdout, b"8\n", "{first:?}");
    let images = interfaces(&p);
    assert_eq!(images.len(), 1, "{images:?}");
    let path = &images[0];
    let marker = SystemTime::UNIX_EPOCH + Duration::from_secs(1_000_000_000);
    fs::File::options()
        .write(true)
        .open(path)
        .unwrap()
        .set_modified(marker)
        .unwrap();

    let next = run(&p, "second.yu", "43");
    assert_eq!(next.stdout, b"44\n", "{next:?}");
    assert_eq!(images, interfaces(&p));
    assert_eq!(path.metadata().unwrap().modified().unwrap(), marker);
    let warm = run(&p, "bad.yu", "\"oops\"");
    assert_eq!(warm, failure);
    assert_eq!(warm, p.call(&["run", "bad.yu"]));
    assert!(String::from_utf8_lossy(&warm.stderr).contains("child.yu"));

    // A valid header cannot excuse changes elsewhere in the selected release.
    p.ok(&["lock", "second.yu"]);
    p.write("lib/realms/local/theme/1.0.0/other.yu", "pub broken = 1\n");
    let out = run(&p, "second.yu", "45");
    assert!(!out.status.success() && out.stdout.is_empty(), "{out:?}");
    assert!(
        String::from_utf8_lossy(&out.stderr).contains("hash mismatch"),
        "{out:?}"
    );
}

#[test]
fn damaged_interfaces_are_replaced_after_a_fresh_check() {
    let p = library("pub f x = x\n");
    assert_eq!(run(&p, "first.yu", "7").stdout, b"7\n");
    let images = interfaces(&p);
    assert_eq!(images.len(), 1);
    let path = &images[0];
    let fresh = fs::read(path).unwrap();
    let mut damaged = fresh.clone();
    damaged[0] ^= 1;
    fs::write(path, damaged).unwrap();
    let out = run(&p, "second.yu", "\"text\"");
    assert_eq!(out.stdout, b"text\n", "{out:?}");
    assert_eq!(fs::read(path).unwrap(), fresh);
}

#[test]
fn a_residual_addition_constraint_still_uses_the_ordinary_checker() {
    let p = library("pub f x = x+1\n");
    assert_eq!(run(&p, "first.yu", "3").stdout, b"4\n");
    assert!(interfaces(&p).is_empty());
    let bad = run(&p, "bad.yu", "false");
    assert!(!bad.status.success(), "{bad:?}");
    assert_eq!(bad, p.call(&["run", "bad.yu"]));
}

#[test]
fn an_unsupported_last_function_prevents_partial_publication() {
    let p = library("pub f (x:int) = x+1\npub later x = x+1\n");
    let out = run(&p, "entry.yu", "7");
    assert_eq!(out.stdout, b"8\n", "{out:?}");
    assert!(interfaces(&p).is_empty());
}

#[test]
fn a_transitive_release_change_cannot_reuse_the_old_argument_type() {
    let p = Project::new();
    p.install("ink", "2.0.1", "pub f (x:int) = x+1\n");
    p.write(
        "theme/realm.toml",
        "[realm]\nname=\"theme\"\nversion=\"1.0.0\"\n",
    );
    p.write("theme/main.yu", "pub use local/ink/colors::f v2\n");
    let install = p
        .command()
        .env("YUAMI_CACHE", "on")
        .args(["realm", "install", "theme"])
        .output()
        .unwrap();
    assert!(install.status.success(), "{install:?}");
    assert!(interfaces(&p).is_empty());
    let first = run(&p, "entry.yu", "7");
    assert_eq!(first.stdout, b"8\n", "{first:?}");
    assert_eq!(interfaces(&p).len(), 1);
    p.install("ink", "2.0.2", "pub f (x:str) = x\n");
    let invalid = run(&p, "entry.yu", "7");
    assert!(!invalid.status.success(), "{invalid:?}");
    assert_eq!(invalid, p.call(&["run", "entry.yu"]));
    let next = run(&p, "entry.yu", "\"new\"");
    assert_eq!(next.stdout, b"new\n", "{next:?}");
}
