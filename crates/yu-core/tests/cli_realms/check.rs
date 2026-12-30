use super::*;

const PACK: &[&str] = &["realm", "pack", "theme", "--out", "site"];
const INSTALL: &[&str] = &["realm", "install", "theme"];

fn project() -> Project {
    let p = Project::new();
    p.write(
        "theme/realm.toml",
        "[realm]\nname=\"theme\"\nversion=\"1.0.0\"\n",
    );
    p
}

#[test]
fn check_follows_main_without_running_initializers_or_checking_unrelated_files() {
    let p = project();
    p.write(
        "theme/main.yu",
        "my seed = 41\nmod tools;\npub answer = tools::number\nsay answer\n",
    );
    p.write("theme/tools.yu", "pub number = seed + 1\n");
    p.write("theme/unrelated.yu", "pub unfinished = (\n");
    for (cmd, success) in [(PACK, "packed "), (INSTALL, "installed ")] {
        let out = p.ok(cmd);
        assert!(
            out.starts_with(success) && out.lines().count() == 1,
            "{out}"
        );
        assert!(!p.root().join("theme/yulang.lock").exists());
    }
    let installed = p.root().join("lib/realms/local/theme/1.0.0/unrelated.yu");
    assert_eq!(
        fs::read_to_string(installed).unwrap(),
        "pub unfinished = (\n"
    );
}

#[test]
fn an_invalid_child_or_unused_function_cannot_be_released() {
    let p = project();
    p.write("theme/main.yu", "mod child;\npub answer = 42\n");
    for (child, problem) in [
        ("pub bad:int = \"wrong\"\n", "type mismatch"),
        ("my unused x = x + unknown_name\n", "unknown_name"),
    ] {
        p.write("theme/child.yu", child);
        for cmd in [PACK, INSTALL] {
            let out = p.call(cmd);
            let message = String::from_utf8_lossy(&out.stderr);
            assert!(!out.status.success() && out.stdout.is_empty(), "{out:?}");
            assert!(message.contains(problem), "{message}");
            let source = p.root().join("theme/child.yu").canonicalize().unwrap();
            assert!(message.contains(&*source.to_string_lossy()), "{message}");
            for path in [
                "site/yulang.json",
                "site/1.0.0.json",
                "theme/.yulang/versions/1.0.0",
                "lib/realms/local/theme/1.0.0",
            ] {
                assert!(!p.root().join(path).exists(), "{path}");
            }
        }
    }
    p.write("theme/child.yu", "pub value = 7\n");
    p.ok(PACK);
    p.ok(INSTALL);
}

#[test]
fn a_release_without_main_keeps_its_existing_behavior() {
    let p = project();
    p.write("theme/tools/main.yu", "pub missing = nowhere\n");
    p.ok(PACK);
    p.ok(INSTALL);
}

#[test]
fn release_checks_unused_main_functions_and_reports_missing_files_at_the_source() {
    let p = project();
    p.write("theme/main.yu", "say 41\nmy bad(x:int):int = x + false\n");
    for cmd in [PACK, INSTALL] {
        p.fails(cmd, "type mismatch");
    }
    p.write("theme/main.yu", "mod missing;\npub x = 1\n");
    for cmd in [PACK, INSTALL] {
        let out = p.call(cmd);
        let message = String::from_utf8_lossy(&out.stderr);
        assert!(!out.status.success() && out.stdout.is_empty(), "{out:?}");
        let child = p.root().canonicalize().unwrap().join("theme/missing.yu");
        assert!(message.contains(&format!("{child:?}")), "{message}");
    }
}

#[test]
fn only_distributed_sources_can_satisfy_a_module_import() {
    let p = project();
    p.write("theme/main.yu", "mod target;\npub x = target::number\n");
    p.write("theme/target/mod.yu", "pub number = 42\n");
    p.ok(&["check", "theme/main.yu"]);
    for cmd in [PACK, INSTALL] {
        p.fails(cmd, "target.yu");
    }
}

#[test]
fn release_does_not_fetch_a_missing_dependency() {
    let p = project();
    p.write(
        "theme/main.yu",
        "use packages.example.org/lab/ink/colors::blue v1\npub number = blue\n",
    );
    for cmd in [PACK, INSTALL] {
        p.fails(cmd, "no matching remote release");
    }
    assert!(!p.root().join("lib/realms/remote").exists());
    assert!(!p.root().join("theme/yulang.lock").exists());
}

#[test]
fn release_reads_the_entry_lock_without_updating_it() {
    let p = project();
    p.install("ink", "1.0.0", "pub blue = 12\n");
    p.write(
        "theme/main.yu",
        "use local/ink/colors::blue v1\npub n:int = blue\n",
    );
    p.ok(&["lock", "theme/main.yu"]);
    let path = p.root().join("theme/yulang.lock");
    let initial = fs::read(&path).unwrap();
    p.install("ink", "1.0.1", "pub blue = \"navy\"\n");
    for cmd in [PACK, INSTALL] {
        p.ok(cmd);
        assert_eq!(fs::read(&path).unwrap(), initial);
    }
}

#[test]
fn a_child_and_its_reexport_share_the_parent_and_one_initialization() {
    let p = project();
    p.write(
        "theme/main.yu",
        "my seed = 7\npub mod child;\npub use child::answer as other\n",
    );
    p.write("theme/child.yu", "say 123\npub answer = seed\n");
    assert_eq!(p.ok(INSTALL).lines().count(), 1);
    p.write(
        "read.yu",
        "use local/theme/main::child::answer\nuse local/theme/main::other\nsay (answer,other)\n",
    );
    assert_eq!(p.ok(&["run", "read.yu"]), "123\n(7, 7)\n");
}
