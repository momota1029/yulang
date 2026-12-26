use super::*;

#[test]
fn install_is_immutable_including_other_bands() {
    let p = Project::new();
    p.write("theme/realm.toml", "[realm]\nname = \"theme\"\n");
    p.write("theme/colors.yu", "pub palette = \"blue\"\n");
    p.write("theme/shapes.yu", "pub shape = \"circle\"\n");
    p.fails(&["realm", "install", "theme"], "version");
    let install = ["realm", "install", "theme", "--version", "1.9.12"];
    p.ok(&install);
    p.ok(&install);
    p.write("paper.yu", PAPER);
    assert_eq!(p.ok(&["run", "--lock", "paper.yu"]), "blue\n");
    let old = p.lock();
    p.write("theme/shapes.yu", "pub shape = \"square\"\n");
    p.fails(&install, "hash mismatch");
    assert_eq!(p.ok(&["run", "paper.yu"]), "blue\n");
    p.ok(&["realm", "install", "theme", "--version", "1.9.13"]);
    p.write(
        "lib/realms/local/theme/1.9.12/shapes.yu",
        "pub shape = \"changed\"\n",
    );
    p.fails(&["run", "paper.yu"], "hash mismatch");
    p.fails(&["check", "paper.yu"], "hash mismatch");
    assert_eq!(p.lock(), old);
}

#[test]
fn invalid_commands_and_invalid_metadata_cannot_publish() {
    let p = Project::new();
    for args in [
        &["run", "--lock", "-"][..],
        &["run", "--lock", "-e", "say 42"],
        &["run", "--lock"],
    ] {
        p.fails(args, "requires a source file");
    }
    p.fails(&["lock", "-"], "usage");
    p.fails(&["lock", "--update"], "usage");
    p.write(
        "build/realm.toml",
        "[realm]\nname = \"../escape\"\nversion = \"1.0.0\"\n",
    );
    p.fails(&["realm", "install", "build"], "realm.name");
    p.write(
        "build/realm.toml",
        "[realm]\nname = \"theme\"\nversion = \"1.0.0\"\n[dependencies]\n",
    );
    p.fails(&["realm", "install", "build"], "[dependencies]");
    p.write(
        "build/realm.toml",
        "[realm]\nname = \"theme\"\nversion = \"1.0.0\"\n",
    );
    p.fails(
        &["realm", "install", "build", "--version", "2.0.0"],
        "differs",
    );
    assert!(!p.root().join("lib").exists());
    p.write("paper.yu", "say 1\n");
    p.write("yulang.lock", "{");
    p.fails(&["run", "--lock", "paper.yu"], "yulang.lock");
    p.fails(&["lock", "--update", "paper.yu"], "yulang.lock");
    assert_eq!(p.lock(), "{");
}

#[test]
fn a_project_local_installation_is_not_part_of_its_own_snapshot() {
    let p = Project::new();
    p.write(
        "realm.toml",
        "[realm]\nname=\"theme\"\nversion=\"1.9.12\"\n",
    );
    p.write("colors.yu", "pub palette=42\n");
    p.ok(&["realm", "install", "."]);
    p.ok(&["realm", "install", "."]);
    assert!(!p.root().join("lib/realms/local/theme/1.9.12/lib").exists());
}

#[cfg(unix)]
#[test]
fn installation_refuses_redirected_managed_directories_and_sources() {
    use std::os::unix::fs::symlink;
    let p = Project::new();
    p.write(
        "theme/realm.toml",
        "[realm]\nname=\"theme\"\nversion=\"1.9.12\"\n",
    );
    p.write("theme/colors.yu", "pub palette = 42\n");
    let out = p.root().join("outside");
    fs::create_dir(&out).unwrap();
    let link = p.root().join("theme/.yulang");
    symlink(&out, &link).unwrap();
    p.fails(&["realm", "install", "theme"], "symbolic link");
    assert_eq!(fs::read_dir(&out).unwrap().count(), 0);
    fs::remove_file(link).unwrap();
    symlink(
        p.root().join("theme/colors.yu"),
        p.root().join("theme/linked.yu"),
    )
    .unwrap();
    p.fails(&["realm", "install", "theme"], "symbolic link");
    fs::remove_file(p.root().join("theme/linked.yu")).unwrap();
    let registry = p.root().join("lib/realms/local/theme");
    fs::remove_dir(&registry).unwrap();
    symlink(&out, &registry).unwrap();
    p.fails(&["realm", "install", "theme"], "symbolic link");
    assert_eq!(fs::read_dir(&out).unwrap().count(), 0);
}

#[test]
fn y2_inventory_is_verified_and_pinned_from_the_source_bytes() {
    let p = Project::new();
    let dir = "lib/realms/local/theme/1.9.12";
    // Captured from a58eefc31's freeze_realm_version for these three files.
    let metadata = r#"{
        "format_version":2,"identity":"local/theme","version":"1.9.12",
        "source_hash":11425079986175373385,
        "files":[
            {"path":"colors.yu","source_len":21,"source_hash":577293388481787365},
            {"path":"realm.toml","source_len":48,"source_hash":5982673105479882465},
            {"path":"shapes.yu","source_len":21,"source_hash":14263789056585602271}
        ]
    }"#;
    p.write(&format!("{dir}/snapshot.json"), metadata);
    p.write(
        &format!("{dir}/realm.toml"),
        "[realm]\nidentity = \"local/theme\"\nname = \"theme\"\n",
    );
    p.write(&format!("{dir}/colors.yu"), "pub palette = \"blue\"\n");
    p.write(&format!("{dir}/shapes.yu"), "pub shape = \"circle\"\n");
    p.write("paper.yu", PAPER);
    assert_eq!(p.ok(&["run", "--lock", "paper.yu"]), "blue\n");
    let before = p.lock();
    let pins: serde_json::Value = serde_json::from_str(&before).unwrap();
    assert_eq!(
        pins["entries"]["paper.yu"]["local/theme v1.9"]["sha256"]
            .as_str()
            .unwrap()
            .len(),
        64
    );
    p.write(&format!("{dir}/shapes.yu"), "pub shape = \"square\"\n");
    p.fails(&["run", "paper.yu"], "hash mismatch");
    assert_eq!(p.lock(), before);
}

#[test]
fn source_version_requests_are_exact_or_numeric_prefixes() {
    let p = Project::new();
    for (id, version) in [
        (2, "1.9.2"),
        (12, "1.9.12"),
        (13, "1.9.13-preview.1"),
        (10, "1.10.0"),
        (20, "2.0.0-rc.2"),
        (21, "2.0.0-rc.10"),
    ] {
        p.install("theme", version, &format!("pub palette = {id}\n"));
    }
    for (suffix, value) in [
        ("", 10),
        (" v1", 10),
        (" v1.9", 12),
        (" v1.9.2", 2),
        (" v1.9.13-preview.1", 13),
        (" v2", 21),
        (" v2.0.0-rc.2", 20),
    ] {
        p.write(
            "main.yu",
            &format!("use local/theme/colors::palette{suffix}\nsay palette\n"),
        );
        assert_eq!(p.ok(&["run", "main.yu"]), format!("{value}\n"));
    }
    for suffix in ["v1.9.13", "v1.1", "v3"] {
        p.write("main.yu", &PAPER.replace("v1.9", suffix));
        p.fails(&["run", "main.yu"], "no matching local realm theme");
    }
    p.write("main.yu", &PAPER.replace("v1.9", "v01.9"));
    p.fails(&["run", "main.yu"], "invalid local realm version");
    assert!(!p.root().join("yulang.lock").exists());
}

#[test]
fn a_longer_name_cannot_install_into_a_published_release() {
    let p = Project::new();
    p.install("theme", "1.9.12", "pub palette = 42\n");
    p.write("paper.yu", PAPER);
    p.ok(&["lock", "paper.yu"]);
    let saved = p.lock();
    p.write(
        "nested/realm.toml",
        "[realm]\nname=\"theme/1.9.12/extras\"\nversion=\"2.0.0\"\n",
    );
    p.write("nested/colors.yu", "pub palette = 1\n");
    p.fails(&["realm", "install", "nested"], "published snapshot");
    assert!(
        !p.root()
            .join("lib/realms/local/theme/1.9.12/extras")
            .exists()
    );
    assert_eq!(p.ok(&["run", "paper.yu"]), "42\n");
    assert_eq!(p.lock(), saved);
}
