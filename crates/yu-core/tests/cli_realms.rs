#![cfg(all(feature = "syntax", not(target_family = "wasm")))]
//! Exercise the native interface with no ambient registry or saved program.
use std::{
    fs,
    path::Path,
    process::{Command, Output},
};

const PAPER: &str = "use local/theme/colors::palette v1.9\nsay palette\n";
const THEME: &str = "use local/ink/colors::blue v2\npub palette = blue\n";

struct Project(tempfile::TempDir);

impl Project {
    fn new() -> Self {
        Self(tempfile::tempdir().unwrap())
    }

    fn root(&self) -> &Path {
        self.0.path()
    }

    fn write(&self, relative: &str, text: &str) {
        let path = self.root().join(relative);
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(path, text).unwrap();
    }

    fn command(&self) -> Command {
        let mut cmd = Command::new(env!("CARGO_BIN_EXE_yulang"));
        cmd.current_dir(self.root())
            .env_remove("YUAMI_CACHE")
            .env_remove("YUAMI_LIB_DIR")
            .env_remove("YUAMI_OFFLINE")
            .env_remove("YUAMI_PRIVATE_HOSTS")
            .env("YULANG_LIB_DIR", self.root().join("lib"))
            .env("YULANG_CACHE", "off")
            .env("HOME", self.root().join("cache"))
            .env("LOCALAPPDATA", self.root().join("cache"))
            .env("XDG_CACHE_HOME", self.root().join("cache"));
        cmd
    }

    fn call(&self, args: &[&str]) -> Output {
        self.command().args(args).output().unwrap()
    }

    fn ok(&self, args: &[&str]) -> String {
        let out = self.call(args);
        assert!(out.status.success(), "{args:?}: {out:?}");
        String::from_utf8(out.stdout).unwrap()
    }

    fn fails(&self, args: &[&str], hint: &str) {
        let out = self.call(args);
        assert!(
            !out.status.success()
                && out.stdout.is_empty()
                && String::from_utf8_lossy(&out.stderr).contains(hint),
            "{args:?}: {out:?}"
        );
    }

    fn install(&self, name: &str, version: &str, text: &str) {
        let dir = format!("build/{name}");
        self.write(
            &format!("{dir}/realm.toml"),
            &format!("[realm]\nname = \"{name}\"\nversion = \"{version}\"\n"),
        );
        self.write(&format!("{dir}/colors.yu"), text);
        self.ok(&["realm", "install", &dir]);
    }

    fn image(&self) -> std::path::PathBuf {
        let mut path = self.root().join("cache");
        if cfg!(target_os = "macos") {
            path.push("Library/Caches");
        }
        let images = fs::read_dir(path.join("yulang/checked"))
            .unwrap()
            .map(|f| f.unwrap().path())
            .filter(|p| p.extension().is_some_and(|s| s == "yuc"))
            .collect::<Vec<_>>();
        assert_eq!(images.len(), 1, "{images:?}");
        images[0].clone()
    }

    fn lock(&self) -> String {
        fs::read_to_string(self.root().join("yulang.lock")).unwrap()
    }
}

#[path = "cli_realms/bands.rs"]
mod bands;
#[path = "cli_realms/cache.rs"]
mod cache;
#[path = "cli_realms/check.rs"]
mod check;
#[path = "cli_realms/install.rs"]
mod install;
#[path = "cli_realms/interfaces.rs"]
mod interfaces;
#[path = "cli_realms/lock.rs"]
mod lock;
#[path = "cli_realms/members.rs"]
mod members;
#[path = "cli_realms/remote.rs"]
mod remote;

#[test]
fn editor_rechecks_the_same_lock_and_does_not_publish_changes() {
    use std::sync::Arc;
    use yu_core::effect::nominal::syntax::script::editor::Session;
    const CHILD: &str = "YU_TEST_REALM_EDITOR";
    if let Some(dir) = std::env::var_os(CHILD) {
        let dir = Path::new(&dir);
        let path = dir.join("paper.yu");
        let mut session = Session::default();
        let source: Arc<str> = PAPER.into();
        let analysis = session.analyze_saved(&path, source.clone());
        assert_eq!(analysis.files.len(), 2);
        assert!(analysis.files.iter().all(|f| f.problems.is_empty()));
        assert!(analysis.files[1].path.ends_with("1.9.12/colors.yu"));
        assert!(analysis.depends_on_disk_path(&analysis.files[1].path));
        assert!(analysis.depends_on_disk_path(&dir.join("yulang.lock")));
        let edited = session.analyze(&path, PAPER.replace("v1.9", "v1.9.13").into());
        assert!(edited.files[1].path.ends_with("1.9.13/colors.yu"));
        let original = session.analyze(&path, source);
        assert!(original.files[1].path.ends_with("1.9.12/colors.yu"));
        return;
    }
    let p = Project::new();
    p.install("theme", "1.9.12", "pub palette = 12\n");
    p.write("paper.yu", PAPER);
    p.ok(&["lock", "paper.yu"]);
    let before = p.lock();
    p.install("theme", "1.9.13", "pub palette = 13\n");
    // Isolate the process-global library root from concurrent tests.
    let child = Command::new(std::env::current_exe().unwrap())
        .env(CHILD, p.root())
        .env("YULANG_LIB_DIR", p.root().join("lib"))
        .env("YULANG_CACHE", "off")
        .args([
            "--exact",
            "editor_rechecks_the_same_lock_and_does_not_publish_changes",
            "--nocapture",
        ])
        .output()
        .unwrap();
    assert!(child.status.success(), "{child:?}");
    assert_eq!(p.lock(), before);
}

#[test]
fn a_closed_editor_source_set_cannot_open_a_host_realm() {
    use yu_core::effect::nominal::syntax::Prelude;
    let p = Project::new();
    p.write("helper.yu", "pub x = 42\n");
    let lib = Prelude::standard().unwrap();
    let mut sources = std::collections::HashMap::new();
    let text = "use realm/helper::x\nsay x\n";
    let path = p.root().join("main.yu");
    let closed = lib.analyze(&path, text.into(), Some(&sources));
    assert!(!closed.files[0].problems.is_empty());
    sources.insert(p.root().join("helper.yu"), "pub x = 2\n".into());
    let virtual_project = lib.analyze(&path, text.into(), Some(&sources));
    assert_eq!(virtual_project.files.len(), 2);
    assert!(virtual_project.files.iter().all(|f| f.problems.is_empty()));
    assert!(!virtual_project.depends_on_disk_path(&p.root().join("helper.yu")));
    let local = lib.analyze(&path, PAPER.into(), Some(&sources));
    assert!(!local.files[0].problems.is_empty());
}
