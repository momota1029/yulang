mod git_restore;
mod server;
use super::*;
use crate::effect::nominal::syntax::Prelude;
use server::Server;
use std::{fs, sync::Arc};

fn check(s: &Server, source: &str, access: Access, save: bool) -> String {
    check_plan(s, source, s.plan(access), save)
}

fn check_plan(s: &Server, source: &str, mut plan: Lock, save: bool) -> String {
    fs::write(&s.file, source).unwrap();
    let checked = Prelude::standard()
        .unwrap()
        .check_for_lock(Arc::from(source), &s.file, &mut plan)
        .unwrap();
    let mut output = Vec::new();
    checked.run(&mut output, 65536).unwrap();
    if save {
        plan.save(true).unwrap();
    }
    String::from_utf8(output).unwrap()
}

#[test]
fn the_first_download_and_later_aliases_share_the_installed_path() {
    let s = Server::new();
    s.publish("demo", "1.0.0", "pub item=21\n");
    let mut plan = s.plan(Access::Missing);
    // Like a relative YULANG_LIB_DIR, this path canonicalizes only after
    // the initial installation. Keep the process working directory intact.
    plan.downloads.get_mut().unwrap().registry = s.dir.path().join("sources/../installed");
    let host = &s.host;
    let source = format!(
        "use {host}/demo/colors::item as a v1\nuse {host}/demo/colors::item as b v1.0\nsay: a+b\n"
    );
    assert_eq!(check_plan(&s, &source, plan, true), "42\n");
    assert_eq!(s.take(), ["/demo/yulang.json", "/demo/1.0.0.json"]);
    assert_eq!(check(&s, &source, Access::Offline, false), "42\n");
    assert!(s.take().is_empty());
}

#[test]
fn static_release_restore_refresh_and_explicit_update_are_distinct() {
    let s = Server::new();
    let host = &s.host;
    let source = format!("use {host}/lab/theme/colors::palette v1.9\nsay palette\n");
    let nested = format!("use {host}/ink/colors::blue v2\npub palette=blue\n");
    s.publish("ink", "2.0.0", "pub blue=12\n");
    s.publish("lab/theme", "1.9.12", &nested);
    assert_eq!(check(&s, &source, Access::Missing, true), "12\n");
    let path = s.dir.path().join("yulang.lock");
    let old = fs::read_to_string(&path).unwrap();
    assert!(
        old.contains(&format!("{host}/lab/theme v1.9"))
            && old.contains(&format!("{host}/ink v2"))
            && old.contains("\"method\": \"static\"")
    );
    assert_eq!(
        s.take(),
        [
            "/lab/theme/yulang.json",
            "/lab/theme/1.9.12.json",
            "/ink/yulang.json",
            "/ink/2.0.0.json"
        ]
    );
    s.publish("lab/theme", "1.9.13", "pub palette=13\n");
    for access in [Access::Missing, Access::Offline] {
        assert_eq!(check(&s, &source, access, false), "12\n");
        assert!(s.take().is_empty());
    }
    s.evict();
    let mut probe = s.plan(Access::Missing).for_replay();
    assert!(
        Library::default()
            .remote(
                &mut probe,
                &format!("{host}/lab/theme"),
                "colors",
                Some("v1.9")
            )
            .is_err()
    );
    assert!(s.take().is_empty());
    assert_eq!(check(&s, &source, Access::Missing, false), "12\n");
    assert_eq!(s.take(), ["/lab/theme/1.9.12.json", "/ink/2.0.0.json"]);
    assert_eq!(check(&s, &source, Access::Refresh, false), "13\n");
    assert_eq!(
        s.take(),
        ["/lab/theme/yulang.json", "/lab/theme/1.9.13.json"]
    );
    assert_eq!(fs::read_to_string(&path).unwrap(), old);
    assert_eq!(check(&s, &source, Access::Missing, true), "12\n");
    assert!(s.take().is_empty());
    assert_eq!(check(&s, &source, Access::Refresh, true), "13\n");
    assert_eq!(s.take(), ["/lab/theme/yulang.json"]);
    let updated = fs::read_to_string(path).unwrap();
    assert!(updated.contains("1.9.13") && !updated.contains("/ink"));
    assert_eq!(check(&s, &source, Access::Offline, false), "13\n");
    assert!(s.take().is_empty());
}

#[test]
fn offline_update_can_replace_a_missing_pin_but_cannot_downgrade() {
    let s = Server::new();
    let name = format!("{}/demo", s.host);
    let source = format!("use {name}/colors::x v1\nsay x\n");
    s.publish("demo", "1.9.12", "pub x=12\n");
    assert_eq!(check(&s, &source, Access::Missing, true), "12\n");
    let path = s.dir.path().join("yulang.lock");
    let old = fs::read(&path).unwrap();
    let resolve = |plan: &mut Lock| Library::default().remote(plan, &name, "colors", Some("v1"));
    for (version, n) in [("1.9.11", 11), ("1.9.13", 13)] {
        s.evict();
        s.publish("demo", version, &format!("pub x={n}\n"));
        let explicit = source.replace(" v1\n", &format!(" v{version}\n"));
        assert_eq!(
            check(&s, &explicit, Access::Missing, false),
            format!("{n}\n")
        );
        s.take();
        assert!(matches!(
            resolve(&mut s.plan(Access::Offline)),
            Err(Error::Unavailable(v)) if v.contains("1.9.12")
        ));
        let mut plan = s.plan(Access::Refresh);
        plan.access = Access::Offline;
        let result = resolve(&mut plan);
        if n == 11 {
            assert!(matches!(result, Err(Error::Downgrade { .. })));
        } else {
            assert_eq!(result.unwrap().label, format!("{name}@1.9.13"));
        }
        assert!(s.take().is_empty());
        assert_eq!(fs::read(&path).unwrap(), old);
    }
}

#[test]
fn a_failed_or_invalid_index_is_never_retried_as_git() {
    let s = Server::new();
    s.publish("bad", "1.0.0", "pub answer=42\n");
    fs::write(s.root.join("bad/yulang.json"), "invalid").unwrap();
    for name in ["failure", "bad", "redirect"] {
        let mut lock = s.plan(Access::Missing);
        assert!(
            Library::default()
                .remote(&mut lock, &format!("{}/{name}", s.host), "colors", None)
                .is_err()
        );
        assert_eq!(s.take(), [format!("/{name}/yulang.json")]);
    }
    s.publish("demo", "1.2.3", "pub x=42\n");
    let name = format!("{}/demo", s.host);
    let resolve =
        |version| Library::default().remote(&mut s.plan(Access::Missing), &name, "colors", version);
    assert!(resolve(Some("v2")).is_err());
    assert_eq!(s.take(), ["/demo/yulang.json"]);
    fs::remove_file(s.root.join("demo/1.2.3.json")).unwrap();
    assert!(resolve(None).is_err());
    assert_eq!(s.take(), ["/demo/yulang.json", "/demo/1.2.3.json"]);
    assert!(!s.dir.path().join("installed").exists());
}

#[test]
fn fixed_static_artifacts_are_checked_before_publication() {
    let s = Server::new();
    let source = format!("use {}/demo/colors::x\nsay x\n", s.host);
    s.publish("demo", "1.2.3", "pub x=42\n");
    assert_eq!(check(&s, &source, Access::Missing, true), "42\n");
    s.take();
    let path = s.dir.path().join("yulang.lock");
    let before = fs::read(&path).unwrap();
    s.evict();
    fs::write(s.root.join("demo/1.2.3.json"), "wrong").unwrap();
    let name = format!("{}/demo", s.host);
    let mut plan = s.plan(Access::Missing);
    assert!(matches!(
        Library::default().remote(&mut plan, &name, "colors", None),
        Err(Error::Changed { .. })
    ));
    assert!(!s.dir.path().join("installed").exists());
    assert_eq!(s.take(), ["/demo/1.2.3.json"]);
    fs::remove_file(s.root.join("demo/yulang.json")).unwrap();
    assert!(
        Library::default()
            .remote(&mut s.plan(Access::Refresh), &name, "colors", None)
            .is_err()
    );
    assert_eq!(s.take(), ["/demo/yulang.json"]);
    assert_eq!(fs::read(&path).unwrap(), before);
}

#[test]
fn identity_includes_the_provider_path_but_excludes_the_import_alias() {
    let s = Server::new();
    let host = &s.host;
    let src = "pub struct color { value:int }\npub make n = color {value:n}\npub rgb (c:color) = c.value\n";
    for name in ["lab-1/yu.theme", "lab-2/yu.theme"] {
        s.publish(name, "1.0.0", src);
    }
    let source = format!(
        "use {host}/lab-1/yu.theme/colors::make as build_color v1\nuse {host}/lab-2/yu.theme/colors::rgb as read_rgb v1.0\nsay: read_rgb (build_color 42)\n"
    );
    fs::write(&s.file, &source).unwrap();
    let err = Prelude::standard()
        .unwrap()
        .check_for_lock(
            Arc::from(source.as_str()),
            &s.file,
            &mut s.plan(Access::Missing),
        )
        .err()
        .expect("different declarations");
    let msg = err
        .shape
        .as_deref()
        .expect("CLI type shape details")
        .to_string();
    for id in ["lab-1", "lab-2"] {
        assert!(
            msg.contains(&format!("{host}/{id}/yu.theme@1.0.0/colors::color")),
            "{msg}"
        );
    }
    assert_eq!(s.take().len(), 4);
    assert_eq!(
        check(&s, &source.replace("lab-2", "lab-1"), Access::Offline, true),
        "42\n"
    );
    let book = fs::read_to_string(s.dir.path().join("yulang.lock")).unwrap();
    for q in ["v1", "v1.0"] {
        assert!(book.contains(&format!("\"{host}/lab-1/yu.theme {q}\"")));
    }
    assert!(s.take().is_empty());
}

#[test]
fn remote_sources_are_bound_to_their_origin_and_entire_verified_tree() {
    let s = Server::new();
    let source = format!("use {}/demo/colors::item\nsay item\n", s.host);
    s.publish("demo", "1.0.0", "pub item=4\n");
    assert_eq!(check(&s, &source, Access::Missing, true), "4\n");
    let entry = fs::read_dir(s.dir.path().join("installed/realms/remote"))
        .unwrap()
        .next()
        .unwrap()
        .unwrap()
        .path()
        .join("1.0.0");
    let extra = entry.join("unread.yu");
    fs::write(&extra, "pub other = 7\n").unwrap();
    let load = || {
        Library::default().remote(
            &mut s.plan(Access::Missing),
            &format!("{}/demo", s.host),
            "colors",
            None,
        )
    };
    assert!(matches!(load(), Err(Error::Changed { .. })));
    fs::remove_file(extra).unwrap();
    let path = entry.join("snapshot.json");
    let mut doc: serde_json::Value = serde_json::from_slice(&fs::read(&path).unwrap()).unwrap();
    doc["origin"]["library"] = "other.example.org/demo".into();
    fs::write(path, doc.to_string()).unwrap();
    assert!(matches!(load(), Err(Error::Invalid(..))));
    assert_eq!(s.take(), ["/demo/yulang.json", "/demo/1.0.0.json"]);
}

#[test]
fn packed_syntax_is_verified_once_and_read_on_offline_import() {
    use crate::effect::nominal::syntax::script::cached_syntax::RESTORED;
    let s = Server::new();
    s.publish("syntax", "1.0.0", "pub item = (21, 21)\n");
    let source = format!("use {}/syntax/colors::item v1\nsay item\n", s.host);
    RESTORED.set(0);
    assert_eq!(check(&s, &source, Access::Missing, true), "(21, 21)\n");
    assert!(RESTORED.take() > 0);
    assert_eq!(s.take(), ["/syntax/yulang.json", "/syntax/1.0.0.json"]);
    assert_eq!(check(&s, &source, Access::Offline, false), "(21, 21)\n");
    assert!(RESTORED.take() > 0);
    assert!(s.take().is_empty());
}
