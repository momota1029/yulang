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
    let (path, marker) = mark(&p);
    let next = run(&p, "second.yu", "43");
    assert_eq!(next.stdout, b"44\n", "{next:?}");
    assert_eq!(interfaces(&p), [path.clone()]);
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

fn check_client(p: &Project, name: &str, source: &str) -> Output {
    p.write(name, source);
    let warm = p
        .command()
        .env("YUAMI_CACHE", "on")
        .args(["run", name])
        .output()
        .unwrap();
    assert_eq!(warm, p.call(&["run", name]), "{source}");
    warm
}

fn mark(p: &Project) -> (PathBuf, SystemTime) {
    let images = interfaces(p);
    assert_eq!(images.len(), 1, "{images:?}");
    let marker = SystemTime::UNIX_EPOCH + Duration::from_secs(1_000_000_000);
    let path = images.into_iter().next().unwrap();
    fs::File::options()
        .write(true)
        .open(&path)
        .unwrap()
        .set_modified(marker)
        .unwrap();
    (path, marker)
}

#[test]
fn addition_is_resolved_again_for_each_client() {
    let p = library("pub f x = x+1\n");
    let first = run(&p, "first.yu", "3");
    assert_eq!(first.stdout, b"4\n", "{first:?}");
    let (path, marker) = mark(&p);
    let next = run(&p, "next.yu", "2.5");
    assert_eq!(next.stdout, b"3.5\n", "{next:?}");
    assert_eq!(path.metadata().unwrap().modified().unwrap(), marker);
    let bad = run(&p, "bad.yu", "false");
    assert!(!bad.status.success(), "{bad:?}");
    assert_eq!(bad, p.call(&["run", "bad.yu"]));
}

#[test]
fn a_later_unsupported_scheme_is_rechecked_beside_a_verified_one() {
    let p = library("pub f (x:int) = x+1\npub later x y = x/y\n");
    let pre = "use local/theme/main::child::{f, later}\n";
    let out = check_client(&p, "a.yu", &format!("{pre}say: (f 7, later 7 2)\n"));
    assert_eq!(out.stdout, b"(8, 7/2)\n", "{out:?}");
    let (path, marker) = mark(&p);
    let out = check_client(&p, "b.yu", &format!("{pre}say: (f 9, later 7.0 2.0)\n"));
    assert_eq!(out.stdout, b"(10, 3.5)\n", "{out:?}");
    assert_eq!(path.metadata().unwrap().modified().unwrap(), marker);
    let err = check_client(&p, "bad.yu", &format!("{pre}say: later true 2\n"));
    assert!(!err.status.success() && err.stdout.is_empty(), "{err:?}");
}

#[test]
fn a_library_with_no_portable_component_is_not_saved() {
    let p = library("pub f x = {my z=x; (z,z)}\n");
    let out = run(&p, "entry.yu", "7");
    assert_eq!(out.stdout, b"(7, 7)\n", "{out:?}");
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

#[test]
fn a_client_function_and_its_computed_value_are_checked_on_each_use() {
    let p = library("pub f (x:int) = x+1\n");
    let client = |name: &str, body: &str| {
        check_client(&p, name, &format!("use local/theme/main::f\n{body}\n"))
    };
    let a = client("a.yu", "my g x = f x\nmy seed = g 6\nsay seed");
    assert_eq!(a.stdout, b"7\n", "{a:?}");
    let (path, marker) = mark(&p);
    let first = fs::read(&path).unwrap();
    let b = client(
        "b.yu",
        "my twice x = f (f x)\nmy result = twice 8\nsay result",
    );
    assert_eq!(b.stdout, b"10\n", "{b:?}");
    assert_eq!(path.metadata().unwrap().modified().unwrap(), marker);
    for body in [
        "my bad x = f \"bad\"\nsay 42",
        "my bad = f false\nsay 42",
        "my g x = f (g false)\nsay: f \"wrong\"",
    ] {
        let out = client("bad.yu", body);
        assert!(
            !out.status.success() && out.stdout.is_empty(),
            "{body} {out:?}"
        );
    }
    assert_eq!(path.metadata().unwrap().modified().unwrap(), marker);
    fs::write(&path, b"broken").unwrap();
    let next = client("other.yu", "my id x = f x\nmy a = id 11\nsay a");
    assert_eq!(next.stdout, b"12\n", "{next:?}");
    assert_eq!(fs::read(&path).unwrap(), first);
}

#[test]
fn aliases_run_initializers_once_and_recompute_dependent_functions() {
    let p = library(
        "pub f (x:int) = x+1\npub seed = f 9\nsay seed\npub times n = if n == 0: seed else: f (times (n-1))\n",
    );
    let client = |name: &str, value: &str| {
        check_client(
            &p,
            name,
            &format!(
                "use local/theme/main::f as plus\nuse local/theme/main::child::times\nmy seed = 20\nsay: (plus seed,times {value})\n"
            ),
        )
    };
    let first = client("a.yu", "2");
    assert_eq!(first.stdout, b"10\n(21, 12)\n", "{first:?}");
    let (path, marker) = mark(&p);
    let next = client("b.yu", "5");
    assert_eq!(next.stdout, b"10\n(21, 15)\n", "{next:?}");
    assert_eq!(path.metadata().unwrap().modified().unwrap(), marker);
    let bad = client("bad.yu", "false");
    assert!(!bad.status.success() && bad.stdout.is_empty(), "{bad:?}");
}

#[test]
fn operator_constraints_keep_argument_order_and_reject_incompatible_operands() {
    for (body, args, expected) in [
        ("x y = y-x", "3 9", "6\n"),
        ("x y = x*y", "4 3", "12\n"),
        ("x y = y<x", "\"a\" \"b\"", "false\n"),
        ("x y = x==y", "true false", "false\n"),
    ] {
        let p = library(&format!("pub f {body}\n"));
        let case = |name: &str, args: &str| {
            check_client(
                &p,
                name,
                &format!("use local/theme/main::f\nsay: f {args}\n"),
            )
        };
        let original = case("integers.yu", "3 4");
        assert!(original.status.success(), "{body} {original:?}");
        let (path, marker) = mark(&p);
        let second = case("use.yu", args);
        assert_eq!(second.stdout, expected.as_bytes(), "{body} {second:?}");
        assert_eq!(path.metadata().unwrap().modified().unwrap(), marker);
        let bad = case("bad.yu", "3 \"oops\"");
        assert!(!bad.status.success(), "{body} {bad:?}");
    }
}

#[test]
fn float_and_rational_sites_survive_the_next_client() {
    let p = library("pub f(x:float) = x*x\npub half(x:int) = x/2\n");
    let sample = |name: &str, args: &str| {
        check_client(
            &p,
            name,
            &format!(
                "use local/theme/main::child::{{f,half}}\nmy eval x = (f x,half x)\nsay: eval {args}\n"
            ),
        )
    };
    let a = sample("a.yu", "3");
    assert_eq!(a.stdout, b"(9.0, 3/2)\n", "{a:?}");
    let (path, marker) = mark(&p);
    let b = sample("b.yu", "5");
    assert_eq!(b.stdout, b"(25.0, 5/2)\n", "{b:?}");
    assert_eq!(path.metadata().unwrap().modified().unwrap(), marker);
    let bad = sample("bad.yu", "\"wrong\"");
    assert!(!bad.status.success(), "{bad:?}");
}

#[test]
fn a_restored_callee_does_not_allow_a_read_before_initialization() {
    let p = library("pub f (x:int) = x+1\n");
    let client = |name: &str, statements: &str| {
        check_client(
            &p,
            name,
            &format!(
                "use local/theme/main::f\nmy g x = f (h x)\nmy h x = x + base\n{statements}\n"
            ),
        )
    };
    let good = client("first.yu", "my base = f 40\nsay: g 0");
    assert_eq!(good.stdout, b"42\n", "{good:?}");
    let (path, marker) = mark(&p);
    let bad = client("second.yu", "say: g 0\nmy base = f 40");
    assert!(!bad.status.success() && bad.stdout.is_empty(), "{bad:?}");
    assert!(
        String::from_utf8_lossy(&bad.stderr).contains("base"),
        "{bad:?}"
    );
    assert_eq!(path.metadata().unwrap().modified().unwrap(), marker);
}

#[test]
fn numeric_helpers_in_an_installed_band_keep_their_original_sites() {
    let p = Project::new();
    p.write(
        "values/realm.toml",
        "[realm]\nname=\"values\"\nversion=\"1.0.0\"\n",
    );
    p.write(
        "values/main.yu",
        "mod numeric;\npub use numeric::{square, ratio, root, finite}\n",
    );
    p.write(
        "values/numeric.yu",
        include_str!("../../../../lib/std/stats/numeric.yu"),
    );
    p.ok(&["realm", "install", "values"]);
    let client = |name: &str, arg: &str| {
        check_client(
            &p,
            name,
            &format!(
                "use local/values/main::*\nmy x = {arg}\nsay: (square x,root x,finite x,ratio 5 2)\n"
            ),
        )
    };
    let a = client("a.yu", "9.0");
    assert_eq!(a.stdout, b"(81.0, 3.0, true, 2.5)\n", "{a:?}");
    let (path, marker) = mark(&p);
    let b = client("b.yu", "4.0");
    assert_eq!(b.stdout, b"(16.0, 2.0, true, 2.5)\n", "{b:?}");
    assert_eq!(path.metadata().unwrap().modified().unwrap(), marker);
    let bad = client("bad.yu", "\"wrong\"");
    assert!(!bad.status.success() && bad.stdout.is_empty(), "{bad:?}");
    assert!(
        String::from_utf8_lossy(&bad.stderr).contains("numeric.yu"),
        "{bad:?}"
    );
}

#[test]
fn forwarded_operations_reopen_through_each_callee_after_a_client_edit() {
    let p = library("pub f x = mid (mid x)\nmy mid x = leaf x\nmy leaf x = x+1\n");
    let first = run(&p, "first.yu", "3");
    assert_eq!(first.stdout, b"5\n", "{first:?}");
    let (path, marker) = mark(&p);
    let prefix = "use local/theme/main::f\nmy leaf x = x-10\nmy g x = f x\n";
    let good = check_client(
        &p,
        "edited.yu",
        &format!("{prefix}say: (g 3.5, leaf 30, [1,2].map f)\n"),
    );
    assert_eq!(good.stdout, b"(5.5, 20, [3, 4])\n", "{good:?}");
    // As in script_order, a generic residual is checked on use. A
    // concrete result annotation requires immediate validation.
    let pending = format!("{prefix}my broken x = f false\n");
    assert_eq!(
        check_client(&p, "pending.yu", &format!("{pending}say 1\n")).stdout,
        b"1\n"
    );
    for src in [
        format!("{pending}say: broken 3\n"),
        format!("{prefix}my broken (x:int):int = f false\nsay 1\n"),
    ] {
        let bad = check_client(&p, "bad.yu", &src);
        assert!(!bad.status.success() && bad.stdout.is_empty(), "{bad:?}");
    }
    assert_eq!(path.metadata().unwrap().modified().unwrap(), marker);
}

#[test]
fn separate_call_sites_in_a_saved_function_keep_their_numeric_arguments() {
    let p = library("pub f (x:float) = twice (square x)\nmy twice y = y+y\nmy square z = z*z\n");
    let first = run(&p, "first.yu", "3");
    assert_eq!(first.stdout, b"18.0\n", "{first:?}");
    let (path, marker) = mark(&p);
    let next = run(&p, "next.yu", "1.5");
    assert_eq!(next.stdout, b"4.5\n", "{next:?}");
    assert_eq!(next, p.call(&["run", "next.yu"]));
    let err = run(&p, "bad.yu", "false");
    assert!(!err.status.success(), "{err:?}");
    assert_eq!(err, p.call(&["run", "bad.yu"]));
    assert!(String::from_utf8_lossy(&err.stderr).contains("child.yu"));
    assert_eq!(path.metadata().unwrap().modified().unwrap(), marker);
}

#[test]
fn switching_a_dependency_rechecks_the_unchanged_call_chain() {
    let p = Project::new();
    p.install("ink", "2.0.1", "pub add x = x+1\n");
    p.write(
        "theme/realm.toml",
        "[realm]\nname=\"theme\"\nversion=\"1.0.0\"\n",
    );
    p.write(
        "theme/main.yu",
        "use local/ink/colors::add v2\npub f x = twice x\nmy twice x = add (add x)\n",
    );
    p.ok(&["realm", "install", "theme"]);
    let first = run(&p, "a.yu", "5");
    assert_eq!(first.stdout, b"7\n", "{first:?}");
    let (path, marker) = mark(&p);
    let next = run(&p, "b.yu", "1.5");
    assert_eq!(next.stdout, b"3.5\n", "{next:?}");
    assert_eq!(path.metadata().unwrap().modified().unwrap(), marker);
    p.install("ink", "2.0.2", "pub add (x:str) = x\n");
    let err = run(&p, "c.yu", "5");
    assert!(!err.status.success(), "{err:?}");
    assert_eq!(err, p.call(&["run", "c.yu"]));
    let fixed = run(&p, "d.yu", "\"abc\"");
    assert_eq!(fixed.stdout, b"abc\n", "{fixed:?}");
}

#[test]
fn shared_product_and_list_variables_are_instantiated_for_each_client() {
    for (body, first, second) in [
        ("(x,x)", "(7, 7)", "(true, true)"),
        ("{z:x,y:1}", "{y: 1, z: 7}", "{y: 1, z: true}"),
        ("[x]", "[7]", "[true]"),
        ("[(x,2)]", "[(7, 2)]", "[(true, 2)]"),
    ] {
        let p = library(&format!("pub f x = {body}\n"));
        let initial = run(&p, "first.yu", "7");
        assert_eq!(
            initial.stdout,
            format!("{first}\n").as_bytes(),
            "{initial:?}"
        );
        let (path, marker) = mark(&p);
        let out = run(&p, "second.yu", "true");
        assert_eq!(out.stdout, format!("{second}\n").as_bytes(), "{out:?}");
        assert_eq!(out, p.call(&["run", "second.yu"]));
        assert_eq!(path.metadata().unwrap().modified().unwrap(), marker);
    }
}

#[test]
fn an_imported_list_annotation_rejects_the_same_invalid_argument() {
    let p = library("pub f (xs:list int) = xs\n");
    assert_eq!(run(&p, "first.yu", "[1,2]").stdout, b"[1, 2]\n");
    let (path, marker) = mark(&p);
    let bad = run(&p, "bad.yu", "[false]");
    assert!(!bad.status.success() && bad.stdout.is_empty(), "{bad:?}");
    assert_eq!(bad, p.call(&["run", "bad.yu"]));
    assert!(
        String::from_utf8_lossy(&bad.stderr).contains("InconsistentTypes"),
        "{bad:?}"
    );
    assert_eq!(path.metadata().unwrap().modified().unwrap(), marker);
}

#[test]
fn installed_trees_follow_the_current_operator_selection_and_survive_a_cache_miss() {
    let p = Project::new();
    let ops = r#"pub infix (pairing) 2.0.0 2.0.1 = \a -> \b -> a * 10 + b
pub infix (attach) 3.0.0 3.0.1 = \a -> \b -> a + b
"#;
    p.install("ink", "1.0.0", ops);
    p.write(
        "theme/realm.toml",
        "[realm]\nname='theme'\nversion='1.0.0'\n",
    );
    p.write(
        "theme/colors.yu",
        "use local/ink/colors::* v1\npub value = 3 attach 2 pairing 1\n",
    );
    p.write("theme/leaf.yu", "pub answer = 6 * 7\n");
    let cached = |args: &[&str]| {
        let out = p
            .command()
            .env("YUAMI_CACHE", "on")
            .args(args)
            .output()
            .unwrap();
        assert!(out.status.success(), "{out:?}");
        out
    };
    cached(&["realm", "install", "theme"]);
    let mut dir = p.root().join("cache");
    if cfg!(target_os = "macos") {
        dir.push("Library/Caches");
    }
    let images: Vec<_> = fs::read_dir(dir.join("yulang/checked"))
        .unwrap()
        .map(|e| e.unwrap().path())
        .filter(|path| path.extension().is_some_and(|s| s == "yus"))
        .collect();
    assert!(!images.is_empty());
    p.write(
        "paper.yu",
        "use local/theme/colors::value\nuse local/theme/leaf::answer\nsay: (value, answer)\n",
    );
    let args = ["run", "paper.yu"];
    assert_eq!(cached(&args).stdout, b"(51, 42)\n");
    p.install("ink", "1.0.1", &ops.replace("2.0.0 2.0.1", "4.0.0 4.0.1"));
    let fresh = p.call(&args);
    assert_eq!(fresh.stdout, b"(24, 42)\n");
    assert_eq!(cached(&args), fresh);
    for path in images {
        fs::write(path, b"truncated").unwrap();
    }
    p.write(
        "other.yu",
        &fs::read_to_string(p.root().join("paper.yu")).unwrap(),
    );
    assert_eq!(cached(&["run", "other.yu"]), fresh);
}
