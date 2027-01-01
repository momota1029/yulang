use super::*;

#[test]
fn different_releases_define_distinct_nominal_types() {
    let p = Project::new();
    let source = "pub struct color { value:int }\npub make n = color {value:n}\npub rgb (c:color) = c.value\n";
    p.install("theme", "1.9.0", source);
    p.install("theme", "1.10.0", source);
    let mixed = "use local/theme/colors::make as build_color v1.9.0\nuse local/theme/colors::rgb as read_rgb v1.10.0\nsay: read_rgb (build_color 42)\n";
    p.write("main.yu", mixed);
    p.fails(&["run", "main.yu"], "type shape `local/theme@1.9.0/colors::color` is not compatible with required shape `local/theme@1.10.0/colors::color`");
    p.write("main.yu", &mixed.replace("v1.9.0", "v1.10.0"));
    assert_eq!(p.ok(&["run", "main.yu"]), "42\n");
}

#[test]
fn current_realm_uses_its_own_root_and_pub_surface_once() {
    let p = Project::new();
    p.write("realm.toml", "[realm]\nname = \"work\"\n");
    p.write(
        "tools/helper.yu",
        "say \"init\"\nour private_value = 7\npub answer = 42\npub other = 3\n",
    );
    p.write("bridge.yu", "pub use realm/tools/helper::answer as again\n");
    p.write(
        "docs/paper.yu",
        r#"mod helper:
    pub answer = 1
use realm/tools/helper::{answer, other as extra}
use realm/bridge::again
say (answer, extra, again, helper::answer)
"#,
    );
    assert_eq!(p.ok(&["run", "docs/paper.yu"]), "init\n(42, 3, 42, 1)\n");
    p.write(
        "docs/paper.yu",
        "use realm/tools/helper::private_value\nsay private_value\n",
    );
    p.fails(&["run", "docs/paper.yu"], "private_value");
    p.write("bridge.yu", "our use realm/tools/helper::answer as again\n");
    p.write("docs/paper.yu", "use realm/bridge::again\nsay again\n");
    p.fails(&["run", "docs/paper.yu"], "again");
    p.write(
        "docs/paper.yu",
        "use realm/tools/helper::*\nsay private_value\n",
    );
    p.fails(&["run", "docs/paper.yu"], "private_value");
}

#[test]
fn an_explicit_realm_path_does_not_capture_a_lexical_module() {
    let p = Project::new();
    p.write(
        "main.yu",
        "mod helper:\n    pub answer = 1\nuse realm/helper::answer\nsay answer\n",
    );
    p.fails(&["run", "main.yu"], "helper.yu");
    p.write("helper.yu", "pub answer = 42\n");
    assert_eq!(p.ok(&["run", "main.yu"]), "42\n");
    p.write("helper.yu", "pub answer = secret\n");
    p.write(
        "main.yu",
        "my secret = 7\nuse realm/helper::answer\nsay answer\n",
    );
    p.fails(&["check", "main.yu"], "secret");
}

#[test]
fn self_alias_is_not_a_cross_band_cycle_and_mod_is_not_a_band() {
    let p = Project::new();
    p.write("main.yu","pub x = 12\nmod child:\n    use realm/main::x as y\n    pub result = y\nsay child::result\n");
    assert_eq!(p.ok(&["run", "main.yu"]), "12\n");
    p.write(
        "main.yu",
        "use realm/helper::answer\npub x = 1\nsay answer\n",
    );
    p.write("helper.yu", "use realm/main::x\npub answer = x\n");
    p.fails(&["run", "main.yu"], "Cycle");
    p.write("helper.yu", "pub answer = 12\n");
    for src in [
        "mod helper;\nuse realm/helper::answer",
        "use realm/helper::answer\nmod helper;",
    ] {
        p.write("main.yu", src);
        p.fails(&["check", "main.yu"], "child module");
    }
}

#[test]
fn local_and_current_routes_do_not_mix_roots() {
    let p = Project::new();
    p.write(
        "libsrc/realm.toml",
        "[realm]\nname = \"group/theme\"\nversion = \"1.2.3\"\n",
    );
    p.write("libsrc/inner.yu", "pub x = 20\n");
    p.write("libsrc/shared.yu", "pub y = 22\n");
    p.write(
        "libsrc/tools/colors.yu",
        "use realm/inner::x\nuse realm/shared::y\npub answer = x + y\n",
    );
    p.ok(&["realm", "install", "libsrc"]);
    p.write("inner.yu", "pub x = 1\n");
    p.write(
        "main.yu",
        "use local/group/theme/tools/colors::answer v1\nsay answer\n",
    );
    assert_eq!(p.ok(&["run", "main.yu"]), "42\n");
}

#[test]
fn selecting_an_enum_glob_starts_in_its_band() {
    let p = Project::new();
    let colors = "pub enum color:\n    c int\n    z\n";
    p.install("theme", "1.9.12", colors);
    p.write("colors.yu", colors);
    for header in [
        "use realm/colors::color::*",
        "use local/theme/colors::color::* v1.9",
        "use local/theme/colors::color as shade v1\nuse shade::*",
    ] {
        p.write(
            "paper.yu",
            &format!("{header}\nsay: case c 3:\n    c n -> n\n    z -> 0\n"),
        );
        assert_eq!(p.ok(&["run", "paper.yu"]), "3\n");
    }
}

#[test]
fn binding_power_and_implementation_follow_the_same_selected_release() {
    let p = Project::new();
    let weak = r#"pub infix (pairing) 2.0.0 2.0.1 = \a -> \b -> a * 10 + b
pub infix (attach) 3.0.0 3.0.1 = \a -> \b -> a + b
"#;
    let strong = weak
        .replace("2.0.0 2.0.1", "4.0.0 4.0.1")
        .replace("10", "100");
    let main =
        "use local/theme/colors::{pairing as connect, attach} v1\nsay: 1 connect 2 attach 3\n";
    p.install("theme", "1.0.0", weak);
    p.write("paper.yu", main);
    assert_eq!(p.ok(&["run", "--lock", "paper.yu"]), "15\n");
    p.install("theme", "1.0.1", &strong);
    p.ok(&["check", "paper.yu"]);
    assert_eq!(p.ok(&["run", "paper.yu"]), "15\n");
    p.ok(&["lock", "--update", "paper.yu"]);
    assert_eq!(p.ok(&["run", "paper.yu"]), "105\n");
    p.write("ops.yu", weak);
    p.write(
        "paper.yu",
        &main
            .replace("local/theme/colors", "realm/ops")
            .replace(" v1", ""),
    );
    assert_eq!(p.ok(&["run", "paper.yu"]), "15\n");
}

#[test]
fn a_header_in_an_imported_file_uses_the_entrys_lock() {
    let p = Project::new();
    let ops = r#"pub infix (pairing) 2.0.0 2.0.1 = \a -> \b -> a * 10 + b
pub infix (attach) 3.0.0 3.0.1 = \a -> \b -> a + b
"#;
    p.install("theme", "1.0.0", ops);
    p.write(
        "shared.yu",
        "use local/theme/colors::* v1\npub value = 3 attach 2 pairing 1\n",
    );
    p.write("paper.yu", "use realm/shared::value\nsay value\n");
    p.write("trial.yu", "mod shared;\nsay shared::value\n");
    p.ok(&["lock", "paper.yu"]);
    p.install("theme", "1.0.1", &ops.replace("2.0.0 2.0.1", "4.0.0 4.0.1"));
    assert_eq!(p.ok(&["run", "paper.yu"]), "51\n");
    assert_eq!(p.ok(&["run", "trial.yu"]), "24\n");
    p.ok(&["lock", "--update", "paper.yu"]);
    assert_eq!(p.ok(&["run", "paper.yu"]), "24\n");
}

#[test]
fn widening_is_transitive_but_does_not_leak_a_private_origin() {
    let p = Project::new();
    p.write("impls.yu", "our value = 42\npub use value\n");
    p.write("bridge.yu", "pub use realm/impls::value\n");
    p.write("paper.yu", "use realm/bridge::value\nsay value\n");
    assert_eq!(p.ok(&["run", "paper.yu"]), "42\n");
    p.write("impls.yu", "my value = 42\npub use value\n");
    p.fails(&["run", "paper.yu"], "value");
    p.write(
        "impls.yu",
        "our mod hidden:\n    pub value = 42\npub use hidden::value\n",
    );
    assert_eq!(p.ok(&["run", "paper.yu"]), "42\n");
    p.write("paper.yu", "use realm/impls::hidden::value\nsay value\n");
    p.fails(&["run", "paper.yu"], "hidden");
}

#[test]
fn an_installed_band_can_use_the_shared_standard_library() {
    let p = Project::new();
    p.install(
        "theme",
        "1.9.2",
        "use std::stats::*\npub palette = mean [1,2]\n",
    );
    p.write("paper.yu", PAPER);
    assert_eq!(p.ok(&["run", "--lock", "paper.yu"]), "1.5\n");
}

#[test]
fn only_public_conversions_cross_bands_including_reexports() {
    let p = Project::new();
    let rule = "my mark = \"n\"\nour cast (n: int): str = mark + n.show\n";
    let main = "use realm/rules::*\nmy s: str = 4\nsay s\n";
    p.write("rules.yu", rule);
    p.write("main.yu", main);
    p.fails(&["run", "main.yu"], "type mismatch");
    p.write("rules.yu", &rule.replace("our cast", "pub cast"));
    assert_eq!(p.ok(&["run", "main.yu"]), "n4\n");
    p.write("main.yu", &main.replace("rules", "bridge"));
    p.write("bridge.yu", "our use realm/rules::*\n");
    p.fails(&["run", "main.yu"], "type mismatch");
    p.write("bridge.yu", "pub use realm/rules::*\n");
    assert_eq!(p.ok(&["run", "main.yu"]), "n4\n");
}

#[test]
fn an_embedded_chapter_and_its_import_share_the_public_route_and_pin() {
    let p = Project::new();
    let chapter = "build/theme/colors/intro.yu";
    let book = |import: &str, path: &str| {
        format!(
            "use std::yumark::format::*\nuse std::yumark::html::*\n{import}\
             say ((html {{tag:0,}}).render (manuscript::get()))\n...\n\\embed {path}\n"
        )
    };
    p.write(chapter, "emit (manuscript::get())\n...\nfirst\n");
    p.install("theme", "1.9.12", "pub mod intro;\n");
    p.write("paper.yu", &book("", "local/theme/colors::intro v1.9"));
    assert_eq!(p.ok(&["run", "--lock", "paper.yu"]), "<p>first</p>\n");
    let saved = p.lock();
    p.write(chapter, "emit (manuscript::get())\n...\nsecond\n");
    p.install("theme", "1.9.13", "pub mod intro;\n");
    p.write(
        "paper.yu",
        &book("use local/theme/colors::intro as part v1.9\n", "part"),
    );
    assert_eq!(p.ok(&["run", "paper.yu"]), "<p>first</p>\n");
    assert_eq!(p.lock(), saved);
    p.write("trial.yu", &book("", "realm/build/theme/colors::intro"));
    assert_eq!(p.ok(&["run", "trial.yu"]), "<p>second</p>\n");
    p.install("theme", "2.0.0", "our mod intro;\n");
    for text in [
        book("", "local/theme/colors::intro v2"),
        book("use local/theme/colors::intro v2\n", "intro"),
    ] {
        p.write("paper.yu", &text);
        p.fails(&["run", "paper.yu"], "intro");
        assert_eq!(p.lock(), saved);
    }
}

#[test]
fn a_declaration_without_a_keyword_stays_in_its_band() {
    let p = Project::new();
    p.write("realm.toml", "[realm]\nname = \"work\"\n");
    p.write(
        "shapes.yu",
        "struct point { x:int }\nmod inner:\n    pub n = 1\npub make n = point {x:n}\n",
    );
    p.write(
        "main.yu",
        "mod shapes;\nsay ((shapes::point {x:3,}).x, shapes::inner::n)\n",
    );
    assert_eq!(p.ok(&["run", "main.yu"]), "(3, 1)\n");
    p.write("main.yu", "use realm/shapes::make\nsay (make 3).x\n");
    assert_eq!(p.ok(&["run", "main.yu"]), "3\n");
    for (import, name) in [("point", "point"), ("inner::n", "inner")] {
        p.write("main.yu", &format!("use realm/shapes::{import}\nsay 1\n"));
        p.fails(&["run", "main.yu"], name);
    }
}

#[test]
fn use_mod_declares_the_module_but_keeps_the_opened_names() {
    let p = Project::new();
    p.write("leaf.yu", "our n = 1\n");
    p.write("outer.yu", "use mod leaf::*\nour m = n + 1\n");
    p.write("main.yu", "mod outer;\nsay (outer::m, outer::leaf::n)\n");
    assert_eq!(p.ok(&["run", "main.yu"]), "(2, 1)\n");
    p.write("main.yu", "mod outer;\nsay outer::n\n");
    p.fails(&["run", "main.yu"], "Unknown(\"n\")");
    p.write("outer.yu", "my use mod leaf::*\nour m = n + 1\n");
    p.write("main.yu", "mod outer;\nsay outer::leaf::n\n");
    p.fails(&["run", "main.yu"], "Unknown(\"leaf\")");
}

#[test]
fn every_kind_of_public_declaration_leaves_its_band() {
    let p = Project::new();
    p.write("realm.toml", "[realm]\nname = \"work\"\n");
    let rules = |keyword: &str| {
        format!(
            "{keyword}infix (~) 5.0.0 5.0.1 = \\a -> \\b -> a + b
{keyword}struct point {{ x:int }}
{keyword}enum side = left | right
{keyword}type meters = int
{keyword}act ask:
    pub get: () -> int
{keyword}error bad:
    x
{keyword}mod inner:
    pub n = 4
"
        )
    };
    for (import, body, expected, missing) in [
        ("point", "say (point {x:1,}).x", "1", "point"),
        (
            "side",
            "say (case side::left:\n    side::left -> 2\n    _ -> 0)",
            "2",
            "side",
        ),
        ("meters", "my d: meters = 3\nsay d", "3", "meters"),
        (
            "ask",
            "say (catch ask::get():\n    ask::get(), k -> k 5\n    v -> v)",
            "5",
            "ask",
        ),
        ("bad", "say (bad::wrap: 6)", "ok 6", "bad"),
        ("bad as worse", "say (worse::wrap: 7)", "ok 7", "bad"),
        ("inner::n", "say n", "4", "inner"),
        ("(~)", "say (4 ~ 4)", "8", "~"),
    ] {
        p.write("main.yu", &format!("use realm/rules::{import}\n{body}\n"));
        p.write("rules.yu", &rules("pub "));
        assert_eq!(
            p.ok(&["run", "main.yu"]),
            format!("{expected}\n"),
            "{import}"
        );
        for keyword in ["our ", "", "my "] {
            p.write("rules.yu", &rules(keyword));
            p.fails(&["run", "main.yu"], missing);
        }
    }
}

#[test]
fn an_act_exports_its_public_members_but_not_its_band_members() {
    let p = Project::new();
    let effect = r#"pub act ask:
    pub get: () -> int
    our hidden: () -> int
    our run(x: [_] _) = catch x:
        ask::get(), k -> k 7
    pub open_run(x: [_] _) = catch x:
        ask::get(), k -> k 8
    our helper(x,y) = x+y
    pub open_helper(x,y) = x+y
pub use ask as exposed
pub handle() = catch ask::hidden():
    ask::hidden(), k -> k 6
"#;
    p.write("ops.yu", effect);

    for family in ["ask", "exposed"] {
        let import = format!("use realm/ops::{family} as q\n");
        for (body, expected) in [
            (
                "our f(): [q] int = q::get()\nsay: catch f():\n    q::get(), k -> k 3",
                "3\n",
            ),
            ("say: (q::get()).open_run", "8\n"),
            ("say: q::open_run: q::get()", "8\n"),
            ("say: q::open_helper(2,3)", "5\n"),
        ] {
            p.write("paper.yu", &format!("{import}{body}\n"));
            assert_eq!(p.ok(&["run", "paper.yu"]), expected, "{family}: {body}");
        }
        for (body, hint) in [
            (
                "say: catch q::hidden():\n    q::hidden(), k -> k 3",
                "Unknown(\"hidden\")",
            ),
            (
                "say: catch q::get():\n    q::get(), k -> k 3\n    q::hidden(), k -> k 4",
                "Unknown(\"hidden\")",
            ),
            ("say: q::run: q::get()", "run"),
            ("say: (q::get()).run", "run"),
            ("say: q::helper(2,3)", "helper"),
        ] {
            p.write("paper.yu", &format!("{import}{body}\n"));
            p.fails(&["check", "paper.yu"], hint);
            p.fails(&["run", "paper.yu"], hint);
        }
    }
    p.write("paper.yu", "use realm/ops::handle\nsay: handle()\n");
    assert_eq!(p.ok(&["run", "paper.yu"]), "6\n");
    // A child module of the same band still sees every 'our' member.
    p.write("paper.yu", "mod ops;\nuse ops::ask as q\nsay: catch q::hidden():\n    q::hidden(), k -> k 4\nsay: (q::get()).run\nsay: q::helper(2,3)\n");
    assert_eq!(p.ok(&["run", "paper.yu"]), "4\n7\n5\n");
}

#[test]
fn a_public_reexport_does_not_widen_the_original_operations() {
    let p = Project::new();
    p.write(
        "ops.yu",
        "our act ask:\n    pub get: () -> int\n    our hidden: () -> int\npub use ask as exposed\n",
    );
    p.write("paper.yu", "use realm/ops::ask as q\nsay 1\n");
    p.fails(&["check", "paper.yu"], "Unknown(\"ask\")");
    p.write(
        "paper.yu",
        "use realm/ops::exposed as q\nsay: catch q::get():\n    q::get(), k -> k 3\n",
    );
    assert_eq!(p.ok(&["run", "paper.yu"]), "3\n");
    p.write(
        "paper.yu",
        "use realm/ops::exposed as q\nsay: catch q::hidden():\n    q::hidden(), k -> k 3\n",
    );
    p.fails(&["check", "paper.yu"], "Unknown(\"hidden\")");
}

#[test]
fn installed_versions_keep_distinct_act_identities_and_member_visibility() {
    let p = Project::new();
    let effect = "pub act ask:\n    pub get: () -> int\n    our hidden: () -> int\n";
    p.install("theme", "1.9.0", effect);
    p.install("theme", "1.10.0", effect);
    let imports =
        "use local/theme/colors::ask as q1 v1.9.0\nuse local/theme/colors::ask as q2 v1.10.0\n";
    let handled = "our f() = catch q1::get() + q2::get():\n    q1::get(), k -> k 10\nsay: catch f():\n    q2::get(), k -> k 2\n";
    p.write("paper.yu", &format!("{imports}{handled}"));
    assert_eq!(p.ok(&["run", "paper.yu"]), "12\n");
    for name in ["q1", "q2"] {
        p.write(
            "paper.yu",
            &format!("{imports}say: catch {name}::hidden():\n    {name}::hidden(), k -> k 3\n"),
        );
        p.fails(&["check", "paper.yu"], "Unknown(\"hidden\")");
    }
}

#[test]
fn an_unimported_entry_act_is_not_a_global_name_in_a_band() {
    let p = Project::new();
    p.write("ops.yu", "pub f() = ask::get()\n");
    p.write("paper.yu", "pub act ask:\n    pub get: () -> int\nuse realm/ops::f\nsay: catch f():\n    ask::get(), k -> k 3\n");
    p.fails(&["check", "paper.yu"], "ask");
}

#[test]
fn a_hidden_method_does_not_compete_with_a_public_method_or_field() {
    let p = Project::new();
    p.write(
        "blocked.yu",
        "pub act blocked:\n    pub get: () -> int\n    our run(x: [_] _) = catch x:\n        blocked::get(), k -> k 4\npub use blocked as exposed\n",
    );
    p.write(
        "open.yu",
        "pub act opened:\n    pub get: () -> int\n    pub run(x: [_] _) = catch x:\n        opened::get(), k -> k 5\npub use opened as exposed\n",
    );
    p.write(
        "paper.yu",
        "use realm/blocked::exposed as a\nuse realm/open::exposed as b\nsay: catch (a::get() + b::get()).run:\n    a::get(), k -> k 2\n",
    );
    assert_eq!(p.ok(&["run", "paper.yu"]), "7\n");
    p.write(
        "paper.yu",
        "use realm/blocked::exposed as a\nmy item={run:7,}\nsay: item.run\n",
    );
    assert_eq!(p.ok(&["run", "paper.yu"]), "7\n");
    p.write(
        "paper.yu",
        "use realm/blocked::exposed as a\nrole Runner 'a:\n    our a.run: int\nimpl int: Runner:\n    our x.run = x+1\nsay: (7).run\n",
    );
    assert_eq!(p.ok(&["run", "paper.yu"]), "8\n");
}

#[test]
fn a_hidden_operation_still_counts_toward_parent_coverage() {
    let p = Project::new();
    p.write(
        "ops.yu",
        "pub act box:\n    pub get: () -> int\n    our peek: () -> int\npub settle(f: () -> [box] _) = catch f():\n    box::get(), k -> 3\n    box::peek(), k -> 4\n",
    );
    let source = r#"use realm/ops::box as q
use realm/ops::settle
my only(f: () -> [q] _) = catch f(): q::get(), k -> 1
my read() = q::get()
our hit() = only read
our direct() = catch read(): q::get(), k -> 5
our result() = settle hit
say: result()
"#;
    p.write("main.yu", source);
    assert_eq!(
        p.ok(&["check", "--types-full", "main.yu"]),
        "hit: () -> [box] int\ndirect: () -> int\nresult: () -> int\n"
    );
    assert_eq!(p.ok(&["run", "main.yu"]), "1\n");
    for (bad, hint) in [
        (
            source.replace("our hit() = only read", "our hit(): [] int = only read"),
            "InconsistentTypes",
        ),
        (
            source.replace(
                "my only(f: () -> [q] _) = catch f(): q::get(), k -> 1",
                "my only(f: () -> [q] _) = catch f():\n    q::get(), k -> 1\n    q::peek(), k -> 2",
            ),
            "Unknown(\"peek\")",
        ),
        (
            source.replace("say: result()", "say: q::peek()"),
            "Unknown(\"peek\")",
        ),
    ] {
        p.write("main.yu", &bad);
        p.fails(&["check", "--types-full", "main.yu"], hint);
        p.fails(&["run", "main.yu"], hint);
    }
}

#[test]
fn a_written_binding_premise_names_a_role_in_its_own_band() {
    let p = Project::new();
    let library = include_str!("../fixtures/role-premise-library.yu");
    let source = "use realm/ops::marker as token\nour get(x: 'a) =\n    where 'a: secret\n    x.readout\nsay: get 1\n";
    let start = source.find(": secret").unwrap() + 1;
    let diagnostic = format!(
        "main.yu:{start}..{}: Unknown(\"secret\")",
        start + " secret".len()
    );
    for keyword in ["our ", "my ", ""] {
        p.write(
            "ops.yu",
            &library.replacen("our role", &format!("{keyword}role"), 1),
        );
        for entry in [
            source.to_owned(),
            source.replace("x.readout", "8"),
            source.replace("say: get 1", "say 11"),
        ] {
            p.write("main.yu", &entry);
            for cmd in ["check", "run"] {
                p.fails(&[cmd, "main.yu"], &diagnostic);
            }
        }
        // Applying a public binding does not spell its private premise again.
        p.write("main.yu", "use realm/ops::inside as call\nsay: call 1\n");
        assert_eq!(p.ok(&["run", "main.yu"]), "7\n");
    }
    p.write("ops.yu", &library.replacen("our role", "pub role", 1));
    p.write("main.yu", source);
    assert_eq!(p.ok(&["run", "main.yu"]), "7\n");
    p.write("main.yu", include_str!("../fixtures/role-premise-child.yu"));
    assert_eq!(p.ok(&["run", "main.yu"]), "7\n");
    p.write("main.yu", &source.replace("'a: secret", "'a: absent"));
    p.fails(&["check", "main.yu"], "Unknown(\"absent\")");

    // A same-spelled hidden int-only role cannot replace standard Display
    // on bool, but the very same clause in the library still names its role.
    let display = library.replace("secret", "Display");
    let outside = source
        .replace("secret", "Display")
        .replace("x.readout", "8")
        .replace("get 1", "get true");
    p.write("ops.yu", &display);
    p.write("main.yu", &outside);
    assert_eq!(p.ok(&["run", "main.yu"]), "8\n");
    let (_, same_band) = outside.split_once('\n').unwrap();
    p.write("main.yu", &(display + same_band));
    p.fails(&["run", "main.yu"], "Unknown(\"Display\")");
}

#[test]
fn implicit_method_selection_skips_roles_hidden_at_the_written_name() {
    let p = Project::new();
    let library = include_str!("../fixtures/role-premise-library.yu");
    p.write("ops.yu", library);
    let caller = "use realm/ops::marker\nour get x = x.readout\n";
    // A hidden role cannot displace a structural field from an inferred use.
    p.write(
        "main.yu",
        &(caller.to_owned() + "my item = {readout: 91,}\nsay: get item\n"),
    );
    assert_eq!(p.ok(&["run", "main.yu"]), "91\n");
    let other =
        "our role Other 'a:\n    pub a.readout: int\nimpl Other int:\n    our x.readout = 19\n";
    p.write("main.yu", &(caller.to_owned() + other + "say: get 1\n"));
    assert_eq!(p.ok(&["run", "main.yu"]), "19\n");
    // The very same spelling in the library's body still selects its dictionary.
    p.write("main.yu", "use realm/ops::inside\nsay: inside 1\n");
    assert_eq!(p.ok(&["run", "main.yu"]), "7\n");
}

#[test]
fn hidden_index_does_not_replace_an_open_standard_list_index() {
    use yu_core::effect::nominal::syntax::Prelude;

    let p = Project::new();
    let file = p.root().join("main.yu");
    let library = "our role Index 'container 'key:\n    type value\n    pub container.index: 'key -> value\nimpl Index int int:\n    type value = int\n    our x.index i = 77\npub marker = 1\n";
    let std = include_str!("../../../../lib/std/prelude.yu");
    let prelude = Prelude::load(format!("{std}\npub use std::list::*").into()).unwrap();

    for source in [
        "our at xs = xs.index 0\nat [42]",
        "our at xs = xs[0]\nat [42]",
    ] {
        let source = format!("use realm/ops::marker\n{source}\n");
        p.write("main.yu", &source);
        for library in ["pub marker = 1\n", library] {
            p.write("ops.yu", library);
            let script = prelude
                .compile_at(source.clone().into(), Some(&file), false)
                .unwrap();
            assert_eq!(
                script.run(&mut Vec::new(), 128).unwrap().last().unwrap(),
                "42"
            );
        }
    }

    for expr in ["(1).index(0)", "(1)[0]"] {
        let source = format!("use realm/ops::marker\n{expr}\n");
        p.write("main.yu", &source);
        p.write("ops.yu", library);
        assert!(
            prelude
                .compile_at(source.clone().into(), Some(&file), false)
                .is_err()
        );
        p.write("ops.yu", &library.replacen("our role", "pub role", 1));
        let script = prelude
            .compile_at(source.into(), Some(&file), false)
            .unwrap();
        assert_eq!(
            script.run(&mut Vec::new(), 128).unwrap().last().unwrap(),
            "77"
        );
    }
}
