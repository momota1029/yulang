//! §2, §5. An `act` and an `error` belong to the module that declares them,
//! and their operations belong to the companion of the same name.
use std::fs;
use yu_core::effect::nominal::syntax::{Cause, Diagnostic, Prelude, script::Script};

const ASK: &str = "our act ask:\n    our get: () -> int\n";
const BAD: &str = "our error bad:\n    oops int\n    gone\n";

/// A module's file, named by its path from the entry.
pub type Files<'a> = &'a [(&'a str, &'a str)];

pub fn compile(main: &str, files: Files) -> Result<Script, Diagnostic> {
    let root = tempfile::tempdir().unwrap();
    for (name, source) in files {
        let path = root.path().join(format!("{name}.yu"));
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(path, source).unwrap();
    }
    Prelude::standard()
        .unwrap()
        .compile_at(main.into(), Some(&root.path().join("main.yu")), false)
}

pub fn prints(main: &str, files: Files, expected: &str) {
    let mut output = Vec::new();
    compile(main, files)
        .unwrap_or_else(|e| panic!("{main}: {e:?}"))
        .run(&mut output, 2_000)
        .unwrap_or_else(|e| panic!("{main}: {e:?}"));
    assert_eq!(String::from_utf8(output).unwrap(), expected, "{main}");
}

pub fn refused(main: &str, files: Files) -> Cause {
    match compile(main, files) {
        Ok(_) => panic!("accepted: {main}"),
        Err(e) => e.cause,
    }
}

/// The same child as an indented module and as a file.
pub fn both(child: &str, main: &str, expected: &str) {
    let body = child.trim_end().replace('\n', "\n    ");
    prints(&format!("mod o:\n    {body}\n{main}"), &[], expected);
    prints(&format!("mod o;\n{main}"), &[("o", child)], expected);
}

fn answer(name: &str, body: &str) -> String {
    format!("say: catch {body}:\n    {name}::get(), k -> k 3\n")
}

fn recover(name: &str, body: &str) -> String {
    format!("say: catch {body}:\n    {name}::oops n, _ -> n\n    {name}::gone(), _ -> 0\n")
}

#[test]
fn an_act_of_a_child_module_is_raised_and_handled_across_modules() {
    let raise = format!("{ASK}our f() = ask::get() + 1\n");
    for (child, main, expected) in [
        (raise.clone(), answer("o::ask", "o::f()"), "4\n"),
        (ASK.into(), answer("o::ask", "o::ask::get() + 1"), "4\n"),
        (
            raise.clone(),
            "use o::ask\n".to_string() + &answer("ask", "ask::get() + 1"),
            "4\n",
        ),
        (
            raise.clone(),
            "use o::ask as q\n".to_string() + &answer("q", "o::f()"),
            "4\n",
        ),
        (
            raise.clone(),
            "use o::*\n".to_string() + &answer("ask", "f()"),
            "4\n",
        ),
        (
            ASK.into(),
            "my f(): [o::ask] int = o::ask::get() + 1\n".to_string() + &answer("o::ask", "f()"),
            "4\n",
        ),
        (
            format!("{ASK}our run(x: [_] _) = catch x:\n    ask::get(), k -> run: k 5\n"),
            "say: o::run: o::ask::get() + 1\n".into(),
            "6\n",
        ),
        (
            "our act st 'a:\n    our get: () -> 'a\nour f() = st::get() + 1\n".into(),
            answer("o::st", "o::f()"),
            "4\n",
        ),
        (
            "our struct b { v: int }\nour act ask:\n    our get: () -> b\n\
             our f() = (ask::get()).v\n"
                .into(),
            "say: catch o::f():\n    o::ask::get(), k -> k (o::b { v: 3 })\n".into(),
            "3\n",
        ),
    ] {
        both(&child, &main, expected);
    }
}

#[test]
fn an_error_of_a_child_module_is_raised_and_handled_across_modules() {
    let raise = format!("{BAD}our f(): [bad] int = fail bad::oops 3\n");
    let packet = "    result::ok _ -> 0\n    result::err e -> case e:\n        \
                  o::bad::oops n -> n\n        o::bad::gone -> 9\n";
    for (child, main, expected) in [
        (raise.clone(), recover("o::bad", "o::f()"), "3\n"),
        (BAD.into(), recover("o::bad", "fail o::bad::oops 3"), "3\n"),
        (BAD.into(), recover("o::bad", "fail o::bad::gone"), "0\n"),
        (
            BAD.into(),
            recover("o::bad", "(o::bad::oops 3).throw"),
            "3\n",
        ),
        (
            raise.clone(),
            "use o::bad as q\n".to_string() + &recover("q", "fail q::oops 3"),
            "3\n",
        ),
        (
            raise.clone(),
            "use o::*\n".to_string() + &recover("bad", "f()"),
            "3\n",
        ),
        (
            raise.clone(),
            format!("my r = o::bad::wrap: o::f()\nsay: case r:\n{packet}"),
            "3\n",
        ),
        (
            format!("{raise}our g() = bad::wrap: f()\n"),
            format!("say: case o::g():\n{packet}"),
            "3\n",
        ),
        (
            BAD.into(),
            "my g(x: o::bad): int = 4\nmy h(x: result int o::bad): int = 5\n\
             my v = o::bad::oops 1\nsay: (g v, h (result::ok 1))\n"
                .into(),
            "(4, 5)\n",
        ),
    ] {
        both(&child, &main, expected);
    }
}

#[test]
fn an_error_wraps_an_error_of_another_module() {
    let child = format!("{BAD}our f(): int = fail bad::oops 3\n");
    for (header, name) in [("", "o::bad"), ("use o::bad as q\n", "q")] {
        both(
            &child,
            &format!(
                "{header}error worse:\n    bad from {name}\n    w int\n\
                 my r = worse::wrap: o::f()\nsay r.debug\n"
            ),
            "result::err worse::bad(bad::oops 3)\n",
        );
    }
    assert_eq!(
        refused(
            "mod o;\nerror worse:\n    bad from o::nope\nsay 1",
            &[("o", BAD)]
        ),
        Cause::Unknown("nope".into())
    );
}

#[test]
fn a_shown_error_has_the_short_name_of_its_declaration() {
    // The same as for a structure and an enum.
    for head in ["error", "enum"] {
        both(
            &format!("our {head} bad derives Eq, Debug:\n    oops int\n    gone\n"),
            "my v = o::bad::oops 3\nsay v.debug\nsay: v == o::bad::oops 3\n\
             say: v == o::bad::oops 4\n",
            "bad::oops 3\ntrue\nfalse\n",
        );
    }
}

#[test]
fn a_type_shows_the_path_of_an_effect_only_where_its_name_is_shared() {
    let child = format!("{ASK}{BAD}our f() = ask::get() + 1\nour e(): int = fail bad::oops 1\n");
    let body = child.trim_end().replace('\n', "\n    ");
    let types = |entry: &str| {
        let source = format!("mod o:\n    {body}\n{entry}our g() = o::f()\nour h() = o::e()\n");
        let (_, types) = Prelude::standard()
            .unwrap()
            .inspect_script(source.into())
            .unwrap();
        ["g", "h"].map(|name| {
            let (_, ty) = types.iter().find(|(n, _)| n == name).unwrap();
            ty.clone().unwrap()
        })
    };
    assert_eq!(types(""), ["() -> [ask] int", "() -> [o::bad] int"]);
    assert_eq!(types(ASK), ["() -> [o::ask] int", "() -> [o::bad] int"]);
}

#[test]
fn a_child_module_sees_an_effect_of_the_modules_around_it() {
    let own = format!("{}{}", ASK.replace("our act", "act"), &BAD[4..]);
    for (child, main) in [
        ("our f() = ask::get() + 1", answer("ask", "o::f()")),
        ("our f() = fail bad::oops 4", recover("bad", "o::f()")),
    ] {
        // The declaration may come before or after the child.
        both(child, &format!("{own}{main}"), "4\n");
        prints(&format!("{own}mod o;\n{main}"), &[("o", child)], "4\n");
    }
    prints(
        &format!("mod q;\nmod o;\n{}", answer("q::ask", "o::f()")),
        &[
            ("q", ASK),
            ("o", "use band::q::ask\nmod p;\nour f() = p::f()"),
            ("o/p", "our f() = ask::get() + 1"),
        ],
        "4\n",
    );
}

#[test]
fn acts_of_two_modules_are_different_effects() {
    let child = format!(
        "{ASK}our f() = ask::get() + 1\nour run(x: [_] _) = catch x:\n    ask::get(), k -> run: k 5\n"
    );
    // The handler of the child leaves the act of the entry to the outer one.
    both(
        &child,
        &format!(
            "{ASK}my g() = o::run: o::f() * ask::get()\n{}",
            answer("ask", "g()")
        ),
        "18\n",
    );
    both(
        &format!("{ASK}our run() = catch ask::get() + 1:\n    ask::get(), k -> k 5\n"),
        &format!("{ASK}say: o::run()\n"),
        "6\n",
    );
    let bads = format!("mod o;\n{BAD}my v = o::bad::oops 3\n");
    for rest in [
        "my f(x: bad) = 1\nsay: f v",
        "say: case v:\n    bad::oops n -> n\n    _ -> 0",
    ] {
        let script = compile(&format!("{bads}{rest}"), &[("o", BAD)]);
        assert!(script.is_err(), "{rest}");
    }
}

#[test]
fn a_module_exports_an_effect_that_it_imports() {
    let main = |name: &str| format!("mod o;\n{}", answer(name, &format!("{name}::get() + 1")));
    for (outer, name) in [
        ("mod p;\nour use p::ask", "o::ask"),
        ("mod p;\nour use p::ask as q", "o::q"),
        ("mod p;\nour use p::*", "o::ask"),
        ("our mod p;", "o::p::ask"),
    ] {
        prints(&main(name), &[("o", outer), ("o/p", ASK)], "4\n");
    }
    prints(
        &main("o::q"),
        &[("o", &format!("{ASK}our use ask as q"))],
        "4\n",
    );
    // The module's own declaration wins over the one that `*` opens.
    let other = "our act ask:\n    our hey: () -> int\n";
    prints(
        &main("o::ask"),
        &[
            ("o", &format!("mod p;\nour use p::*\n{ASK}")),
            ("o/p", other),
        ],
        "4\n",
    );
    prints(
        &format!("mod o;\nuse o::*\n{ASK}{}", answer("ask", "ask::get() + 1")),
        &[("o", other)],
        "4\n",
    );
    assert_eq!(
        refused(&main("o::p::ask"), &[("o", "my mod p;"), ("o/p", ASK)]),
        Cause::Unknown("p".into())
    );
}

#[test]
fn an_effect_shares_its_name_with_a_value_and_a_module() {
    let child = format!("{ASK}our ask() = ask::get() * 2\n");
    both(&child, &answer("o::ask", "o::ask() + 1"), "7\n");
    both(
        &child,
        &format!("use o::ask\n{}", answer("ask", "ask() + 1")),
        "7\n",
    );
    both(
        &format!("{ASK}our mod ask:\n    our two = 2\n"),
        &answer("o::ask", "o::ask::get() + o::ask::two"),
        "5\n",
    );
}

#[test]
fn a_private_effect_is_handled_only_by_its_module() {
    let child = format!(
        "{}our f() = ask::get() + 1\nour run(x: [_] _) = catch x:\n    ask::get(), k -> run: k 5\n",
        ASK.replacen("our ", "my ", 1)
    );
    both(&child, "say: o::run: o::f()\n", "6\n");
    let bad = BAD.replacen("our ", "my ", 1);
    for (main, file, name) in [
        (answer("o::ask", "o::f()"), child.as_str(), "ask"),
        ("my g(x: o::bad): int = 4\nsay 1".to_string(), &bad, "bad"),
    ] {
        assert_eq!(
            refused(&format!("mod o;\n{main}"), &[("o", file)]),
            Cause::Unknown(name.into())
        );
    }
}

#[test]
fn an_effect_name_must_belong_to_one_declaration() {
    let files: Files = &[("o", ASK), ("p", ASK), ("q", BAD), ("r", BAD)];
    let open = "mod o;\nmod p;\nmod q;\nmod r;\nuse o::*\nuse p::*\nuse q::*\nuse r::*\n";
    // Two modules opened with `*` conflict only where the name is used.
    prints(&format!("{open}say 1"), files, "1\n");
    for (rest, name) in [
        (answer("ask", "ask::get() + 1"), "ask"),
        ("my f(x: [ask] _) = x\nsay 1".into(), "ask"),
        ("my f(x: bad) = 1\nsay 1".into(), "bad"),
        (recover("bad", "1"), "bad"),
    ] {
        assert_eq!(
            refused(&format!("{open}{rest}"), files),
            Cause::Ambiguous(name.into())
        );
    }
    for (main, name) in [
        (format!("mod o;\nuse o::ask\n{ASK}say 1"), "ask"),
        (format!("mod q;\nuse q::bad\n{BAD}say 1"), "bad"),
        (
            "mod o;\nmod p;\nuse o::ask\nuse p::ask\nsay 1".into(),
            "ask",
        ),
    ] {
        assert_eq!(refused(&main, files), Cause::Duplicate(name.into()));
    }
    assert_eq!(
        refused(
            "mod o;\nsay 1",
            &[("o", &format!("{ASK}error ask:\n    x\n"))]
        ),
        Cause::Duplicate("ask".into())
    );
}

#[test]
fn an_unknown_effect_name_is_reported() {
    for (main, name) in [
        ("use o::nope\nsay 1".to_string(), "nope"),
        ("say: o::ask::nope()".into(), "nope"),
        (
            "say: catch 1:\n    o::ask::nope(), k -> k 1\n".into(),
            "nope",
        ),
        (
            "use o::* without ask\n".to_string() + &answer("ask", "1"),
            "ask",
        ),
    ] {
        assert_eq!(
            refused(&format!("mod o;\n{main}"), &[("o", ASK)]),
            Cause::Unknown(name.into()),
            "{main}"
        );
    }
}

#[test]
fn a_missing_or_ambiguous_effect_member_is_rejected_in_unused_functions() {
    let library: Files = &[("o", ASK)];
    for (header, name, span) in [
        ("mod o;\n", "o::ask", "o"),
        ("mod o;\nuse o::ask as q\n", "q", "q"),
    ] {
        let body = format!("{header}our f()={name}::nope()");
        let dormant = format!("{body}\nsay 1");
        let called = format!("{body}\nsay: f()");
        let issue = compile(&called, library).err().unwrap();
        let start = body.rfind(&format!("{name}::nope")).unwrap();
        assert_eq!(issue.cause, Cause::Unknown("nope".into()));
        assert_eq!(issue.range, start..start + span.len());
        let dormant_issue = compile(&dormant, library).err().unwrap();
        assert_eq!(dormant_issue.cause, issue.cause);
        assert_eq!(dormant_issue.range, issue.range);
        prints(
            &format!("{header}{}", answer(name, &format!("{name}::get()"))),
            library,
            "3\n",
        );
    }
    let files: Files = &[("o", ASK), ("p", ASK)];
    let open = "mod o;\nmod p;\nuse o::*\nuse p::*\n";
    prints(&format!("{open}say 1"), files, "1\n");
    let body = format!("{open}our f()=ask::get()");
    let called = format!("{body}\nsay: f()");
    let dormant = format!("{body}\nsay 1");
    let issue = compile(&called, files).err().unwrap();
    assert_eq!(issue.cause, Cause::Ambiguous("ask".into()));
    let start = body.rfind("ask::get").unwrap();
    assert_eq!(issue.range, start..start + 3);
    let dormant_issue = compile(&dormant, files).err().unwrap();
    assert_eq!(dormant_issue.cause, issue.cause);
    assert_eq!(dormant_issue.range, issue.range);
}

#[test]
fn effect_visibility_is_checked_before_cps_lowering() {
    use yu_core::effect::nominal::syntax::script::cps::Error;
    let root = tempfile::tempdir().unwrap();
    let file = root.path().join("main.yu");
    let lib = Prelude::standard().unwrap();
    let source = "use realm/ops::ask as q\nsay: catch q::hidden():\n    q::hidden(), k -> k 4\n";
    fs::write(
        root.path().join("ops.yu"),
        "pub act ask:\n    pub get: () -> int\n    our hidden: () -> int\n",
    )
    .unwrap();
    fs::write(&file, source).unwrap();
    let Err(Error::Script(issue)) = lib.compile_cps_program_at(source.into(), Some(&file)) else {
        panic!("an out-of-band operation must be rejected before CPS selection");
    };
    assert_eq!(issue.cause, Cause::Unknown("hidden".into()));
}

#[test]
fn wrap_retains_the_resolved_error_family_in_its_success_type() {
    // Use the same written annotation in an indented or a file module.
    for (header, annotation, handler) in [
        ("", "o::bad", "o::bad"),
        ("use o::bad\n", "bad", "bad"),
        ("use o::bad as q\n", "q", "q"),
        ("use o::bad as q\n", "o::bad", "q"),
        ("use o::bad as q\n", "q", "o::bad"),
    ] {
        let src = format!("{header}my r:result int {annotation}={handler}::wrap: 7\nsay r\n");
        both(BAD, &src, "ok 7\n");
    }
    let shadow = "error bad:\n    gone\nmod o:\n    our error bad:\n        gone\n    our inspect(x:result int bad):int=17\n";
    prints(
        &format!("{shadow}say: o::inspect (o::bad::wrap: 7)\n"),
        &[],
        "17\n",
    );
    assert_eq!(
        refused(&format!("{shadow}say: o::inspect (bad::wrap: 7)\n"), &[]),
        Cause::InconsistentTypes,
    );
    for annotation in ["p::bad", "q"] {
        assert_eq!(
            refused(
                &format!(
                    "mod o;\nmod p;\nuse p::bad as q\nmy r:result int {annotation}=o::bad::wrap: 7\nsay r\n"
                ),
                &[("o", BAD), ("p", BAD)],
            ),
            Cause::InconsistentTypes,
        );
    }
}
