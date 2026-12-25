//! §6.5. A `cast` in a program of several modules applies where a `*`
//! import or an enclosing module shows it.
use super::linked::compare;
use std::{fs, path::Path};
use yu_core::effect::nominal::syntax::{Cause, Diagnostic, Prelude};

const IDS: &str = "our struct user_id { value: int }
our mk n = user_id { value: n }
our cast (x: user_id): int = x.value
";

fn private() -> String {
    IDS.replace("our cast", "cast")
}

fn project(files: &[(&str, &str)]) -> tempfile::TempDir {
    let root = tempfile::tempdir().unwrap();
    for (name, text) in files {
        let path = root.path().join(format!("{name}.yu"));
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(path, text).unwrap();
    }
    root
}

fn prints(main: &str, files: &[(&str, &str)], expected: &str) {
    let root = project(files);
    let entry = root.path().join("main.yu");
    let mut output = Vec::new();
    Prelude::standard()
        .unwrap()
        .compile_at(main.into(), Some(&entry), false)
        .unwrap_or_else(|e| panic!("{main}: {e:?}"))
        .run(&mut output, 200)
        .unwrap();
    assert_eq!(String::from_utf8(output).unwrap(), expected, "{main}");
}

fn refused(main: &str, files: &[(&str, &str)]) -> Diagnostic {
    let root = project(files);
    let entry = root.path().join("main.yu");
    match Prelude::standard()
        .unwrap()
        .compile_at(main.into(), Some(&entry), false)
    {
        Ok(_) => panic!("{main}"),
        Err(e) => e,
    }
}

#[test]
fn a_star_import_brings_the_public_conversions() {
    for ids in [IDS.to_owned(), IDS.replace("our cast", "pub cast")] {
        for main in [
            "use mod ids::*\nmy x: int = mk 4\nx.say",
            "mod ids;\nuse ids::*\nmy x: int = mk 4\nx.say",
            "use mod ids::*\nuse ids::*\nmy x: int = mk 4\nx.say",
            "use mod ids::*\nmy id(n: int): int = n\n(id (mk 4)).say",
        ] {
            prints(main, &[("ids", &ids)], "4\n");
        }
    }
    let inline = IDS.trim_end().replace('\n', "\n    ");
    let main = format!("mod ids:\n    {inline}\nuse ids::*\nmy x: int = mk 4\nx.say");
    prints(&main, &[], "4\n");
}

#[test]
fn other_imports_do_not_bring_a_conversion() {
    for main in [
        "use mod ids::{user_id, mk}\nmy x: int = mk 4",
        "mod ids;\nmy x: int = ids::mk 4",
    ] {
        assert_eq!(
            refused(main, &[("ids", IDS)]).cause,
            Cause::InconsistentTypes
        );
    }
    let main = "use mod ids::*\nmy x: int = mk 4";
    let issue = refused(main, &[("ids", &private())]);
    assert_eq!(issue.cause, Cause::InconsistentTypes);
}

#[test]
fn only_a_public_import_passes_a_conversion_on() {
    let main = "use mod mid::*\nmy x: int = make 4\nx.say";
    for word in ["pub", "our"] {
        let mid = format!("{word} use mod ids::*\nour make n = mk n\n");
        prints(main, &[("mid", &mid), ("mid/ids", IDS)], "4\n");
    }
    let mid = "use mod ids::*\nour make n = mk n\n";
    let issue = refused(main, &[("mid", mid), ("mid/ids", IDS)]);
    assert_eq!(issue.cause, Cause::InconsistentTypes);
}

#[test]
fn a_module_inside_sees_the_conversions_around_it() {
    let rule = "struct a { v: int }\ncast (x: a): int = x.v\n";
    let body = "our get(): int = a { v: 3 }\n";
    prints(
        &format!("{rule}mod m;\nm::get().say"),
        &[("m", body)],
        "3\n",
    );
    prints(&format!("{rule}mod m:\n    {body}m::get().say"), &[], "3\n");
    // An import of the entry is visible below the entry as well.
    prints(
        "use mod ids::*\nmod m;\nm::get().say",
        &[("ids", IDS), ("m", "our get(): int = mk 3\n")],
        "3\n",
    );
}

#[test]
fn a_module_inside_hides_the_same_conversion_around_it() {
    let ids = format!("{IDS}our raw(x: user_id): int = x\n");
    let own = "cast (x: user_id): int = x.value * 2\n";
    prints(
        &format!(
            "use mod ids::{{user_id, mk}}\n{own}my x: int = mk 4\nsay x\nsay: ids::raw (mk 4)"
        ),
        &[("ids", &ids)],
        "8\n4\n",
    );
    // An import into the inner module hides the outer rule as well.
    let m = "use band::ids::*\nour get(): int = mk 4\n";
    prints(
        &format!(
            "use mod ids::{{user_id, mk}}\n{own}mod m;\nsay: m::get()\nmy x: int = mk 4\nsay x"
        ),
        &[("ids", IDS), ("m", m)],
        "4\n8\n",
    );
    prints(
        "struct a { v: int }\ncast (x: a): int = x.v\nmod m:\n    cast (x: a): int = x.v + 1\n    \
         our get(): int = a { v: 1 }\n    mod deep:\n        our get(): int = a { v: 1 }\n\
         say: m::get()\nmy x: int = a { v: 1 }\nsay x",
        &[],
        "2\n1\n",
    );
}

// The annotation of a result and the body of a function belong to the
// module that wrote them, wherever the function is called.
#[test]
fn a_function_converts_by_the_rules_of_its_own_module() {
    let ids = private()
        + "our conv(x: user_id): int = x\n\
           our pick b: int = if b: mk 1 else: 2\n\
           our twice(n: int): int = n * 2\n\
           our inner n = twice (mk n)\n";
    let main = "mod ids;\n(ids::conv (ids::mk 7)).say\n(ids::pick true).say\n\
                (ids::pick false).say\n(ids::inner 5).say";
    prints(main, &[("ids", &ids)], "7\n1\n2\n10\n");
    // An argument is converted by the caller.
    let main = "mod ids;\nids::twice (ids::mk 1)";
    let issue = refused(main, &[("ids", &ids)]);
    assert_eq!(issue.cause, Cause::InconsistentTypes);
}

#[test]
fn a_callback_converts_by_the_rules_of_the_caller() {
    let hof = "our app(f: int -> int) = f 4\n";
    let main = "use mod ids::*\nmod hof;\nmy up n = mk n\n(hof::app up).say";
    prints(main, &[("ids", IDS), ("hof", hof)], "4\n");
    let ids = private() + "our up(n: int) = mk n\n";
    refused(
        "mod ids;\nmod hof;\nhof::app ids::up",
        &[("ids", &ids), ("hof", hof)],
    );
}

#[test]
fn a_conversion_body_reads_the_names_of_its_file() {
    let ids = "our struct user_id { value: int }
struct wrapped { id: user_id }
cast (x: wrapped): user_id = x.id
my k = 10
my raw(x: user_id): int = x.value + k
our mk n = user_id { value: n }
our cast (x: user_id): int = raw (wrapped { id: x })
";
    prints(
        "use mod ids::*\nmy k = 100\nmy x: int = mk 4\nx.say",
        &[("ids", ids)],
        "14\n",
    );
}

#[test]
fn an_imported_structure_is_a_target_of_a_conversion() {
    let shapes = "our struct a { v: int }
our struct b { w: int }
our ma n = a { v: n }
our cast (x: a): b = b { w: x.v + 1 }
our cast (n: int): a = a { v: n }
";
    for (body, expected) in [
        ("my f(x: b): int = x.w\n(f (ma 3)).say", "4\n"),
        ("my y: b = ma 3\ny.w.say", "4\n"),
        ("my f(n: int): b = ma n\n(f 3).w.say", "4\n"),
        ("struct h { b: b }\nmy y = h { b: ma 3 }\ny.b.w.say", "4\n"),
        ("my f(x: a): int = x.v\n(f 3).say", "3\n"),
    ] {
        let main = format!("use mod shapes::*\n{body}");
        prints(&main, &[("shapes", shapes)], expected);
    }
}

#[test]
fn two_visible_conversions_between_the_same_types_are_ambiguous() {
    let other = "use band::ids::{user_id}\nour cast (x: user_id): int = 0\n";
    for (main, files, at) in [
        (
            "use mod ids::*\nuse mod other::*\nsay 0",
            &[("ids", IDS), ("other", other)][..],
            "use mod other::*",
        ),
        (
            "use mod ids::*\ncast (x: user_id): int = 0\nsay 0",
            &[("ids", IDS)],
            "use mod ids::*",
        ),
    ] {
        let issue = refused(main, files);
        let Cause::Ambiguous(message) = &issue.cause else {
            panic!("{issue:?}")
        };
        assert!(message.ends_with("user_id -> int"), "{message}");
        assert!(issue.source.is_none());
        assert_eq!(&main[issue.range], at);
    }
    let twice = format!("{IDS}cast (x: user_id): int = 0\n");
    let issue = refused("mod ids;\nsay 0", &[("ids", &twice)]);
    assert_eq!(issue.cause, Cause::InvalidConstruction);
    assert_eq!(
        issue.source.unwrap().file_name(),
        Path::new("ids.yu").file_name()
    );
}

// A program with both a structure and a child module has no register
// program, whether or not it declares a conversion.
#[test]
fn both_runtimes_agree_on_the_conversions_of_a_linked_program() {
    let rules = "my mark = \"n\"\nour cast (n: int): str = mark + n.show\n";
    let local = "struct user_id { value: int }\ncast (x: user_id): int = x.value\n\
                 my mk n = user_id { value: n }\nmy pick b = if b: mk 1 else: 2\n";
    for (main, expected) in [
        (
            "use mod rules::*\nmy mark = 1\nmy s: str = 4\nsay s\nsay ([3, 1].show)".to_owned(),
            "n4\n[3, 1]\n",
        ),
        (
            "use mod rules::*\nmy f(s: str): str = s + \"!\"\nmy t: str = 5\nsay: f t".to_owned(),
            "n5!\n",
        ),
        (
            format!(
                "use std::time::*\n{local}my x: int = mk 4\nsay x\nmy f(n: int) = n + 1\nsay: f (mk 6)"
            ),
            "4\n7\n",
        ),
    ] {
        let root = project(&[("rules", rules)]);
        let entry = root.path().join("main.yu");
        let (output, result) = compare(&main, Some(&entry), 200);
        result.unwrap();
        assert_eq!(output, expected, "{main}");
    }
    prints(
        &format!("mod rules;\n{local}my x: int = pick true\nsay x\nmy y: int = pick false\nsay y"),
        &[("rules", rules)],
        "1\n2\n",
    );
}

#[test]
fn an_error_below_the_entry_names_its_file() {
    for m in [
        "our f(): int = a { v: 1 }\n",
        "cast (x: a): int = \"text\"\n",
        "cast (x: a): int = missing\n",
        "cast (x: missing): int = 1\n",
        "cast (x: a): missing = 1\n",
    ] {
        let m = format!("struct a {{ v: int }}\n{m}");
        let issue = refused("use mod ids::*\nmod m;\nsay 0", &[("ids", IDS), ("m", &m)]);
        let file = issue
            .source
            .as_ref()
            .unwrap_or_else(|| panic!("{m}: {issue:?}"));
        assert_eq!(file.file_name(), Path::new("m.yu").file_name());
        assert!(issue.range.end <= m.len(), "{m}: {issue:?}");
    }
}

#[test]
fn a_file_below_the_entry_can_settle_a_name_of_the_entry() {
    let warnings = |m: &str| {
        let root = project(&[("ids", IDS), ("m", m)]);
        let entry = root.path().join("main.yu");
        let main = "use mod ids::*\nmy c = true\nmy x = if c: mk 1 else: 2\nmod m;\nsay 0";
        Prelude::standard()
            .unwrap()
            .compile_at(main.into(), Some(&entry), false)
            .unwrap()
            .warnings()
            .len()
    };
    assert_eq!(warnings("our k = 1\n"), 1);
    assert_eq!(warnings("our k(): int = x\n"), 0);
}
