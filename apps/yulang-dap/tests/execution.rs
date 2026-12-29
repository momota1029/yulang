use std::path::Path;
use yu_core::effect::nominal::syntax::Prelude;

#[test]
fn debugging_preserves_loop_writes_and_recursive_results() {
    let lib = Prelude::standard().unwrap();
    let file = Path::new("main.yu");
    for (src, expected, visits) in [
        ("my a = b + 1\nmy b = 2\nsay a", "3\n", 0),
        (
            "my $x = 0\nfor i in 0..2:\n    &x = $x + 1\n    say $x",
            "1\n2\n3\n",
            3,
        ),
        (
            "my sum n = if n == 0: 0 else: n + sum (n - 1)\nsay: sum 4",
            "10\n",
            5,
        ),
    ] {
        let reference = lib.compile_cps_program_at(src.into(), Some(file)).unwrap();
        let image = lib.compile_debug_at(src.into(), file).unwrap();
        let mut out = Vec::new();
        let mut hits = 0;
        image
            .run(&mut out, 1024, &[], |step| {
                if let Some(stop) = step {
                    let frames = stop.frames();
                    let frame = &frames[0];
                    let vars = frame.variables();
                    if frame.name() == "sum" {
                        assert_eq!(vars["n"], (4 - hits).to_string());
                        assert_eq!(frames.len(), hits + 2);
                        hits += 1;
                    } else if src[stop.offset()..].starts_with("say $x") {
                        assert_eq!(vars["i"], hits.to_string());
                        hits += 1;
                        assert_eq!(vars["&x"], hits.to_string());
                    }
                }
                true
            })
            .unwrap();
        assert_eq!(hits, visits);
        assert_eq!(out, expected.as_bytes());
        assert_eq!(out, reference.run(1024).unwrap());
    }
}

#[test]
fn nested_calls_see_captured_values_and_shadow_outer_names() {
    let src = "my x = 99\nmy outer a =\n    my add x =\n        my x = x + 1\n        a + x\n    add 20\nsay: outer 21";
    let image = Prelude::standard()
        .unwrap()
        .compile_debug_at(src.into(), Path::new("nested.yu"))
        .unwrap();
    let mut out = Vec::new();
    let mut inner = Vec::new();
    image
        .run(&mut out, 1024, &[], |step| {
            if let Some(stop) = step {
                let frames = stop.frames();
                if frames[0].name() == "add" {
                    assert_eq!(frames.len(), 3);
                    assert_eq!(frames[1].variables()["a"], "21");
                    assert_eq!(frames[2].variables()["x"], "99");
                    let vars = frames[0].variables();
                    assert_eq!(vars["a"], "21");
                    inner.push(vars["x"].clone());
                }
            }
            true
        })
        .unwrap();
    assert_eq!(inner, ["20", "21"]);
    assert_eq!(out, b"42\n");
}

#[test]
fn linked_module_offsets_are_never_reported_in_the_entry_file() {
    let dir = tempfile::tempdir().unwrap();
    let file = dir.path().join("main.yu");
    std::fs::write(
        dir.path().join("values.yu"),
        "pub bump x =\n    my result = x + 1\n    result",
    )
    .unwrap();
    let src = "use mod values::*\nmy a = bump 41\nsay a";
    std::fs::write(&file, src).unwrap();
    let image = Prelude::standard()
        .unwrap()
        .compile_debug_at(src.into(), &file)
        .unwrap();
    let mut out = Vec::new();
    let mut lines = Vec::new();
    image
        .run(&mut out, 1024, &[], |step| {
            if let Some(stop) = step {
                lines.push(src[stop.offset()..].lines().next().unwrap());
                if lines.last() == Some(&"say a") {
                    assert_eq!(stop.frames()[0].variables()["a"], "42");
                }
            }
            true
        })
        .unwrap();
    assert_eq!(lines, ["my a = bump 41", "say a"]);
    assert_eq!(out, b"42\n");
}

#[test]
fn inspecting_constructor_fields_preserves_execution() {
    let src = r#"struct point {x:int,y:int}
struct pair(int,str)
my p = point {x:3,y:4}
my q = pair(5,"four")
my maybe = just p
say p.x
say q.1"#;
    let lib = Prelude::standard().unwrap();
    let file = Path::new("products.yu");
    let reference = lib.compile_cps_program_at(src.into(), Some(file)).unwrap();
    let image = lib.compile_debug_at(src.into(), file).unwrap();
    let mut out = Vec::new();
    let mut inspected = false;
    image
        .run(&mut out, 1024, &[], |step| {
            if let Some(stop) = step
                && src[stop.offset()..].starts_with("say p.x")
            {
                let vars = stop.frames()[0].bindings();
                let maybe = &vars["maybe"];
                assert_eq!(maybe.named_len(), 1);
                let payload = maybe.children(0..1);
                assert_eq!(payload[0].0, "payload");
                let point = &payload[0].1;
                assert_eq!((point.named_len(), point.indexed_len()), (2, 0));
                let fields = point.children(1..3);
                assert_eq!(fields.len(), 1);
                assert_eq!(fields[0].0, "y");
                assert_eq!(fields[0].1.preview(), "4");
                let pair = &vars["q"];
                assert_eq!((pair.named_len(), pair.indexed_len()), (0, 2));
                assert_eq!(pair.children(1..2)[0].1.preview(), r#""four""#);
                assert!(pair.children(5..10).is_empty());
                inspected = true;
            }
            true
        })
        .unwrap();
    assert!(inspected);
    assert_eq!(out, b"3\nfour\n");
    assert_eq!(out, reference.run(1024).unwrap());
}
