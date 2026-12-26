use super::*;
mod insertion;

fn compare(session: &mut Incremental, source: &str) -> String {
    let (script, types) = session.inspect_script(source.into()).unwrap();
    let (batch, expected) = Prelude::standard()
        .unwrap()
        .inspect_script(source.into())
        .unwrap();
    assert_eq!(types, expected);
    compare_images(&script, &batch);
    for depth in [0, 1, 4, 32] {
        let mut a = Vec::new();
        let mut b = Vec::new();
        let observed = script.run(&mut a, depth);
        let expected = batch.run(&mut b, depth);
        assert_eq!(format!("{observed:?}"), format!("{expected:?}"));
        assert_eq!(a, b);
    }
    let mut output = Vec::new();
    script.run(&mut output, 32).unwrap();
    String::from_utf8(output).unwrap()
}

fn compare_images(script: &Script, batch: &Script) {
    assert_eq!(
        serde_json::to_vec(script.code.image()).unwrap(),
        serde_json::to_vec(batch.code.image()).unwrap()
    );
}

#[test]
fn recursive_code_changes_but_its_peer_can_be_reused() {
    let mut session = Incremental::default();
    let src = "our down x = if x == 0: 1 else: down (x - 1)\nour other x = if x == 0: 8 else: other (x - 1)\nsay (down 3)\nsay (other 3)";
    assert_eq!(compare(&mut session, src), "1\n8\n");
    let edited = src.replace("0: 1", "0: 9");
    assert_eq!(compare(&mut session, &edited), "9\n8\n");
    let stats = session.stats();
    assert_eq!((stats.generated_objects, stats.reused_objects), (1, 1));
    assert_eq!(stats.generated_bodies, 1, "{stats:?}");
    assert!(stats.reused_bodies >= 2);
    let swapped = edited.replace("say (down 3)\nsay (other 3)", "say (other 3)\nsay (down 3)");
    assert_eq!(compare(&mut session, &swapped), "8\n9\n");
    assert_eq!(session.stats().reused_objects, 2);
}

#[test]
fn change_call_target_and_environment() {
    let mut session = Incremental::default();
    let source = "our left x = 1\nour right x = 2\nour walk x = if x == 0: left x else: walk (x - 1)\nsay (walk 2)";
    assert_eq!(compare(&mut session, source), "1\n");
    let edited = source.replace("0: left", "0: right");
    assert_eq!(compare(&mut session, &edited), "2\n");
    assert_eq!(session.stats().reused_objects, 2);
    let more = format!("our inserted y = y\n{edited}");
    assert_eq!(compare(&mut session, &more), "2\n");
    assert_eq!(session.stats().reused_objects, 0);
    assert!(
        session
            .inspect_script(more.replace("right x = 2", "right x = missing").into())
            .is_err()
    );
    assert_eq!(compare(&mut session, &more), "2\n");
    assert_eq!(session.stats().generated_bodies, 0);
    assert_eq!(session.stats().reused_objects, 4);
}

#[test]
fn changing_the_binder_invalidates_an_identical_rhs() {
    let mut session = Incremental::default();
    let src = "our copy original = original\nsay (copy 7)";
    assert_eq!(compare(&mut session, src), "7\n");
    for bad in [
        src.replacen("copy original", "copy other", 1),
        format!("our copy a = false\n{src}"),
    ] {
        let actual = session.inspect_script(bad.clone().into()).err().unwrap();
        let expected = Prelude::standard()
            .unwrap()
            .inspect_script(bad.into())
            .err()
            .unwrap();
        assert_eq!(format!("{actual:?}"), format!("{expected:?}"));
    }
    assert_eq!(compare(&mut session, src), "7\n");
    assert_eq!(session.stats().reused_objects, 1);
}

#[test]
fn captures_types_and_live_effects() {
    let mut session = Incremental::default();
    for v in ["3", "5", "false", "true"] {
        let src = format!("my x = {v}\nsay x\nsay x");
        assert_eq!(compare(&mut session, &src), format!("{v}\n{v}\n"));
    }
    let source = "act ask:\n    our get: () -> int\nsay (catch (ask::get() + 1): ask::get(), k -> k 1 + k 2)";
    assert_eq!(compare(&mut session, source), "5\n");
    assert_eq!(compare(&mut session, &source.replace("k 2", "k 4")), "7\n");
}

#[test]
#[ignore = "paired code generation measurement"]
fn paired_codegen() {
    use std::{fmt::Write, time::Instant};
    let mut src = String::from("our leaf x = 1\n");
    for i in 0..1023 {
        writeln!(src, "our f{i} x = leaf x").unwrap();
    }
    src.push_str("say (f1022 0)");
    let inputs: [Arc<str>; 2] = [src.clone().into(), src.replacen(" = 1", " = 2", 1).into()];
    let mut base = Incremental::default();
    let mut edit = Incremental::default();
    for i in 0..6 {
        let src = &inputs[i % 2];
        let run = |session: &mut Incremental, reuse| {
            let start = Instant::now();
            let pair = session.inspect(src.clone(), reuse).unwrap();
            (start.elapsed().as_micros(), pair)
        };
        let ((a, (x, xt)), (b, (y, yt))) = if i % 2 == 0 {
            (run(&mut base, false), run(&mut edit, true))
        } else {
            let second = run(&mut edit, true);
            (run(&mut base, false), second)
        };
        assert_eq!(xt, yt);
        assert_eq!(xt.len(), 1024);
        compare_images(&x, &y);
        let (mut u, mut v) = (Vec::new(), Vec::new());
        assert_eq!(x.run(&mut u, 256).unwrap(), y.run(&mut v, 256).unwrap());
        assert_eq!(u, v);
        assert_eq!(v, format!("{}\n", i % 2 + 1).as_bytes());
        if i > 0 {
            assert_eq!(base.stats().reused, 1023);
            assert_eq!(edit.stats().reused, 1023);
            assert_eq!(edit.stats().reused_objects, 1023);
        }
        println!("pair {i} inference_us={a} code_us={b} {:?}", edit.stats());
    }
}

#[test]
fn scalar_header_edits_invalidate_argument_and_result_constraints() {
    let mut session = Incremental::default();
    let source = "my down x = if x == 0: 1 else: down (x-1)\nsay (down 3)\nsay [1,2]";
    for param in ["x", "(x:int)", "(x:int):int", "(x:int)", "x"] {
        let edited = source.replace("down x =", &format!("down {param} ="));
        assert_eq!(compare(&mut session, &edited), "1\n[1, 2]\n");
        assert_eq!(session.stats().reused_objects, 0);
        assert_eq!(
            compare(&mut session, &edited.replace("down 3", "down 2")),
            "1\n[1, 2]\n"
        );
        assert!(session.stats().reused_objects > 0);
    }
}
