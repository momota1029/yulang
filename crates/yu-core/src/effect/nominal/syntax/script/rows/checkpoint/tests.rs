use super::*;
use std::cell::Cell;

thread_local! {
    static COUNTS: Cell<(usize, usize)> = const { Cell::new((0, 0)) };
}

pub(super) fn recorded() {
    let (save, hit) = COUNTS.get();
    COUNTS.set((save + 1, hit));
}

pub(super) fn restored() {
    let (save, hit) = COUNTS.get();
    COUNTS.set((save, hit + 1));
}

const SHIFT: &str = "my $p:list any=[..(1..3),(4,5),true]
for i in 0..2: &p[i] = $p[i+1]
$p";

#[test]
fn a_loop_collects_shapes_with_the_same_linked_headers() {
    let lib = Prelude::standard().unwrap();
    let source = format!("use std::bioc::missing::*\n{SHIFT}");
    let (image, _) = lib.inspect_at(source.into(), None).unwrap();
    assert_eq!(COUNTS.take(), (1, 1));
    let values = image.run(&mut Vec::new(), 4096).unwrap();
    assert_eq!(values.last().unwrap(), "[2, 3, (4, 5), (4, 5), true]");
}

#[test]
fn collecting_does_not_run_an_initializer_or_publish_pending_schemes_early() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("main.yu");
    std::fs::write(
        dir.path().join("late.yu"),
        "pub echo x = x\npub bump x = x+seed\nmy seed = {say 33; 1+2}\n",
    )
    .unwrap();
    let source = format!("use mod late::*\n{SHIFT}\nsay: echo (bump 4)");
    let image = Prelude::standard()
        .unwrap()
        .compile_at(source.into(), Some(&path), false)
        .unwrap();
    assert_eq!(COUNTS.take(), (1, 1));
    let mut out = Vec::new();
    image.run(&mut out, 4096).unwrap();
    assert_eq!(out, b"33\n7\n");
}

#[test]
fn ordinary_inputs_and_user_casts_do_not_save_layout_headers() {
    let lib = Prelude::standard().unwrap();
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("main.yu");
    std::fs::write(dir.path().join("tools.yu"), "pub echo x = x").unwrap();
    for body in [
        "say 1".to_owned(),
        "my $sum=0\nfor i in 0..2: &sum = $sum + i\nsay $sum".to_owned(),
        "my $i=1\nsay $i".to_owned(),
        "for i in 0..2: say i".to_owned(),
        format!("struct user_id {{raw:int}}\ncast(x:user_id): int = x.raw\n{SHIFT}"),
    ] {
        let source = format!("use mod tools::*\n{body}");
        let image = lib.compile_at(source.into(), Some(&path), false).unwrap();
        assert_eq!(COUNTS.take(), (0, 0), "{body}");
        image.run(&mut Vec::new(), 4096).unwrap();
    }
}

#[test]
fn a_linked_run_collects_once_and_keeps_the_location_of_a_later_error() {
    let lib = Prelude::standard().unwrap();
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("main.yu");
    std::fs::write(dir.path().join("tools.yu"), "pub echo x = x").unwrap();
    let source = format!("use mod tools::*\n{SHIFT}\nsay: echo 7");
    RunInput::standard(&source.clone().into(), Some(&path), true, true)
        .unwrap()
        .execute(|target| {
            let mut out = Vec::new();
            match target {
                RunTarget::Registers(program) => out = program.run(4096).unwrap(),
                RunTarget::Script(image, _) => {
                    image.run(&mut out, 4096).unwrap();
                }
            }
            assert_eq!(out, b"7\n");
            Ok(Vec::new())
        })
        .unwrap();
    assert_eq!(COUNTS.take(), (1, 1));

    let broken = format!("{source}\nunknown_value");
    let err = lib
        .compile_at(broken.clone().into(), Some(&path), false)
        .err()
        .unwrap();
    assert_eq!(COUNTS.take(), (1, 1));
    assert_eq!(&broken[err.range], "unknown_value");
    assert_eq!(err.cause, Cause::Unknown("unknown_value".into()));
}
