use super::*;

#[test]
fn nested_fields_share_the_ordered_guards_and_only_one_arm_runs() {
    // The host table keeps the program on the Script VM, including in replay.
    let src = r#"my h = std::io::float_rows::create()
std::io::float_rows::close h
struct pair {left:int,right:int}
struct row {key:int,body:pair,name:str}
my $checks = 0
for i in 0..<4:
    my r =
        if i == 0: row {key:0,body:pair {left:1,right:2},name:"first"}
        else if i == 1:
            &checks += 1
            row {key:i,body:pair {left:3,right:4},name:"middle"}
        else if i == 2: row {key:2,body:pair {left:5,right:6},name:"last"}
        else: row {key:3,body:pair {left:7,right:8},name:"end"}
    say (r.key,r.body.left,r.body.right,r.name)
say $checks"#;
    let mut script = Prelude::standard()
        .unwrap()
        .compile_script(src.into())
        .unwrap();
    let mut output = Vec::new();
    script.run(&mut output, 100).unwrap();
    assert_eq!(
        output,
        b"(0, 1, 2, first)\n(1, 3, 4, middle)\n(2, 5, 6, last)\n(3, 7, 8, end)\n1\n"
    );
    assert!(
        script
            .steps
            .read()
            .iter()
            .any(|s| matches!(s, Step::Select(batch) if batch.replay_row_shape() == Some((4, 3))))
    );
    let original = script
        .code
        .replay_assignments(&script.steps.read(), |i| {
            matches!(script.publish.get(i), Some(Event::Private))
        })
        .unwrap();
    script.steps = crate::recursive::branch::Tape::fixed(original);
    let mut plain = Vec::new();
    script.run(&mut plain, 100).unwrap();
    assert_eq!(plain, output);
}

#[test]
fn a_unit_field_does_not_hide_a_different_shape_in_another_arm() {
    let src = "my f b = if b: ((),1,2,3,4) else if true: (true,1,2,3,4) else: ((),1,2,3,4)\nsay (f false)";
    let script = Prelude::standard()
        .unwrap()
        .compile_script(src.into())
        .unwrap();
    let mut output = Vec::new();
    script.run(&mut output, 100).unwrap();
    assert_eq!(output, b"(true, 1, 2, 3, 4)\n");
}

#[test]
fn a_terminal_abort_still_runs_only_after_all_arms_miss() {
    let src = r#"my h = std::io::float_rows::create()
std::io::float_rows::close h
for i in 0..<4:
    my r =
        if i == 0: (1,2,3,4)
        else if i == 1: (5,6,7,8)
        else if i == 2: (9,10,11,12)
        else: builtin::abort "stop"
    say r"#;
    let script = Prelude::standard()
        .unwrap()
        .compile_script(src.into())
        .unwrap();
    assert!(
        script
            .steps
            .read()
            .iter()
            .any(|s| matches!(s, Step::Select(batch) if batch.replay_row_shape() == Some((4, 2))))
    );
    let mut output = Vec::new();
    assert!(matches!(script.run(&mut output,100), Err(RunError::Abort(msg)) if &*msg == "stop"));
    assert_eq!(output, b"(1, 2, 3, 4)\n(5, 6, 7, 8)\n(9, 10, 11, 12)\n");
}
