//! Collision results are ordinary values, including in a host without a window.
#![cfg(feature = "syntax")]

use yu_core::effect::nominal::syntax::{
    Prelude,
    script::{Host, RunError},
};

fn run(source: &str) -> Result<String, RunError> {
    let script = Prelude::standard()
        .unwrap()
        .compile_script(
            format!(
                "use std::physics::*\nuse std::mark::drawing::*\n\
                 my room = arena(pt 0 0, pt 100 100, pt 0 0, 1)\n{source}"
            )
            .into(),
        )
        .unwrap();
    let mut output = Vec::new();
    script.run_with_host(&mut output, 1000, Host::Preview)?;
    Ok(String::from_utf8(output).unwrap())
}

#[test]
fn gravity_changes_velocity_before_position_and_resting_contacts_are_quiet() {
    let output = run(r#"
my box = arena(pt 10 10, pt 100 100, pt 0 32, 0.5)
my initial = [ball(pt 20 80, 5, pt 4 24)]
my first = advance box 0.25 initial
my b = first.bodies[0]
say "%{b.center.x} %{b.center.y} %{b.velocity.y}"
my second = advance box 0.25 first.bodies
my c = second.bodies[0]
say "%{c.center.y} %{c.velocity.x} %{c.velocity.y}"
my hit = second.impacts[0]
say "%{hit.a} %{hit.b} %{hit.position.x} %{hit.position.y} %{hit.speed}"
my $disks = [ball(pt 20 95, 5, pt 0 0)]
for _ in 0..<12:
    my step = advance box 0.125 $disks
    if builtin::length step.impacts > 0: say "extra impact"
    &disks = step.bodies
say $disks[0].center.y
say initial[0].center.y
"#)
    .unwrap();
    assert_eq!(
        output,
        "21.0 88.0 32.0\n95.0 4.0 -20.0\n0 -1 22.0 100.0 40.0\n95.0\n80.0\n"
    );
}

#[test]
fn equal_masses_exchange_normal_velocities_and_separating_overlap_only_moves() {
    let output = run(r#"
my left = ball(pt 40 20, 5, pt 8 4)
my right = ball(pt 52 22, 5, pt(-4,-4))
my step = advance room 0.25 [left,right]
for d in step.bodies:
    say "%{d.center.x} %{d.velocity.x} %{d.velocity.y}"
for hit in step.impacts:
    say "%{hit.a} %{hit.b} %{hit.speed} %{hit.position.x}"
my pair = [ball(pt 40 20,5,pt(-2,0)),ball(pt 48 20,5,pt 2 0)]
my quiet = advance room 0.25 pair
say: builtin::length quiet.impacts
say quiet.bodies[0].center.x
say quiet.bodies[1].velocity.x
"#)
    .unwrap();
    assert_eq!(
        output,
        "41.5 -4.0 4.0\n51.5 8.0 -4.0\n0 1 12.0 46.5\n0\n39.0\n2.0\n"
    );
}

#[test]
fn a_peg_is_fixed_in_either_order_and_center_ties_have_a_normal() {
    let output = run(r#"
my post = peg(pt 30 40,6)
my falling = ball(pt 30 39,4,pt 0 8)
for pair in [[post,falling],[falling,post]]:
    my step = advance room 0.125 pair
    my hit = step.impacts[0]
    my disk = step.bodies[hit.a]
    say "%{hit.a} %{hit.b} %{disk.center.y} %{disk.velocity.y} %{step.bodies[hit.b].center.y}"
my rest = advance room 0.125 [post,ball(post.center,4,pt 0 0)]
say rest.bodies[1].center.x
say: builtin::length rest.impacts
"#)
    .unwrap();
    assert_eq!(output, "1 0 30.0 -8.0 40.0\n0 1 30.0 -8.0 40.0\n40.0\n0\n");
}

#[test]
fn a_zero_step_is_an_identity_and_invalid_steps_or_geometry_are_rejected() {
    assert_eq!(
        run(r#"
my pause = advance room 0 [ball(pt 5 5,5,pt(-4,-6))]
say pause.bodies[0].velocity.x
say: builtin::length pause.impacts
"#)
        .unwrap(),
        "-4.0\n0\n"
    );
    for (expr, detail) in [
        ("advance room (-0.25) []", "seconds"),
        ("advance room 0.1 [peg(pt 5 5,0)]", "positive radius"),
        ("advance room 0.1 [ball(pt 5 5,60,pt 0 0)]", "fit inside"),
        (
            "advance(arena(pt 0 0,pt 9 9,pt 0 0,1.5),0.1,[])",
            "restitution",
        ),
    ] {
        assert!(
            matches!(run(expr), Err(RunError::Abort(msg)) if msg.contains(detail)),
            "{expr}"
        );
    }
}

#[test]
fn shared_gravity_cannot_dampen_a_free_fall_collision_or_a_ceiling_hit() {
    let output = run(r#"
my box = arena(pt 0 0, pt 100 100, pt 0 32, 1)
my pair = [ball(pt 50 20,5,pt 0 4), ball(pt 50 30.5,5,pt 0 0)]
my step = advance box 0.125 pair
for b in step.bodies:
    say b.velocity.y
for hit in step.impacts:
    say "%{hit.position.y} %{hit.speed}"
my rising = ball(pt 50 5.5,5,pt(0,-8))
my ceiling = advance box 0.125 [rising]
say ceiling.bodies[0].velocity.y
say: builtin::length ceiling.impacts
my under = advance box 0.125 [ball(pt 50 60.5,5,pt(0,-8)), peg(pt 50 50,5)]
say under.bodies[0].velocity.y
say: builtin::length under.impacts
my above = advance box 0.125 [ball(pt 50 40,5,pt 0 0), peg(pt 50 50,5)]
say above.bodies[0].velocity.y
say: builtin::length above.impacts
"#)
    .unwrap();
    assert_eq!(output, "4.0\n8.0\n26.0 4.0\n4.0\n1\n4.0\n1\n0.0\n0\n");
}

#[test]
fn fixed_steps_keep_intermediate_peg_and_wall_hits_in_order() {
    let output = run(r#"
my disks = [ball(pt 20 50,5,pt 320 0), peg(pt 50 50,5)]
my pause = advance_steps room 0.015625 0 disks
say pause.bodies[0].center.x
say: builtin::length pause.impacts
my frame = advance_steps room 0.015625 12 pause.bodies
for hit in frame.impacts:
    say "%{hit.b} %{hit.position.x} %{hit.speed}"
say frame.bodies[0].center.x
say frame.bodies[0].velocity.x
"#)
    .unwrap();
    assert_eq!(output, "20.0\n0\n1 45.0 320.0\n-1 0.0 320.0\n10.0\n320.0\n");
    assert!(
        matches!(run("advance_steps room 0.01 (-1) []"), Err(RunError::Abort(msg)) if msg.contains("step count"))
    );
    assert!(
        matches!(run("advance_steps room (-0.01) 0 []"), Err(RunError::Abort(msg)) if msg.contains("seconds"))
    );
}

#[test]
fn nested_worlds_keep_separate_disks_and_each_step_returns_only_its_own_impacts() {
    let output = run(r#"
my initial = [ball(pt 10 10,5,pt(-40,-40))]
my final = simulate room 0.125 initial:
    my hits = step_world 2
    for hit in hits:
        say "%{hit.a} %{hit.b} %{hit.position.x} %{hit.position.y} %{hit.speed}"
    my quiet = step_world 0
    say: builtin::length quiet
    my inner = simulate room 0.125 initial:
        set_body 0: peg(pt 75 80,3)
        body_at 0
    say "%{inner.center.x} %{inner.radius} %{inner.fixed}"
    step_world 1
    body_at 0
say "%{final.center.x} %{final.center.y} %{final.velocity.x} %{final.velocity.y} %{final.fixed}"
say initial[0].velocity.x
"#)
    .unwrap();
    assert_eq!(
        output,
        "0 -1 0.0 5.0 40.0\n0 -1 5.0 0.0 40.0\n0\n75.0 3.0 true\n15.0 15.0 40.0 40.0 false\n-40.0\n"
    );
}
