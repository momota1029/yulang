use super::*;
use Instr::*;

fn run<const TRACE: bool>(p: &Program, debug: bool, bytes: &[u8]) -> Vec<usize> {
    assert_eq!(p.graph.0.len(), p.code.len());
    let mut entries = Vec::new();
    let result = execute_with::<TRACE>(p, 256, &mut Report::default(), None, debug, |m| {
        entries.push(m.pc);
        true
    });
    assert_eq!(result.unwrap(), bytes);
    entries
}

#[test]
fn branch_keeps_its_argument_on_both_edges() {
    for (bit, expected) in [(false, &b"true\n"[..]), (true, &b"false\n"[..])] {
        let p = Program {
            code: vec![
                Not(0, Src::Bit(bit)),
                Unless(Src::Local(0), 3),
                Jump(4),
                Jump(4),
                Write(Src::Local(0), true),
                End,
            ],
            ..Program::default()
        }
        .link();
        let arm = if bit { 3 } else { 2 };
        assert_eq!(run::<false>(&p, false, expected), [0, arm, 4, 5]);
        assert_eq!(run::<true>(&p, false, expected), [0, 1, arm, 4, 5]);
        assert_eq!(run::<false>(&p, true, expected), [0, 1, arm, 4, 5]);
    }
}

#[test]
fn a_composed_successor_still_accepts_another_predecessor() {
    let p = Program {
        code: vec![
            Copy(0, Src::Bit(true)),
            Jump(3),
            Not(0, Src::Bit(true)),
            Unless(Src::Local(0), 5),
            Write(Src::Local(0), true),
            End,
        ],
        ..Program::default()
    }
    .link();
    assert_eq!(run::<false>(&p, false, b"true\n"), [0, 3, 4, 5]);
    assert_eq!(run::<true>(&p, false, b"true\n"), [0, 1, 3, 4, 5]);
}

#[test]
fn delimiter_restores_exactly_its_saved_prefix() {
    for (dst, expected) in [(1, &b"7\n8\n"[..]), (0, &b"8\n8\n"[..])] {
        let p = Program {
            handlers: vec![Handler {
                owner: None,
                arms: vec![],
                normal: 4,
            }],
            code: vec![
                Copy(0, Src::Small(7)),
                Enter(0, 1),
                Copy(dst, Src::Small(8)),
                Leave(Src::Local(dst)),
                Write(Src::Local(0), true),
                Write(Src::Local(1), true),
                End,
            ],
            ..Program::default()
        }
        .link();
        let entries = run::<false>(&p, false, expected);
        assert_eq!(entries.contains(&3), dst == 0);
        assert_eq!(run::<true>(&p, false, expected), [0, 1, 2, 3, 4, 5, 6]);
        assert_eq!(run::<false>(&p, true, expected), [0, 1, 2, 3, 4, 5, 6]);
    }
}

#[test]
fn caller_receives_a_general_value_without_exposing_a_temporary() {
    let p = Prelude::standard()
        .unwrap()
        .compile_cps_program_at(
            r#"my pair x = [x, x]
say: pair "hi""#
                .into(),
            None,
        )
        .unwrap()
        .0;
    let expected = execute::<true>(&p, 256, &mut Report::default(), None).unwrap();
    let observed = run::<true>(&p, false, &expected);
    let direct = run::<false>(&p, false, &expected);
    assert!(direct.iter().any(|&pc| matches!(
        p.graph.0[pc],
        Block::Bind(_, Def::Build(_), Next::Exit(Exit::Caller))
    ) && observed.contains(&(pc + 1))
        && !direct.contains(&(pc + 1))));
}

#[test]
fn failures_and_stops_never_run_the_successor() {
    let p = Program {
        code: vec![Copy(0, Src::Small(7)), Missing, End],
        ..Program::default()
    }
    .link();
    for debug in [false, true] {
        let mut seen = vec![];
        let result = execute_with::<false>(&p, 256, &mut Report::default(), None, debug, |m| {
            seen.push(m.pc);
            m.pc != 1
        });
        assert_eq!(result.unwrap(), b"");
        assert_eq!(seen, [0, 1]);
        assert_eq!(
            execute_with::<false>(&p, 256, &mut Report::default(), None, debug, |_| true),
            Err(Invalid)
        );
    }
}

#[test]
fn empty_and_invalid_entries_are_rejected() {
    for code in [
        vec![],
        vec![Jump(usize::MAX)],
        vec![Copy(0, Src::Unit), Jump(usize::MAX)],
    ] {
        let p = Program {
            code,
            ..Program::default()
        }
        .link();
        assert_eq!(
            execute::<false>(&p, 256, &mut Report::default(), None),
            Err(Invalid)
        );
    }
}

#[cfg(target_pointer_width = "64")]
#[test]
fn a_wide_jump_keeps_the_full_target() {
    let wide = u32::MAX as usize + 2;
    assert_eq!(Next::after(0, Some(&Jump(wide))), Next::Bind);
    assert_eq!(
        Next::after(0, Some(&Unless(Src::Local(0), wide))),
        Next::Bind
    );
    assert!(matches!(Block::lower(Jump(wide),None), Block::Jump(pc) if pc==wide));
}
