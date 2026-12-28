//! Decode the executable delimiter, its success edge and one clause.
//! No source literals, action length or resume count enter this pass.
use super::*;
use crate::effect::nominal::syntax::script::{Event as Publish, Script};
use std::collections::BTreeMap;

pub(super) struct Projection {
    pub sends: Vec<(Event, bool)>,
    pub target: Key,
    pub arm: Vec<Event>,
}

fn control(step: &Step) -> &Op {
    let Step::Handler(op) = step else {
        panic!("expected control instruction")
    };
    op
}

pub(super) fn read(script: &Script, keys: &[Key], writer: usize) -> Projection {
    let (steps, publish) = (&script.collector_steps(), &script.publish);
    let Op::Enter(code) = control(&steps[0]) else {
        panic!("no delimiter")
    };
    let [clause] = code.clauses.as_slice() else {
        panic!("expected one clause")
    };
    assert!(code.value.is_none() && code.out.is_none() && code.initial.is_empty());
    assert_eq!(clause.payload.is_some(), clause.operation == writer);
    assert_eq!(code.after + 1, steps.len());
    assert!(
        matches!(steps[code.after], Step::Eval(i) if matches!(publish[i],Publish::Root | Publish::ScalarRoot))
    );
    let finish = |pc| {
        assert!(matches!(
            control(&steps[pc]),
            Op::Finish {
                owner: 0,
                result: None
            }
        ))
    };
    finish(clause.entry - 1);
    finish(code.after - 1);
    assert!(matches!(control(&steps[clause.entry - 2]), Op::Yield(0)));
    let mut result = Projection {
        sends: vec![],
        target: keys[clause.operation],
        arm: vec![],
    };
    for (arm, range) in [
        (false, 1..clause.entry - 2),
        (true, clause.entry..code.after - 1),
    ] {
        let mut slots = BTreeMap::new();
        for pc in range {
            if let Step::Eval(slot) = steps[pc] {
                let text = script
                    .code
                    .image()
                    .sequence_text(slot, &slots)
                    .expect("literal output");
                match publish[slot] {
                    Publish::Private => (),
                    Publish::Write => {
                        // With no output clause the VM emits immediately.
                        // Project this as a write bypassing this delimiter.
                        assert_ne!(clause.operation, writer);
                        let write = Event::Send(keys[writer], Some(text.clone()));
                        if arm {
                            result.arm.push(write);
                        } else {
                            result.sends.push((write, true));
                        }
                    }
                    _ => panic!("unexpected publication at {pc}"),
                }
                assert!(slots.insert(slot, text).is_none());
                continue;
            }
            match control(&steps[pc]) {
                Op::Perform(q) => {
                    let write = q.host == Some(crate::recursive::branch::handlers::HostOp::Write);
                    assert_eq!(write, q.operation == writer);
                    assert_eq!(write, q.payload.is_some());
                    assert!(q.reply.is_none());
                    let event =
                        Event::Send(keys[q.operation], q.payload.map(|i| slots[&i].clone()));
                    if arm {
                        assert!(q.hidden.is_empty());
                        result.arm.push(event);
                    } else {
                        assert!(matches!(q.hidden.as_ref(), [] | [0]));
                        result.sends.push((event, !q.hidden.is_empty()));
                    }
                }
                Op::Resume {
                    owner: 0,
                    source: None,
                    between,
                    hidden,
                    answer: None,
                    dest: None,
                    wrap,
                    after: None,
                    args,
                } if arm && args.is_empty() && hidden.is_empty() && between.is_empty() => {
                    result.arm.push(Event::Resume(*wrap))
                }
                _ => panic!("unexpected command at {pc}"),
            }
        }
    }
    result
}
