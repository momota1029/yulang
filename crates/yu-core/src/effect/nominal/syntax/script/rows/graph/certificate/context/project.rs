//! Project only linear value blocks and sums of wrapped resumptions.
//! Read the PC, register numbers and scalar instructions from the
//! checked image, independently of the source expression.
use crate::effect::nominal::syntax::script::{Event, Script};
use crate::recursive::branch::{Image, Program, Step, handlers::Op};
type Key = (u64, u64);

pub(super) fn script(s: &Script, keys: &[Key]) -> (String, String) {
    let (steps, publish) = (&s.collector_steps(), &s.publish);
    let Step::Handler(op) = &steps[0] else {
        panic!("missing delimiter")
    };
    let Op::Enter(h) = op.as_ref() else {
        panic!("missing handler")
    };
    let [Step::Eval(root)] = &steps[h.after..] else {
        panic!("expected one root")
    };
    assert!(matches!(publish[*root], Event::Root | Event::ScalarRoot));
    let image = s.code.image();
    assert_eq!(
        image.scalar_block(*root).unwrap(),
        [format!(".read {}", h.out.unwrap())]
    );
    let mut arg = Vec::new();
    for step in &steps[1..] {
        match step {
            Step::Handler(op) => match op.as_ref() {
                Op::Yield(0) => break,
                Op::Perform(q)
                    if q.hidden.is_empty() && q.payload.is_none() && q.host.is_none() =>
                {
                    arg.push(format!(".ask {:?} {}", keys[q.operation], q.reply.unwrap()));
                }
                _ => panic!("unsupported control in argument"),
            },
            Step::Eval(i) if matches!(publish[*i], Event::Private) => {
                let code = image.scalar_block(*i).expect("integer argument");
                arg.push(format!(".eval [{}] {i}", code.join(",")));
            }
            _ => panic!("expected unit request or scalar argument"),
        }
    }
    (read(&s.code, steps, keys), format!("[{}]", arg.join(",")))
}

fn block(code: &Image, steps: &[Step], raw: usize, result: usize) -> String {
    let mut ops = Vec::new();
    for step in steps {
        let Step::Eval(i) = step else {
            panic!("non-scalar block")
        };
        ops.extend(code.scalar_block(*i).expect("integer expression"));
        ops.push(format!(".save {i}"));
    }
    ops.push(format!(".read {result}"));
    format!("⟨{raw},[{}]⟩", ops.join(","))
}

fn finish(step: &Step) -> usize {
    if let Step::Handler(op) = step
        && let Op::Finish {
            owner: 0,
            result: Some(i),
        } = **op
    {
        return i;
    }
    panic!("expected scalar arm exit")
}

pub(super) fn read(program: &Program, steps: &[Step], keys: &[Key]) -> String {
    let code = program.image();
    let Step::Handler(op) = &steps[0] else {
        panic!("missing delimiter")
    };
    let Op::Enter(h) = op.as_ref() else {
        panic!("missing handler")
    };
    let [clause] = h.clauses.as_slice() else {
        panic!("expected one clause")
    };
    assert!(h.initial.is_empty() && clause.payload.is_none());
    let raw = h.value.unwrap();
    let target = keys[clause.operation];
    let exit = steps
        .iter()
        .position(|step| {
            matches!(
                step, Step::Handler(op) if matches!(op.as_ref(),Op::Yield(0))
            )
        })
        .unwrap();
    let value = block(
        code,
        &steps[exit + 1..clause.entry - 1],
        raw,
        finish(&steps[clause.entry - 1]),
    );
    let mut pc = clause.entry;
    // A sum must consume the preceding two results, in that order.
    // Each shot consumes the immediately preceding literal answer.
    let mut stack = Vec::<(usize, String)>::new();
    while pc < h.after - 1 {
        let Step::Eval(slot) = steps[pc] else {
            panic!("missing eval at {pc}")
        };
        pc += 1;
        if let Some(n) = code.index_literal(slot) {
            let Step::Handler(op) = &steps[pc] else {
                panic!("missing resume at {pc}")
            };
            let Op::Resume {
                owner: 0,
                source: None,
                between,
                hidden,
                answer: Some(a),
                dest: Some(d),
                wrap: true,
                after,
                args,
            } = op.as_ref()
            else {
                panic!("expected wrapped local continuation at {pc}")
            };
            assert!(*a == slot && args.is_empty() && hidden.is_empty() && between.is_empty());
            pc += 1;
            let post = if let Some(end) = after.map(|block| block.end) {
                let [body @ .., Step::Set { to, from }, Step::Jump(yield_pc)] = &steps[pc..end]
                else {
                    panic!("missing transfer to value arm")
                };
                assert_eq!((*to, *yield_pc), (raw, exit));
                pc = end;
                block(code, body, raw, *from)
            } else {
                block(code, &[], raw, raw)
            };
            stack.push((*d, format!("(.install {n} {post})")));
        } else {
            let (right, b) = stack.pop().unwrap();
            let (left, a) = stack.pop().unwrap();
            assert_eq!(
                code.scalar_block(slot).unwrap(),
                [
                    format!(".read {left}"),
                    format!(".read {right}"),
                    ".add".into()
                ]
            );
            stack.push((slot, format!("(.add {a} {b})")));
        }
    }
    let [(slot, arm)] = stack.as_slice() else {
        panic!("unconsumed shots")
    };
    assert_eq!(*slot, finish(&steps[h.after - 1]));
    format!("⟨{target:?},{arm},{value}⟩")
}
