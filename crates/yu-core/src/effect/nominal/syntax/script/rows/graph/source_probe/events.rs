//! Record the choices made while the ordinary solver visits one body.
//! No syntax traversal, name lookup or catalog lookup happens here.
use super::{
    Bound, Definition, Graph, Id, K, Node, Operation, Part, Payload, REPORT, Value, Word, code,
    format, list, lower, number,
};
use crate::effect::bytecode::{Key, Op, Program, Term};
use std::collections::HashMap;

#[derive(Clone)]
pub(super) enum Event {
    Lit(Word),
    Read(Id),
    Send(usize, Key, Bound, Bound),
    Join,
}

pub(in super::super::super) struct Capture;

impl Drop for Capture {
    fn drop(&mut self) {
        REPORT.with_borrow_mut(|slot| slot.as_mut().unwrap().active = None);
    }
}

pub(in super::super::super) fn begin(g: &Graph, f: &Definition, mut root: Id) -> Option<Capture> {
    REPORT.with_borrow_mut(|slot| {
        let r = slot.as_mut()?;
        if f.body.ancestors().last()?.text() != r.source {
            return None;
        }
        assert!(r.active.is_none() && r.events.is_empty());
        // Slot numbers come from the original component before solving.
        // The reader independently records its final public header.
        r.slots.clear();
        for i in 0..f.params.len() {
            let arrow = g.ports[root].arrow.unwrap();
            assert!(r.slots.insert(arrow.input, i).is_none());
            root = arrow.output;
        }
        r.active = Some(std::ptr::from_ref(g));
        Some(Capture)
    })
}

fn record(g: &Graph, event: impl FnOnce() -> Option<Event>) {
    REPORT.with_borrow_mut(|slot| {
        if let Some(r) = slot
            && r.active == Some(std::ptr::from_ref(g))
            && let Some(e) = event()
        {
            r.events.push(e);
        }
    })
}

pub(in super::super::super) fn literal(g: &Graph, n: &Node) {
    record(g, || {
        let v = match n.kind() {
            K::ParenthesizedExpression if n.first_child().is_none() => {
                return Some(Event::Lit(Word::Unit));
            }
            K::IntegerLiteral => Value::Num(number(n).unwrap()),
            K::FloatLiteral => Value::float(list::float(n).unwrap()),
            K::StringLiteral => {
                let mut text = String::new();
                for part in format::parts(n).unwrap() {
                    let Part::Text(t) = part else {
                        panic!("expected plain string")
                    };
                    text.push_str(&t);
                }
                Value::Text(text.into())
            }
            _ => return None,
        };
        Some(Event::Lit(Word::Scalar(v)))
    });
}

pub(in super::super::super) fn unit(g: &Graph) {
    record(g, || Some(Event::Lit(Word::Unit)));
}

pub(in super::super::super) fn bit(g: &Graph, b: bool) {
    record(g, || Some(Event::Lit(Word::Scalar(Value::Bit(b)))));
}

pub(in super::super::super) fn read(g: &Graph, port: Id) {
    record(g, || Some(Event::Read(port)));
}

pub(in super::super::super) fn send(
    g: &Graph,
    head: &Node,
    op: &Operation,
    input: Payload,
    output: Payload,
) {
    record(g, || {
        let (Payload::Scalar(x), Payload::Scalar(y)) = (input, output) else {
            panic!("expected strict scalar operation")
        };
        Some(Event::Send(
            head.text_range().start().into(),
            (op.parent, op.op),
            x,
            y,
        ))
    });
}

pub(in super::super::super) fn join(g: &Graph) {
    record(g, || Some(Event::Join));
}

pub(super) fn report(events: &[Event]) -> String {
    events
        .iter()
        .map(|e| match e {
            Event::Lit(w) => code::literal(w),
            Event::Read(port) => format!(".read {port}"),
            Event::Send(site, key, x, y) => {
                format!(".send {site} {key:?} {} {}", lower(*x), lower(*y))
            }
            Event::Join => ".join".into(),
        })
        .collect::<Vec<_>>()
        .join(",")
}

// The instruction stream depends only on the solver's actual input
// ports and events. The independent reader is not used for lowering.
pub(super) fn program(events: &[Event], slots: &HashMap<Id, usize>) -> Program {
    let mut stack = Vec::new();
    let mut cells = Vec::with_capacity(events.len());
    for event in events {
        let op = match event {
            Event::Lit(w) => Op::Lit(w.clone()),
            Event::Read(port) => Op::Var(slots[port]),
            Event::Send(_, key, _, _) => Op::Request(*key, stack.pop().unwrap()),
            Event::Join => {
                let no = stack.pop().unwrap();
                let yes = stack.pop().unwrap();
                let guard = stack.pop().unwrap();
                Op::Branch(guard, yes, no)
            }
        };
        stack.push(cells.len());
        cells.push(op);
    }
    assert_eq!(stack.len(), 1);
    assert_eq!(stack[0] + 1, cells.len());
    Program::new(Term::new(cells).unwrap())
}

// Keep the program fixed. In particular, exchanging the inner and
// outer sites of the same operation preserves types, keys and code.
pub(super) fn alterations(events: &[Event], i: usize, proof: &mut String) {
    let mut test = |mutate: fn(&mut Vec<Event>), move_reader: bool| {
        let mut changed = events.to_vec();
        mutate(&mut changed);
        let sites = if move_reader {
            let positions: Vec<_> = changed
                .iter()
                .filter_map(|e| match e {
                    Event::Send(site, ..) => Some(*site),
                    _ => None,
                })
                .collect();
            format!("{positions:?}")
        } else {
            format!("sites{i}")
        };
        proof.push_str(&format!(
            "example : ¬ r{i}.checkEvents ops{i} {sites} [{}] := by decide +kernel\n",
            report(&changed)
        ));
    };
    match i {
        0 => test(|v| v.swap(1, 2), false),
        1 => test(
            |v| v[1] = Event::Lit(Word::Scalar(Value::Num(2.into()))),
            false,
        ),
        2 => {
            test(
                |v| {
                    let [_, Event::Send(_, a, x, y), _, Event::Send(_, b, u, w), ..] =
                        v.as_mut_slice()
                    else {
                        panic!()
                    };
                    std::mem::swap(a, b);
                    std::mem::swap(x, u);
                    std::mem::swap(y, w);
                },
                false,
            );
            test(
                |v| {
                    let Event::Send(_, _, x, y) = &mut v[1] else {
                        panic!()
                    };
                    *x = *y;
                },
                false,
            );
            test(
                |v| {
                    let Event::Send(_, _, x, y) = &mut v[1] else {
                        panic!()
                    };
                    *y = *x;
                },
                false,
            );
        }
        4 => {
            test(|v| v.swap(3, 4), false);
            // Even corrupting both copies of the site table cannot
            // turn two occurrences into a single repeated position.
            test(|v| v[3] = v[4].clone(), true);
            test(
                |v| {
                    v.remove(4);
                },
                false,
            );
            test(|v| v.insert(4, v[4].clone()), false);
        }
        _ => (),
    }
}
