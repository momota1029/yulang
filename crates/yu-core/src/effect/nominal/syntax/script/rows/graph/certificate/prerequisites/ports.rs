//! The same dictionary after two exits of a shallow handler. Obtain
//! storage and the branch test from the compiler's actual Pack and Open.
use super::*;
use crate::effect::nominal::syntax::script::{Flow, attached::table::Report};
use crate::recursive::branch::{
    Step,
    handlers::{Closing, Op, Source},
};

fn control(step: &Step) -> Option<&Op> {
    match step {
        Step::Handler(op) => Some(op),
        _ => None,
    }
}

pub(super) fn check(prelude: &Prelude, src: &str, direct: &Report, proof: &mut String) {
    let (defs, _) = src.split_once("our read").unwrap();
    for (name, action, expected) in [("Normal", "8", "41"), ("Caught", "(ask::get())", "33")] {
        let program = format!(
            "{defs}my box (z:[ask] _) = catch z:
    ask::get(), k -> keyed {{key:3,inner:keyed {{key:5,inner:cell {{v:7}}}}}}
    x -> keyed {{key:3,inner:keyed {{key:x,inner:cell {{v:x}}}}}}
our read () = (box {action}).pick 1
catch read (): ask::get(), k -> k 4 + k 5"
        );
        let script = prelude.compile_script(program.into()).unwrap();
        let report = script.prerequisites.as_ref().unwrap();
        assert_eq!(direct.table, report.table);
        assert_eq!(direct.queries, report.queries);
        let [call] = report.calls.as_slice() else {
            panic!("expected a receiver join")
        };
        assert_eq!(call.goal, direct.calls[0].goal);
        assert_eq!(call.argument, direct.calls[0].argument);
        let scheme = &script
            .schemes()
            .iter()
            .find(|(name, _)| name == "read")
            .unwrap()
            .1;
        let inferred = scheme.activate(&[], &[Default::default()]).unwrap();
        assert_eq!(inferred.steps.len(), 1);
        let row = &inferred.steps[0];
        assert_eq!(row.len(), 1);
        let op = row.iter().next().unwrap();
        assert!(op.weight.iter().all(|w| *w == 0));
        let outputs = script.run(&mut Vec::new(), 64).unwrap();
        assert_eq!(outputs, [expected]);
        let result = outputs[0].parse::<i64>().unwrap();
        let Flow::Control { steps, .. } = &script.flow else {
            panic!("expected control flow")
        };
        let [normal, caught] = report.packets.as_slice() else {
            panic!("expected two return sites")
        };
        let (pc, code) = steps
            .iter()
            .enumerate()
            .find_map(|(pc, s)| {
                let Op::Enter(c) = control(s)? else {
                    return None;
                };
                if pc >= normal.tag || caught.tag >= c.after {
                    return None;
                }
                let Op::Closing(Closing::Open { from, .. }) = control(steps.get(c.after)?)? else {
                    return None;
                };
                (Some(*from) == c.out).then_some((pc, c))
            })
            .unwrap();
        let [clause] = code.clauses.as_slice() else {
            panic!("expected one clause")
        };
        assert!(normal.tag < clause.entry && clause.entry <= caught.tag);
        let triggered = steps[pc + 1..normal.tag].iter().filter_map(control).any(|op| {
            matches!(op, Op::Perform(s) if s.operation == clause.operation && s.hidden.is_empty())
        });
        let opened: Vec<_> = steps[code.after..]
            .iter()
            .filter_map(control)
            .filter_map(|op| match op {
                Op::Closing(Closing::Open {
                    from,
                    tag,
                    other,
                    first,
                    hit,
                }) if Some(*from) == code.out => {
                    assert!(other.is_empty());
                    Some((*tag, *first, *hit))
                }
                _ => None,
            })
            .collect();
        let [(a, start, Some(test)), (b, end, None)] = opened[..] else {
            panic!("two return recipes")
        };
        assert_eq!((a, b), (normal.tag, caught.tag));
        writeln!(
            proof,
            "namespace {name}\nopen ReceiverPort\ndef joined (hit : Option Nat) : Recipe := {}",
            call.receiver
        )
        .unwrap();
        for (label, packet) in [("normal", normal), ("arm", caught)] {
            let tag = packet.tag;
            let Some(Op::Closing(Closing::Pack { layout, to })) = control(&steps[tag]) else {
                panic!("expected Pack")
            };
            assert!(
                matches!(control(&steps[tag+1]), Some(Op::Finish {owner,result}) if *owner == pc && *result == Some(*to))
            );
            let indices: Vec<_> = layout
                .iter()
                .map(|s| match s {
                    Source::Cell(i) => *i,
                    _ => panic!("expected scalar"),
                })
                .collect();
            writeln!(
                proof,
                "def {label}Tag : Nat := {tag}
def {label}Layout : List Nat := {indices:?}
def {label}Source : Recipe := {}
def {label}Stored : Recipe := {}
theorem {label}Relocated : Relocated {label}Layout {label}Source {label}Stored := by
  simp [Relocated,Pairs,{label}Layout,{label}Source,{label}Stored]
#print axioms {label}Relocated",
                packet.before, packet.after
            )
            .unwrap();
        }
        let packet = if triggered { caught } else { normal };
        let Some(Op::Closing(Closing::Pack { layout, .. })) = control(&steps[packet.tag]) else {
            unreachable!()
        };
        assert_eq!(layout.len(), packet.literals.len());
        let env = packet
            .literals
            .iter()
            .map(|(i, v)| format!("if _i = {i} then ({v}) else "))
            .collect::<String>();
        let hit = if triggered {
            "none".to_string()
        } else {
            format!("some {test}")
        };
        let first = if triggered { end } else { start };
        let label = if triggered { "arm" } else { "normal" };
        writeln!(
            proof,
            "def env : Nat → Int := fun _i => {env}0
def selected (values : Nat → Int) : ReceiverPort.Packet := freeze {label}Tag {label}Layout values
def hitFlag : Option Nat := {hit}
def first : Nat := {first}
def answer : Int := {result}
def operation : Key := ⟨{},{}⟩",
            op.parent, op.op
        )
        .unwrap();
        writeln!(proof, "def source := {label}Source").unwrap();
        proof.push_str(include_str!("ports.lean.in"));
        writeln!(proof, "end {name}").unwrap();
    }
}
