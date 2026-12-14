//! Check an inferred unary handler against its declaration, the lowered
//! command stream and stdout. Payload 0 is unit. Strings are interned once
//! for the two projections and compared as whole UTF-8 byte sequences.
use super::*;
use crate::effect::{infer::Row, nominal::syntax::script::Flow};
use crate::recursive::branch::{Step, handlers::Op};
use sequence::{Event, Source};
use std::fmt::Write;
mod choice;
mod image;

#[derive(Default)]
struct Payloads(Vec<Vec<u8>>);

impl Payloads {
    fn send(&mut self, event: &Event) -> (Key, usize) {
        let Event::Send(key, text) = event else {
            panic!("resume outside clause")
        };
        let id = text.as_ref().map_or(0, |s| {
            if let Some(n) = self.0.iter().position(|x| x == s.as_bytes()) {
                n + 1
            } else {
                self.0.push(s.as_bytes().to_vec());
                self.0.len()
            }
        });
        (*key, id)
    }

    fn clause(&mut self, target: Key, arm: &[Event]) -> String {
        let mut code = Vec::new();
        for event in arm {
            code.push(match event {
                Event::Resume(wrap) => format!(".resume {wrap}"),
                Event::Send(..) => {
                    let (op, x) = self.send(event);
                    format!(".send {op:?} {x}")
                }
            });
        }
        format!("⟨{target:?},[{}]⟩", code.join(","))
    }
}

fn keys(row: &Row) -> Vec<Key> {
    let mut keys: Vec<_> = row
        .iter()
        .map(|m| {
            assert!(m.weight.is_empty());
            (m.parent, m.op)
        })
        .collect();
    keys.sort_unstable();
    keys
}

fn certify(prelude: &Prelude, proof: &mut String, i: usize, src: &str) {
    let script = prelude
        .compile_script(src.into())
        .unwrap_or_else(|e| panic!("{src}\n{e:?}"));
    let [(.., producer), (.., relay), (.., main)] = script.schemes() else {
        panic!("{src}")
    };
    let Some(Source::Action(action)) = producer.sequence.as_deref() else {
        panic!("unsupported action: {src}")
    };
    let Some(Source::Handler {
        graph,
        allowed,
        target,
        arm,
        writer,
        keys: catalog,
        callback,
    }) = relay.sequence.as_deref()
    else {
        panic!("unsupported handler: {src}")
    };
    let row = |s: &Scheme| s.activate(&[], &[Row::new()]).unwrap().steps.remove(0);
    let input = row(producer);
    let active = if *callback {
        relay.activate(std::slice::from_ref(&input), &[Row::new()])
    } else {
        relay.activate(&[], std::slice::from_ref(&input))
    }
    .unwrap();
    let output = row(main);
    assert_eq!(active.steps, std::slice::from_ref(&output));
    let actual = keys(&output);
    let input = keys(&input);
    let out = catalog[*writer];
    let vm = image::read(&script, catalog, *writer);
    let mut table = Payloads::default();
    let source: Vec<_> = action.iter().map(|e| table.send(e)).collect();
    let clause = table.clause(*target, arm);
    let sends: Vec<_> = vm
        .sends
        .iter()
        .map(|(e, hidden)| {
            let (op, x) = table.send(e);
            (op, x, *hidden)
        })
        .collect();
    let machine = table.clause(vm.target, &vm.arm);
    // Repeat the structural checks even when the caller skips Lean.
    assert_eq!(vm.target, *target);
    assert_eq!(vm.arm, *arm);
    assert!(vm.sends.iter().map(|(e, _)| e).eq(action));
    for ((op, _), (_, _, hidden)) in source.iter().zip(&sends) {
        assert_eq!(*hidden, !allowed.contains(&op.0));
    }
    let mut stdout = Vec::new();
    assert_eq!(script.run(&mut stdout, 1024).unwrap(), ["()"]);
    let bytes = table.0;
    writeln!(proof,
        "namespace Seq{i}
open Sequence
def graph : StateRows.Report := {graph}
def src : List Send := {source:?}
def handler : Sequence.Clause := {clause}
def vm : Image := ⟨{sends:?},{machine}⟩
def out := key {out:?}
theorem checks : graph.check = true ∧ valid handler graph = true ∧
    graph.allowed = {allowed:?} ∧ vm = pack handler graph.mask src ∧
    CollectorCheck.Report.agrees (src.map (key ∘ Prod.fst)) ({input:?}.map key) = true :=
  by decide +kernel
theorem open_run {{n : Nat}} (q : Row n) (t : Trace n Unit) (ht : StateRows.safe q t)
    (base : Nat) (cells : Fresh.ScriptHandler.Cells Unit) :
    (program handler).execute graph base cells t = interpret handler graph.mask t ∧
    StateRows.safe (close out (graph.forced graph.result q))
      (observe out (interpret handler graph.mask t) []) :=
  correspondence handler graph checks.1 checks.2.1 q t ht out base cells
theorem least {{n : Nat}} (q : Row n) (available : Available handler graph q) (result : Row n) :
    Covers handler graph q result ↔ ∀ x, graph.forced graph.result q x → result x :=
  Sequence.principal handler graph checks.1 checks.2.1 (by decide +kernel) q available result
theorem activated (o : Mark 0) :
    graph.forced graph.result (Sequence.row src) o ↔ o.key ∈ {actual:?}.map key :=
  Sequence.activation graph checks.1 src {actual:?} (by decide +kernel) o
theorem precise (result : Row 0) :
    Covers handler graph (Sequence.row src) result ↔
      ∀ x : Mark 0, x.key ∈ {actual:?}.map key → result x := by
  have reachable : Available handler graph (Sequence.row src) := by
    intro nonempty
    first | exact False.elim (nonempty rfl) | exact ⟨by decide +kernel,by unfold Sequence.row; decide +kernel⟩
  rw [least _ reachable]
  simp only [activated]
theorem linked : vm.run = interpret handler graph.mask (action src) ∧
    StateRows.safe (close out (graph.forced graph.result (Sequence.row src))) (observe out vm.run []) :=
  link handler graph checks.1 checks.2.1 src vm checks.2.2.2.1 out
def bytes : List (List Nat) := [] :: {bytes:?}
theorem output : stdout out bytes (interpret handler graph.mask (action src)) =
    .ret (some {stdout:?}) := by rw [← linked.1]; rfl
#print axioms open_run
#print axioms least
#print axioms activated
#print axioms precise
#print axioms linked
#print axioms output
end Seq{i}").unwrap();
}

pub(super) fn check(prelude: &Prelude, proof: &mut String) {
    proof.push_str("namespace HostChecks\nopen Fresh.Effect Fresh.ScriptHost\n");
    let two = "{say 7;say 8}";
    for (i, (writes, param, action, arg, body)) in [
        (two, "(x:[out] _)", "x", "(write ())", "()"),
        (two, "(x:[out] _)", "x", "(write ())", "k ()"),
        (two, "(x:[out] _)", "x", "(write ())", "{k ();k ()}"),
        (two, "f", "f()", "write", "()"),
        (two, "(f: _ -> [out] _)", "f()", "write", "()"),
        (
            "{say 11; print \"λ\"; say 1234}",
            "(x:[out] _)",
            "x",
            "(write ())",
            "{say 123; k (); print \"λ\"; k ()}",
        ),
        (
            "{say 21; say 22; say 23}",
            "(x:[out] _)",
            "x",
            "(write ())",
            "{say 1;relay(k());say 2}",
        ),
        (
            two,
            "(x:[out] _)",
            "x",
            "(write ())",
            "{k(); say 100; relay(k())}",
        ),
    ]
    .into_iter()
    .enumerate()
    {
        let src = format!(
            "our write ()={writes}
our relay {param}=catch {action}: out::write s,k -> {body}
our main ()=relay {arg}
main ()"
        );
        certify(prelude, proof, i, &src);
    }
    certify(
        prelude,
        proof,
        8,
        "act pulse:
    our tick: () -> ()
our write ()={say 31; pulse::tick(); say 32; pulse::tick()}
our relay (x:[pulse] _)=catch x: pulse::tick(),k -> {print \"+λ\"; relay(k()); say 42}
our main ()=relay (write ())
main ()",
    );
    certify(
        prelude,
        proof,
        9,
        r#"our fire ()={print "α"; say 20; print "β"; say 30}
our observe (job:[out] _)=catch job: out::write _,next -> {print "〈"; next (); print "〉"; observe(next())}
our entry ()=observe (fire ())
entry ()"#,
    );
    if let Some(path) = std::env::var_os("YULANG_SEQUENCE_SOURCE") {
        certify(prelude, proof, 10, &std::fs::read_to_string(path).unwrap());
    }
    choice::check(prelude, proof);
    proof.push_str("end HostChecks\n");
}
