//! Check list-typed operations before specialization and compare the
//! observed replies with the ordinary script VM.
use super::*;
use crate::effect::infer::Row;
use std::fmt::Write;

pub(super) fn check(prelude: &Prelude, proof: &mut String) {
    proof.push_str(OBSERVER);
    for (i, arm) in [
        "k (xs+[1]) + k (xs+[2])",
        "h (k (xs+[9]))",
        "h (k (xs+[1])) + k (xs+[2])",
        "{batch::change xs; h (k xs)}",
        "{other::pass xs; h (k xs)}",
        "{other::pass xs; h (k xs) + k xs}",
        "k xs",
        "h (k xs)",
    ]
    .into_iter()
    .enumerate()
    {
        let src = format!(
            "act batch:
    our change: list int -> list int
act other:
    our pass: list int -> list int
our h (a:[batch] list int) = catch a: batch::change xs,k -> {arm}"
        );
        let open = prelude.compile_script(src.as_str().into()).unwrap();
        let h = &open.schemes()[0].1;
        let report = h
            .exchange_report
            .as_deref()
            .unwrap_or_else(|| panic!("{arm}: {h:?}"));
        let code = prelude
            .compile_script(
                format!(
                    "{src}
our work n=batch::change (batch::change [n])
our use_it n=h (work n)
our pass xs=other::pass xs
my outside(x:[batch] list int)=catch x: batch::change xs,k -> outside (k (xs + [9]))
my quiet(x:[other] list int)=catch x: other::pass xs,k -> quiet (k xs)
quiet (outside (use_it 7))"
                )
                .into(),
            )
            .unwrap();
        let schemes = code.schemes();
        assert_eq!(schemes[0].1.exchange_report.as_deref(), Some(report));
        let raw = |j: usize| {
            schemes[j]
                .1
                .activate(&[], &[Row::new()])
                .unwrap()
                .steps
                .remove(0)
        };
        let (a, b) = (raw(1), raw(3));
        let op = |r: &Row| {
            assert_eq!(r.len(), 1);
            let m = r.iter().next().unwrap();
            assert!(m.weight.is_empty());
            (m.parent, m.op)
        };
        let (batch, other) = (op(&a), op(&b));
        assert_ne!(batch, other);
        let output = raw(2);
        let mut results: Vec<_> = output
            .iter()
            .map(|m| {
                assert!(m.weight.is_empty());
                (m.parent, m.op)
            })
            .collect();
        // The theorem describes a set. Hash iteration order must not
        // change the Lean file when another build checks the same row.
        results.sort_unstable();
        assert_eq!(
            h.activate(&[], std::slice::from_ref(&a)).unwrap().steps,
            std::slice::from_ref(&output)
        );
        let mut shield = a.iter().next().unwrap().clone();
        shield.weight = vec![1, -1];
        let mut input = &a | &b;
        input.insert(shield.clone());
        let mut expected = &output | &b;
        expected.insert(shield);
        assert_eq!(h.activate(&[], &[input]).unwrap().steps, [expected]);

        let roots = code.run(&mut Vec::new(), 256).unwrap();
        let [root] = roots.as_slice() else {
            panic!("{roots:?}")
        };
        let values: Vec<u64> = serde_json::from_str(root).unwrap();
        writeln!(proof,"def d{i} : Sample := {report}
theorem checked{i} : Exchange.check d{i}.target d{i}.body d{i}.rows = true := by decide +kernel
example : d{i}.allowed = d{i}.rows.allowed ∧ d{i}.target = {batch:?} := by decide +kernel
example : Exchange.check d{i}.target d{i}.body {{ d{i}.rows with edges := [] }} = false := by decide +kernel
example : Exchange.check d{i}.target d{i}.body {{ d{i}.rows with allowed := [] }} = false := by decide +kernel
theorem exact{i} {{n : Nat}} (input output : Row n) (P Q : Nat → Prop) :
    Exchange.Covers d{i}.target d{i}.body d{i}.rows input output P Q ↔
      (∀ x, P x → Q x) ∧ ∀ o, Exchange.possible d{i}.target d{i}.rows input o → output o :=
  Exchange.exact _ _ _ checked{i} input output P Q
theorem least{i} {{n : Nat}} (input output : Row n) (P Q : Nat → Prop)
    (reach : Exchange.Reachable d{i}.target d{i}.body input) :
    Exchange.Covers d{i}.target d{i}.body d{i}.rows input output P Q ↔
      (∀ x, P x → Q x) ∧ ∀ o, d{i}.rows.forced d{i}.rows.result input o → output o :=
  Exchange.principal _ _ _ checked{i} input output P Q reach
theorem call{i} {{n : Nat}} (output : Row n) (P Q : Nat → Prop) :
    Exchange.Covers d{i}.target d{i}.body d{i}.rows (Exchange.rawRow [key {batch:?}]) output P Q ↔
      (∀ x, P x → Q x) ∧ ∀ o, Exchange.rawRow (List.map key {results:?}) o → output o :=
  Exchange.call _ _ _ checked{i} _ _ (by decide +kernel) (by decide +kernel) output P Q
theorem observed{i} : observe {batch:?} {other:?}
    (Exchange.run d{i}.target d{i}.body d{i}.rows.mask (request {batch:?})) = some {values:?} := by rfl
#print axioms ExchangeChecks.exact{i}
#print axioms ExchangeChecks.least{i}
#print axioms ExchangeChecks.call{i}
#print axioms ExchangeChecks.observed{i}").unwrap();
    }
    proof.push_str("end ExchangeChecks\n");
}

const OBSERVER: &str = "
namespace ExchangeChecks
open Fresh.Effect
structure Sample where
  rows : StateRows.Report
  target : Pair
  allowed : List Nat
  body : List (Exchange.Step Nat Nat)

abbrev Message := Exchange.Tree 0 Nat Nat Nat

def request (op : Pair) : Message :=
  .ask (raw (key op)) [7] fun xs => .ask (raw (key op)) xs .ret

def observe (batch other : Pair) : Message → Option (List Nat)
  | .ret xs => some xs
  | .ask o xs k =>
    if o = raw (key batch) then observe batch other (k (xs ++ [9]))
    else if o = raw (key other) then observe batch other (k xs)
    else none
";
