import Yulang.CommonNominalFullModel

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535
open Core.PresenceGeneration (RowTerm Comp)

inductive AtomicAuthoredRow541 where
  | empty
  | named (name : Nat)
  deriving DecidableEq

def AtomicAuthoredRow541.term : AtomicAuthoredRow541 → RowTerm Nat
  | .empty => .empty
  | .named n => .var n

def AtomicAuthoredRow541.eval
    (m : Nat → Comp CommonNominalFullCarrier.model) : AtomicAuthoredRow541 → Common.Row
  | .empty => Common.rowEmpty
  | .named n => (m n).2

theorem an_atomic_authored_row_term_evaluates_to_its_actual_row541
    (m : Nat → Comp CommonNominalFullCarrier.model) (q : AtomicAuthoredRow541) :
    q.term.eval CommonNominalFullCarrier.model m = q.eval m := by
  cases q <;> rfl

def collapseSingletonAuthoredJoin541 (a b : AtomicAuthoredRow541) : Option AtomicAuthoredRow541 :=
  match a,b with
  | .empty, q => some q
  | q, .empty => some q
  | .named x, .named y => if x = y then some (.named x) else none

theorem collapsing_empty_or_repeated_authored_row_endpoints_preserves_the_actual_join541
    (m : Nat → Comp CommonNominalFullCarrier.model) {a b q : AtomicAuthoredRow541}
    (ok : collapseSingletonAuthoredJoin541 a b = some q) :
    Common.rowJoin (a.eval m) (b.eval m) = q.eval m := by
  cases a with
  | empty =>
    cases Option.some.inj ok
    funext x
    exact propext (by simp [Common.rowJoin,AtomicAuthoredRow541.eval,Common.rowEmpty])
  | named a =>
    cases b with
    | empty =>
      cases Option.some.inj ok
      funext x
      exact propext (by simp [Common.rowJoin,AtomicAuthoredRow541.eval,Common.rowEmpty])
    | named b =>
      by_cases same : a = b
      · subst b
        have eq : AtomicAuthoredRow541.named a = q := by
          simpa [collapseSingletonAuthoredJoin541] using ok
        cases eq
        funext x
        exact propext (by simp [Common.rowJoin])
      · simp [collapseSingletonAuthoredJoin541,same] at ok

def readDegenerateAuthoredRow541 : RowTerm Nat → Option AtomicAuthoredRow541
  | .empty => some .empty
  | .var n => some (.named n)
  | .join a b => do
    let x ← readDegenerateAuthoredRow541 a
    let y ← readDegenerateAuthoredRow541 b
    collapseSingletonAuthoredJoin541 x y

theorem an_accepted_degenerate_authored_row_reduces_to_the_same_actual_row_in_every_model541
    {r : RowTerm Nat} {q : AtomicAuthoredRow541}
    (ok : readDegenerateAuthoredRow541 r = some q) (m : Nat → Comp CommonNominalFullCarrier.model) :
    r.eval CommonNominalFullCarrier.model m = q.eval m := by
  induction r generalizing q with
  | var n => cases Option.some.inj ok; rfl
  | empty => cases Option.some.inj ok; rfl
  | join a b hA hB =>
    unfold readDegenerateAuthoredRow541 at ok
    obtain ⟨first,aOk,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨last,bOk,joinOk⟩ := Option.bind_eq_some_iff.mp rest
    change Common.rowJoin (a.eval CommonNominalFullCarrier.model m)
      (b.eval CommonNominalFullCarrier.model m) = q.eval m
    rw [hA aOk,hB bOk]
    exact collapsing_empty_or_repeated_authored_row_endpoints_preserves_the_actual_join541 m joinOk

theorem genuinely_distinct_authored_row_variables_are_not_merged_by_the_degenerate_reader541
    {a b : Nat} (different : a ≠ b) :
    readDegenerateAuthoredRow541 (.join (.var a) (.var b)) = none := by
  simp [readDegenerateAuthoredRow541,collapseSingletonAuthoredJoin541,different]

end Yulang.G21OriginalKind535
