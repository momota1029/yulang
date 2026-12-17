import Yulang.ReachCertificate

/-!
One input row of Graph::parameter_boundary or Graph::boundary, and
the call test in Graph::callback_boundary. The graph and the sets of
rows (including the union of handlers and listeners) are observations.
We check the result against paths in that graph. Deriving the graph
from source, choosing inputs, and updates to the shared exits table
remain outside these statements.
-/
namespace Yulang.BoundaryCut

open ReachCertificate (Reaches)

abbrev Rows := List (Nat × List Nat)

/-- Sparse adjacency, first binding wins. Rust's forwarded table is
indexed by destination, while next is indexed by source. -/
def row (table : Rows) (i : Nat) : List Nat :=
  (table.lookup i).getD []

def cut (next : Rows) (outputs : List Nat) (stop : Bool) (i : Nat) : List Nat :=
  if stop && outputs.contains i then [] else row next i

theorem mem_cut {next : Rows} {outputs : List Nat} {stop : Bool} {i j : Nat} :
    j ∈ cut next outputs stop i ↔
      (stop = false ∨ i ∉ outputs) ∧ j ∈ row next i := by
  cases stop <;> by_cases h : i ∈ outputs <;> simp [cut, h]

/-- With stop, the visit ends at each first output and an observer
strictly inside the boundary is required for insertion. Without stop,
the visit continues and insertion is unconditional. Targets are the
candidate exits before the insertion test. -/
def check (next : Rows) (src : Nat) (outputs observers order targets : List Nat)
    (stop accepted : Bool) : Bool :=
  ReachCertificate.check (cut next outputs stop) [src] order &&
  targets == order.filter outputs.contains &&
  accepted == (!stop || order.any fun i => !outputs.contains i && observers.contains i)

theorem exact_of_check {next : Rows} {src : Nat} {outputs observers order targets : List Nat}
    {stop accepted : Bool} (h : check next src outputs observers order targets stop accepted = true) :
    (∀ i, i ∈ targets ↔ Reaches (cut next outputs stop) [src] i ∧ i ∈ outputs) ∧
    (accepted = true ↔ stop = false ∨
      ∃ i, Reaches (cut next outputs stop) [src] i ∧ i ∉ outputs ∧ i ∈ observers) := by
  simp only [check, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨trace, rfl⟩, rfl⟩ := h
  simp [ReachCertificate.exact_of_check trace]

/-- The forwarding path avoids all result rows, including at the start.
A non-forwarded edge is tested at its source, even when its destination
is a result. -/
inductive BeforeReturn (next forwarded : Rows) (src : Nat) (results : List Nat) : Nat → Prop
  | start : src ∉ results → BeforeReturn next forwarded src results src
  | step {i j : Nat} : BeforeReturn next forwarded src results i →
      j ∈ row next i → i ∈ row forwarded j → j ∉ results →
      BeforeReturn next forwarded src results j

def Called (next forwarded : Rows) (src : Nat) (results : List Nat) : Prop :=
  ∃ i, BeforeReturn next forwarded src results i ∧ ∃ j, j ∈ row next i ∧ i ∉ row forwarded j

private def seeds (src : Nat) (results : List Nat) :=
  [src].filter fun i => !results.contains i

private def follow (next forwarded : Rows) (results : List Nat) (i : Nat) :=
  (row next i).filter fun j => (row forwarded j).contains i && !results.contains j

private theorem before_iff {next forwarded : Rows} {src i : Nat} {results : List Nat} :
    Reaches (follow next forwarded results) (seeds src results) i ↔
      BeforeReturn next forwarded src results i := by
  constructor
  · intro path
    induction path with
    | seed h =>
      simp [seeds] at h
      obtain ⟨rfl, fresh⟩ := h
      exact .start fresh
    | step _ h ih =>
      simp [follow] at h
      exact .step ih h.1 h.2.1 h.2.2
  · intro path
    induction path with
    | start h => exact .seed (by simp [seeds, h])
    | step _ e f h ih => exact .step ih (by simp [follow, e, f, h])

private def found (next forwarded : Rows) (order : List Nat) : Bool :=
  order.any fun i => (row next i).any fun j => !(row forwarded j).contains i

private theorem found_iff {next forwarded : Rows} {order : List Nat} :
    found next forwarded order = true ↔
      ∃ i, i ∈ order ∧ ∃ j, j ∈ row next i ∧ i ∉ row forwarded j := by
  simp [found]

/-- The successful early return needs a reachable witness only.
A negative answer needs a visit closed under every forwarding step. -/
def checkCalled (next forwarded : Rows) (src : Nat) (results order : List Nat)
    (called : Bool) : Bool :=
  let step := follow next forwarded results
  let roots := seeds src results
  (if called then ReachCertificate.sound step roots order
   else ReachCertificate.check step roots order) &&
  called == found next forwarded order

theorem called_exact_of_checkCalled {next forwarded : Rows} {src : Nat}
    {results order : List Nat} {called : Bool}
    (h : checkCalled next forwarded src results order called = true) :
    called = true ↔ Called next forwarded src results := by
  simp only [checkCalled, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨trace, result⟩ := h
  cases called with
  | true =>
    obtain ⟨i, visited, hit⟩ := found_iff.mp result.symm
    exact iff_of_true rfl ⟨i, before_iff.mp (ReachCertificate.reaches_of_sound trace i visited), hit⟩
  | false =>
    rw [result, found_iff]
    simp only [Called, ReachCertificate.exact_of_check trace, before_iff]

end Yulang.BoundaryCut
