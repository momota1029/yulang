import Yulang.SignedSupport

/-!
# Lower bound for final port inspections

Fix arbitrary exact supports and even the entire cap table before choosing
the decision tree. A probe reveals a whole current port. The only hidden
choices in the family below are individual nonempty lower masks. This
counts port reads in that model, excluding earlier solver work.
-/
namespace Yulang.UnifiedInference.SignedNecessity

open BoundSupport SignedSupport
open SccProjection.Region (Lower)

abbrev Ports := Nat → Port Lower

inductive Tree where
  | done (accept : Bool)
  | ask (i : Nat) (next : Port Lower → Tree)

def Tree.run (p : Ports) : Tree → Bool × List Nat
  | .done b => (b, [])
  | .ask i next =>
    let r := (next (p i)).run p
    (r.1, i :: r.2)

theorem Tree.replay (q : Tree) (p r : Ports)
    (same : ∀ i ∈ (q.run p).2, p i = r i) : q.run p = q.run r := by
  induction q with
  | done => rfl
  | ask i next ih =>
    simp only [run, List.mem_cons] at same
    rw [run, run, ← same i (.inl rfl), ih (p i) (fun j h => same j (.inr h))]

def accepted : Lower := ⟨1, false, false⟩
def refused : Lower := ⟨4, false, false⟩

def table (pos neg change : Bits) : Ports := fun i =>
  ⟨if pos i then (if change i then refused else accepted) else Lower.empty,
    if neg i then some accepted else none, false, false⟩

theorem fixed (pos neg change : Bits) :
    positive Lower.empty (table pos neg change) = pos ∧
    capped (table pos neg change) = neg ∧
    (fun i => (table pos neg change i).upper) = (fun i => if neg i then some accepted else none) := by
  refine ⟨?_, ?_, rfl⟩
  · funext i
    cases hp : pos i <;> cases hc : change i <;> simp [positive, table, hp, hc] <;> decide
  · funext i
    cases hn : neg i <;> simp [capped, table, hn]

def clean : Bits := fun _ => false

/-- Correctness just for these inputs suffices. The next address may
depend on every preceding reply. Repeated and irrelevant reads are allowed. -/
def Decides (n : Nat) (pos neg : Bits) (q : Tree) :=
  ∀ change, let p := table pos neg change
    (q.run p).1 = true ↔ (List.range n).find? (rejected fits true p) = none

theorem necessary {n : Nat} {pos neg : Bits} {q : Tree} (ok : Decides n pos neg q) :
    let success := q.run (table pos neg clean)
    success.1 = true ∧ indices n (both pos neg) ⊆ success.2 ∧
      (indices n (both pos neg)).length ≤ success.2.length := by
  have yes : (q.run (table pos neg clean)).1 = true := by
    apply (ok clean).mpr
    rw [List.find?_eq_none]
    intro i _
    cases hp : pos i <;> cases hn : neg i <;> simp [rejected, table, clean, hp, hn] <;> decide
  have all : indices n (both pos neg) ⊆ (q.run (table pos neg clean)).2 := by
    intro i h
    simp only [indices, List.mem_filter, both, Bool.and_eq_true] at h
    apply Classical.byContradiction
    intro miss
    let change : Bits := fun j => decide (j = i)
    have same := q.replay (table pos neg clean) (table pos neg change) (by
      intro j hj
      have ne : j ≠ i := fun eq => miss (eq ▸ hj)
      simp [table, change, clean, ne])
    rw [same] at yes
    apply List.find?_eq_none.mp ((ok change).mp yes) i h.1
    simp only [rejected, table, change, h.2.1, h.2.2]
    decide
  have asc : (indices n (both pos neg)).Pairwise (· < ·) :=
    List.pairwise_lt_range.filter _
  exact ⟨yes, all, List.Nodup.length_le_of_subset (asc.imp Nat.ne_of_lt) all⟩

end Yulang.UnifiedInference.SignedNecessity
