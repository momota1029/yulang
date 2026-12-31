import Yulang.DemandComponents
import Yulang.DemandSymbolic

/-!
# Solving separated components with optional table limits

The limit applies to one table. An unresolved component leaves the
decision open, but a later contradiction still suffices for rejection.
The unrestricted decision short-circuits at the first failed component.
-/
namespace Yulang.Demand.Components

open Conflicts SignedStructural
open Inference (Comp)

variable {n d : Nat} {K : Type} [DecidableEq K]
local notation "C" => Comp (model d K)
local notation "B" => Bound (Fin n) C

def solve {g : Flow (Fin n)} {route : Fin n → List (Fin n)} (_ : Routes g route) (p : Circuit B) :=
  (parts route p).all (Circuit.solve g)

theorem solve_iff {g : Flow (Fin n)} {route : Fin n → List (Fin n)} (r : Routes g route)
    (p : Circuit B) : solve r p = true ↔ Circuit.Feasible g p := by
  rw [solve, List.all_eq_true, ← parts_iff r]
  simp only [Circuit.solve_iff, Circuit.Feasible]

/-- Disjunction at the root of a component needs just one witness.
Below a conjunction each choice is again a commitment to the rest. -/
def limited (g : Flow (Fin n)) (cap : Nat) : Circuit B → Option Bool
  | .yes | .atom _ => some true
  | .no => some false
  | .either p q =>
    match limited g cap p with
    | some true => some true
    | some false => limited g cap q
    | none => if limited g cap q == some true then some true else none
  | .both p q =>
    let tree := (p.both q).batches {}
    if Symbolic.within cap tree then some (Circuit.anyBatch (Batch.solve g) tree) else none

theorem limited_iff {g : Flow (Fin n)} {cap : Nat} {p : Circuit B} {b : Bool}
    (h : limited g cap p = some b) : b = true ↔ Circuit.Feasible g p := by
  induction p generalizing b with
  | yes =>
    cases h
    exact iff_of_true rfl ⟨fun _ => (.bottom, []), fun _ _ _ => ⟨.refl _, row_refl _⟩, trivial⟩
  | atom a => cases h; exact iff_of_true rfl (Circuit.feasible_atom ..)
  | no => cases h; simp [Circuit.Feasible, Circuit.Holds]
  | both p q _ _ =>
    simp only [limited] at h
    split at h <;> try contradiction
    cases h
    exact Circuit.solve_iff ..
  | either p q left right =>
    have either : Circuit.Feasible g (.either p q) ↔
        Circuit.Feasible g p ∨ Circuit.Feasible g q := by
      simp only [Circuit.Feasible, Circuit.Holds, and_or_left, exists_or]
    rw [either]
    rw [limited] at h
    split at h
    · rename_i ok
      cases h
      exact iff_of_true rfl (.inl ((left ok).mp rfl))
    · rename_i bad
      rw [← left bad, Bool.false_eq_true, false_or]
      exact right h
    · split at h <;> try contradiction
      rename_i hit
      cases h
      exact iff_of_true rfl (.inr ((right (eq_of_beq hit)).mp rfl))

private def checkAll (g : Flow (Fin n)) (cap : Nat) :
    List (Circuit B) → Option Bool → Option Bool
  | [], acc => acc
  | p :: ps, acc =>
    match limited g cap p with
    | some false => some false
    | some true => checkAll g cap ps acc
    | none => checkAll g cap ps none

private theorem checkAll_iff {g : Flow (Fin n)} {cap : Nat} {ps : List (Circuit B)}
    {acc : Option Bool} {b : Bool} (initial : acc ≠ some false)
    (h : checkAll g cap ps acc = some b) :
    (b = true → acc = some true) ∧ (b = true ↔ ∀ p ∈ ps, Circuit.Feasible g p) := by
  induction ps generalizing acc with
  | nil =>
    cases h
    cases b <;> simp_all
  | cons p ps ih =>
    rw [List.forall_mem_cons]
    rw [checkAll] at h
    split at h
    · rename_i bad
      cases h
      simp [← limited_iff bad]
    · rename_i ok
      simp only [← limited_iff ok, true_and]
      exact ih initial h
    · obtain ⟨empty, rest⟩ := ih (by simp) h
      have ne : b ≠ true := fun yes => by cases empty yes
      simp [← rest, ne]

def decide {g : Flow (Fin n)} {route : Fin n → List (Fin n)} (r : Routes g route)
    (cap : Option Nat)
    (p : Circuit B) : Option Bool :=
  match cap with
  | none => some (solve r p)
  | some k => checkAll g k (parts route p) (some true)

theorem decide_iff {g : Flow (Fin n)} {route : Fin n → List (Fin n)} {cap : Option Nat}
    {p : Circuit B} {b : Bool} (r : Routes g route) (h : decide r cap p = some b) :
    b = true ↔ Circuit.Feasible g p := by
  cases cap with
  | none => cases h; exact solve_iff r p
  | some k => exact (checkAll_iff (by simp) h).2.trans (parts_iff r p)

end Yulang.Demand.Components
