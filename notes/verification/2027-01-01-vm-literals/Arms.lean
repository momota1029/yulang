import Yulang.ScriptBatches

/-! Only a two-instruction initializer can be rebound. Model successful
text replacement by the weaker condition that every longer body is fixed. -/
open Yulang.ScriptBatches
namespace LiteralArms

inductive Op where
  | bit (b : Bool)
  | other

abbrev Image := Nat → List Op
def Rebound (old new : Image) : Prop :=
  ∀ i, (old i).length ≠ 2 → new i = old i

inductive Arm where
  | live (i offset : Nat)
  | literal (b : Bool)

def prepare (img : Image) (i offset : Nat) : Arm :=
  match (img i)[offset]? with
  | some (.bit b) => if offset = 2 ∨ offset = 4 then .literal b else .live i offset
  | _ => .live i offset

variable {S V : Type} (bit : Bool → V) (run : Option Op → S → Option V)

def read (img : Image) (a : Arm) (s : S) : Option V :=
  match a with
  | .live i j => run (img i)[j]? s
  | .literal b => some (bit b)

theorem read_exact (literal : ∀ b s, run (some (.bit b)) s = some (bit b))
    {old new : Image} (edit : Rebound old new) (i j : Nat) (s : S) :
    read bit run new (prepare old i j) s = run (new i)[j]? s := by
  unfold prepare
  split
  · next b h =>
    split
    · next pos =>
      obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp h
      rw [edit i (by omega), h, literal]
      rfl
    · rfl
  · rfl

/-- Each initializer uses its own body and may read earlier results.
Only the selected arm needs to be defined. -/
theorem batch_exact (literal : ∀ b s, run (some (.bit b)) s = some (bit b))
    {old new : Image} (edit : Rebound old new)
    (test : S → Option Bool) (write : Nat → V → S → S) (first : Nat)
    (stable : ∀ i, first ≤ i → ∀ v s, test (write i v s) = test s)
    (bodies : List Nat) (s : S) (b : Bool) (start : test s = some b) :
    together write b
      (bodies.map fun i flag r => read bit run new (prepare old i (if flag then 2 else 4)) r)
      first s =
    separate test write
      (bodies.map fun i flag r => run (new i)[if flag then 2 else 4]? r)
      first s := by
  simp only [read_exact bit run literal edit]
  exact select_exact test write first stable _ first s b (Nat.le_refl _) start

#print axioms read_exact
#print axioms batch_exact
end LiteralArms
