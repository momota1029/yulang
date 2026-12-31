import Yulang.DemandInterval

/-!
# Pairwise support need not extend to a three-way choice

There is one computation slot. Pick one of n lower bounds and satisfy
all requested upper bounds simultaneously. Upper bound j excludes just
alternative j. With n choices every list of fewer than n requirements
therefore has a solution, while the complete list has none. This concerns
the arity of the choice, even in the absence of effects or flow edges
between distinct slots.
-/
namespace Yulang.Demand.Obstruction

open SignedStructural
open StructuralDecisions (Comparison)
open Inference (Comp)

local notation "M" => model 0 Nat
local notation "C" => Comp M
local notation "T" => Ty 0 Nat

variable {n : Nat}

def tag (i : Fin n) : T := .variant i.val (.base .int)

def alternatives : List (Fin n) → T
  | [] => .bottom
  | [i] => tag i
  | i :: j :: rest => .union (tag i) (alternatives (j :: rest))

def lower (i : Fin n) : Bound Unit C := .lo () (tag i, [])

def upper (j : Fin n) : Bound Unit C :=
  .hi () (alternatives ((List.finRange n).filter fun i => i != j), [])

private theorem rows {x y z : Directed.Row 0 Nat} (xy : RowLe x y) (yz : RowLe y z) :
    RowLe x z := fun o h => yz o (xy o h)

private theorem tag_iff (i j : Fin n) : Subtype (tag i) (tag j) ↔ i = j := by
  constructor
  · intro h
    unfold tag at h
    generalize hi : i.val = k at h
    generalize hj : j.val = m at h
    cases Comparison.complete (leRow := @RowLe 0 Nat) rows h with
    | refl | variant => exact Fin.ext (hi.trans hj.symm)
    | record shape => cases shape
  · rintro rfl
    exact .refl _

private theorem alternatives_iff (i : Fin n) (xs : List (Fin n)) :
    Subtype (tag i) (alternatives xs) ↔ i ∈ xs := by
  induction xs with
  | nil =>
    constructor
    · intro h
      unfold tag at h
      rw [alternatives] at h
      cases Comparison.complete (leRow := @RowLe 0 Nat) rows h with
      | record shape => cases shape
    · intro h; cases h
  | cons j xs ih =>
    cases xs with
    | nil => rw [alternatives, tag_iff, List.mem_singleton]
    | cons k ks =>
      rw [alternatives, List.mem_cons, ← tag_iff, ← ih]
      constructor
      · intro h
        change Subtype (.variant i.val (.base .int)) (.union (tag j) (alternatives (k :: ks))) at h
        cases Comparison.complete (leRow := @RowLe 0 Nat) rows h with
        | unionLeft left => exact .inl left.sound
        | unionRight right => exact .inr right.sound
        | record shape => cases shape
      · rintro (left | right)
        · exact .trans left (.unionLeft _ _)
        · exact .trans right (.unionRight _ _)

/-- Actual signed structural bounds implement the off-diagonal
compatibility matrix. -/
theorem compatible_iff (i j : Fin n) :
    Bound.compatible (.isolated Unit) (lower i) (upper j) = true ↔ i ≠ j := by
  change checkComp (d := 0) (K := Nat) (tag i, [])
    (alternatives ((List.finRange n).filter fun k => k != j), []) = true ↔ _
  rw [checkComp_iff]
  change Subtype (tag i) (alternatives _) ∧ RowLe (n := 0) (Key := Nat) [] [] ↔ _
  rw [and_iff_left (row_refl _), alternatives_iff]
  simp

def Solvable (js : List (Fin n)) : Prop :=
  ∃ v : Unit → C, (Flow.isolated Unit).Respects v ∧
    (∃ i : Fin n, Bound.Holds v (lower i)) ∧
    ∀ j ∈ js, Bound.Holds v (upper j)

/-- The same lower bound and assignment must serve every demand. -/
theorem solvable_iff (js : List (Fin n)) : Solvable js ↔ ∃ i : Fin n, i ∉ js := by
  constructor
  · rintro ⟨v, flow, ⟨i, lo⟩, hi⟩
    exact ⟨i, fun mem => (compatible_iff i i).mp
      (Bound.compatible_of _ flow lo (hi i mem)) rfl⟩
  · rintro ⟨i, missing⟩
    refine ⟨fun _ => (tag i, []), fun _ _ _ => ⟨.refl _, row_refl _⟩,
      ⟨i, .refl _, row_refl _⟩, ?_⟩
    intro j mem
    have ne : i ≠ j := fun eq => missing (eq ▸ mem)
    exact ⟨(alternatives_iff ..).mpr (by simp [ne]), row_refl _⟩

theorem short (js : List (Fin n)) (lt : js.length < n) : Solvable js := by
  apply (solvable_iff js).mpr
  cases h : (List.finRange n).all (fun i => decide (i ∈ js)) with
  | false =>
    obtain ⟨i, _, absent⟩ := List.all_eq_false.mp h
    exact ⟨i, fun mem => absent (decide_eq_true mem)⟩
  | true =>
    have sub : List.finRange n ⊆ js := fun _ hi => of_decide_eq_true (List.all_eq_true.mp h _ hi)
    have le := (List.nodup_finRange n).length_le_of_subset sub
    rw [List.length_finRange] at le
    exact False.elim (Nat.not_le_of_lt lt le)

theorem full (n : Nat) : ¬ Solvable (List.finRange n) := by
  intro h
  obtain ⟨i, missing⟩ := (solvable_iff _).mp h
  exact missing (List.mem_finRange i)

/-- A single three-way choice defeats the pairwise extension test. -/
theorem three_way :
    (∀ i j : Fin 3, Solvable [i,j]) ∧ ¬ Solvable ([0,1,2] : List (Fin 3)) :=
  ⟨fun i j => short [i,j] (by simp), full 3⟩

end Yulang.Demand.Obstruction
