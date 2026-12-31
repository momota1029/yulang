import Yulang.DemandDagProject

/-!
# Least inputs of a conjunction of spine goals

Thread one vector through the conjunction. Each input receives the join
of its demands, with the new row before the accumulated row. An unused
input is bottom. The residual circuit keeps just the output goals.
Decline at a disjunction, where different alternatives may use different
least assignments.
-/

namespace Yulang.Demand.Interface.Dag

open Inference (Comp)
open SignedStructural

variable {k d : Nat} {K : Type}
local notation "M" => model d K
local notation "C" => Comp M
local notation "A" => Vector (Option C) k
local notation "G" => Circuit (Spine.Goal k C)

namespace Inputs

def read (a : A) (i : Fin k) : C := a[i.val].getD (.bottom, [])

def add (x : C) : Option C → C
  | none => x
  | some y => (.union x.1 y.1, (M).join x.2 y.2)

def push (a : A) (i : Fin k) (x : C) : A :=
  a.set i.val (some (add x a[i.val]))

def run : G → A → Option (A × Circuit C)
  | .yes, a => some (a, .yes)
  | .no, a => some (a, .no)
  | .atom (.inl (i, x)), a => some (push a i x, .yes)
  | .atom (.inr t), a => some (a, .atom t)
  | .both p q, a => do
    let (u, l) ← run p a
    let (w, r) ← run q u
    return (w, l.conj r)
  | .either _ _, _ => none

private def Below (a : A) (v : Fin k → C) : Prop :=
  ∀ i, Comp.le M (read a i) (v i)

private theorem add_iff (x : C) (y : Option C) (t : C) :
    Comp.le M (add x y) t ↔ Comp.le M (y.getD (.bottom, [])) t ∧ Comp.le M x t := by
  cases y with
  | none => exact (and_iff_right ⟨.bottom _, row_bottom _⟩).symm
  | some y =>
    constructor
    · rintro ⟨ht, hr⟩
      exact ⟨⟨.trans (.unionRight _ _) ht, fun o h => hr o (row_join_right _ _ o h)⟩,
        ⟨.trans (.unionLeft _ _) ht, fun o h => hr o (row_join_left _ _ o h)⟩⟩
    · rintro ⟨hy, hx⟩
      exact ⟨.unionElim hx.1 hy.1, row_join_least hx.2 hy.2⟩

private theorem push_iff (a : A) (i : Fin k) (x : C) (v : Fin k → C) :
    Below (push a i x) v ↔ Below a v ∧ Comp.le M x (v i) := by
  have here : read (push a i x) i = add x a[i.val] := by simp [read, push]
  have other (j : Fin k) (ne : i ≠ j) : read (push a i x) j = read a j := by
    simp [read, push, Fin.val_inj, ne]
  constructor
  · intro h
    have at_i := h i
    rw [here, add_iff] at at_i
    refine ⟨fun j => ?_, at_i.2⟩
    by_cases eq : i = j
    · subst j; exact at_i.1
    · rw [← other j eq]
      exact h j
  · rintro ⟨h, hi⟩ j
    by_cases eq : i = j
    · subst j
      rw [here, add_iff]
      exact ⟨h i, hi⟩
    · rw [other j eq]
      exact h j

private theorem run_iff {p : G} {a w : A} {q : Circuit C}
    (hit : run p a = some (w, q)) (v : Fin k → C) (b : C) :
    Below a v ∧ p.Holds (Spine.Fits v b) ↔ Below w v ∧ q.Holds (Comp.le M b) := by
  induction p generalizing a w q with
  | yes | no => cases hit; rfl
  | either => contradiction
  | atom t =>
    rcases t with ⟨i, x⟩ | t
    · cases hit
      rw [push_iff]
      exact (and_iff_left trivial).symm
    · cases hit; rfl
  | both l r il ir =>
    rw [run] at hit
    obtain ⟨⟨u, left⟩, hl, rest⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨⟨t, right⟩, hr, eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    rw [Circuit.Holds, Circuit.conj_iff, ← and_assoc, il hl]
    constructor
    · rintro ⟨⟨hu, hleft⟩, hright⟩
      obtain ⟨ht, h⟩ := (ir hr).mp ⟨hu, hright⟩
      exact ⟨ht, hleft, h⟩
    · rintro ⟨ht, hleft, hright⟩
      obtain ⟨hu, h⟩ := (ir hr).mpr ⟨ht, hright⟩
      exact ⟨⟨hu, hleft⟩, h⟩

end Inputs

def collect (p : G) : Option ((Fin k → C) × Circuit C) := do
  let (a, q) ← Inputs.run p (Vector.replicate k none)
  return (Inputs.read a, q)

theorem collect_iff {p : G} {w : Fin k → C} {q : Circuit C}
    (hit : collect p = some (w, q)) (v : Fin k → C) (b : C) :
    p.Holds (Spine.Fits v b) ↔ (∀ i, Comp.le M (w i) (v i)) ∧ q.Holds (Comp.le M b) := by
  obtain ⟨⟨a, r⟩, h, eq⟩ := Option.bind_eq_some_iff.mp hit
  cases eq
  have start : Inputs.Below (Vector.replicate k none) v := by
    intro i
    simp only [Inputs.read, Vector.getElem_replicate]
    exact ⟨.bottom _, row_bottom _⟩
  exact (and_iff_right start).symm.trans (Inputs.run_iff h v b)

end Yulang.Demand.Interface.Dag
