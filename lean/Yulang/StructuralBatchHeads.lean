import Yulang.StructuralBatchFront

/-!
# A single mandatory head for simple comparisons

Once the neutral extremes have been removed, a top producer or bottom
consumer can only cause rejection among simple types. All other simple
heads must agree across a nonempty batch, including the label of a tag.
-/

namespace Yulang.StructuralDecisions.Batch

open SignedStructural

variable {d : Nat} {K : Type u}
local notation "T" => Ty d K

inductive Head where
  | base (b : Inference.Base)
  | pair
  | tag (i : Nat)
  | arrow
  deriving DecidableEq

def head : T → Option Head
  | .base b => some (.base b)
  | .pair .. => some .pair
  | .variant i _ => some (.tag i)
  | .arrow .. => some .arrow
  | _ => none

def simple (pol : Bool) : T → Bool
  | .base _ | .pair .. | .variant .. | .arrow .. => true
  | .top => pol
  | .bottom => !pol
  | _ => false

theorem head_base {x : T} {b : Inference.Base} : head x = some (.base b) ↔ x = .base b := by
  cases x <;> simp [head]

theorem head_pair {x : T} : head x = some .pair ↔ ∃ a b, x = .pair a b := by
  cases x <;> simp [head]

theorem head_tag {x : T} {i : Nat} : head x = some (.tag i) ↔ ∃ a, x = .variant i a := by
  cases x <;> simp [head]

theorem head_arrow {x : T} : head x = some .arrow ↔ ∃ a r b s, x = .arrow a r b s := by
  cases x <;> simp [head]

theorem simple_match {x y : T} (l : simple true x = true) (r : simple false y = true)
    (h : Subtype x y) : ∃ key, head x = some key ∧ head y = some key := by
  cases Comparison.complete (leRow := @RowLe d K)
      (fun ab bc o mem => bc o (ab o mem)) h with
  | refl => cases x <;> simp_all [simple, head]
  | pair | variant | arrow => exact ⟨_, rfl, rfl⟩
  | record shape => cases shape <;> contradiction
  | _ => contradiction

theorem simple_cross {xs ys : List T} (left : xs ≠ []) (right : ys ≠ [])
    (l : xs.all (simple true) = true) (r : ys.all (simple false) = true)
    (h : Cross xs ys) :
    ∃ key, (∀ x ∈ xs, head x = some key) ∧ (∀ y ∈ ys, head y = some key) := by
  have same (x) (hx : x ∈ xs) (y) (hy : y ∈ ys) :=
    simple_match (List.all_eq_true.mp l x hx) (List.all_eq_true.mp r y hy) (h x hx y hy)
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil xs left
  obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil ys right
  obtain ⟨key, ka, kb⟩ := same a ha b hb
  refine ⟨key, ?_, ?_⟩
  · intro x hx
    obtain ⟨_, px, pb⟩ := same x hx b hb
    exact px.trans (pb.symm.trans kb)
  · intro y hy
    obtain ⟨_, pa, py⟩ := same a ha y hy
    exact py.trans (pa.symm.trans ka)

end Yulang.StructuralDecisions.Batch
