import Std

/-!
# Adding equations between leaves of a closed constructor model

The old partition is given by a representative map. The new
equations can change the identity of a class with no constructor.
These classes have no children. A projection that asks whether a
particular weak slot belongs to the class of some demand must either
be disjoint from the changes or be reconsidered.
-/
namespace Yulang.UnifiedInference.LeafExtension

variable {I H : Type} (root : I → I) (added : I → I → Prop)

inductive Together : I → I → Prop where
  | old {x y} : root x = root y → Together x y
  | link {x y} : added x y → Together x y
  | symm {x y} : Together x y → Together y x
  | trans {x y z} : Together x y → Together y z → Together x z

def Touched (x : I) : Prop :=
  ∃ a b, added a b ∧ (root x = root a ∨ root x = root b)

variable {root added} {x y : I}

theorem regions (p : Together root added x y) :
    root x = root y ∨ Touched root added x ∧ Touched root added y := by
  induction p with
  | old h => exact .inl h
  | link e =>
    exact .inr ⟨⟨_, _, e, .inl rfl⟩, ⟨_, _, e, .inr rfl⟩⟩
  | symm _ ih => exact ih.imp Eq.symm And.symm
  | trans _ _ left right =>
    rcases left with eq | ⟨a, b⟩
    · rcases right with eq' | ⟨b, c⟩
      · exact .inl (eq.trans eq')
      · exact .inr ⟨by unfold Touched at *; rwa [eq], c⟩
    · rcases right with eq | ⟨_, c⟩
      · exact .inr ⟨a, by unfold Touched at *; rwa [← eq]⟩
      · exact .inr ⟨a, c⟩

variable (head : I → Option H) (leaves : ∀ a b, added a b →
    head (root a) = none ∧ head (root b) = none)

include leaves in
theorem no_children (t : Touched root added x) : head (root x) = none := by
  obtain ⟨a, b, h, e | e⟩ := t
  · rw [e]; exact (leaves a b h).1
  · rw [e]; exact (leaves a b h).2

include leaves in
theorem same_head (p : Together root added x y) :
    head (root x) = head (root y) := by
  rcases regions p with e | ⟨a, b⟩
  · rw [e]
  · rw [no_children head leaves a, no_children head leaves b]

/-- Reusing equality demand marks is safe for an untouched observation.
The predicate can denote a seed set or its closure under structured
children, all of which are unchanged at the old heads. -/
theorem observation (demand : I → Prop) (off : ¬Touched root added x) :
    (∃ y, demand y ∧ Together root added x y) ↔ ∃ y, demand y ∧ root x = root y := by
  constructor
  · rintro ⟨y, hy, p⟩
    exact ⟨y, hy, (regions p).resolve_right (fun h => off h.1)⟩
  · rintro ⟨y, hy, e⟩
    exact ⟨y, hy, .old e⟩

/-- At a slot in a joined class, even a successful skeleton model
cannot justify using old demand marks. -/
theorem distinction {a b : I} (h : added a b) (diff : root a ≠ root b) :
    (∃ y, y = b ∧ Together root added a y) ∧
    ¬ (∃ y, y = b ∧ root a = root y) := by
  refine ⟨⟨b, rfl, .link h⟩, ?_⟩
  rintro ⟨_, rfl, e⟩
  exact diff e

inductive Layers (layer : I → Option I) : Nat → I → I → Prop where
  | stop (i : I) : Layers layer 0 i i
  | more {n : Nat} {i j k : I} :
      layer i = some k → Layers layer n k j → Layers layer (n+1) i j

/-- A demand under two or more declared option layers has a
two-step prefix, independently of the later flow equations. -/
theorem nested {layer : I → Option I} {i j : I} {n : Nat}
    (h : Layers layer (n + 2) i j) :
    ∃ k l, layer i = some k ∧ layer k = some l := by
  cases h with
  | more hi rest =>
    cases rest with
    | more hk _ => exact ⟨_, _, hi, hk⟩

end Yulang.UnifiedInference.LeafExtension
