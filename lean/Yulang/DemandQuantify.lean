import Yulang.DemandCircuit

/-!
# Moving a common arrow result into the atoms of a circuit

Fix the argument computation. If any two possible results admit a common
lower result in the same family, witnesses chosen at separate leaves can
be combined at conjunctions. A circuit accepting without a true atom
requires special care because the result family can be empty.
-/

namespace Yulang.Demand

open SignedStructural
open Inference (Comp)

theorem Circuit.Holds_mono {α : Type} (q : Circuit α) {R S : α → Prop}
    (h : ∀ a, R a → S a) : q.Holds R → q.Holds S := by
  induction q with
  | yes | no => exact id
  | atom a => exact h a
  | both _ _ left right => exact fun hp => ⟨left hp.1, right hp.2⟩
  | either _ _ left right => exact Or.imp left right

variable {d : Nat} {K : Type}
local notation "M" => model d K
local notation "C" => Comp M

/-- The alternative on the left accounts for paths that need no witness. -/
theorem quantify_or_iff (a : C) (R : C → Prop)
    (down : ∀ x y, R x → R y → ∃ z, R z ∧ Comp.le M z x ∧ Comp.le M z y)
    (q : Circuit (C × C)) :
    ((∃ b, R b ∧ q.Holds (fun p => Comp.le M p.1 a ∧ Comp.le M b p.2)) ∨
      q.Holds (fun _ => False)) ↔
    q.Holds (fun p => Comp.le M p.1 a ∧ ∃ b, R b ∧ Comp.le M b p.2) := by
  let fits (b : C) (p : C × C) := Comp.le M p.1 a ∧ Comp.le M b p.2
  have lower {x z : C} (le : Comp.le M z x) (p : C × C) (ok : fits x p) : fits z p :=
    ⟨ok.1, .trans le.1 ok.2.1, fun o h => ok.2.2 o (le.2 o h)⟩
  constructor
  · rintro (⟨b, hb, good⟩ | empty)
    · exact q.Holds_mono (fun _ h => ⟨h.1, b, hb, h.2⟩) good
    · exact q.Holds_mono (fun _ h => False.elim h) empty
  · induction q with
    | yes => exact fun _ => .inr trivial
    | no => exact fun h => False.elim h
    | atom p =>
      rintro ⟨arg, b, hb, res⟩
      exact .inl ⟨b, hb, arg, res⟩
    | either p q left right =>
      rintro (hp | hq)
      · rcases left hp with ⟨x, hx, ok⟩ | empty
        · exact .inl ⟨x, hx, Or.inl ok⟩
        · exact .inr (Or.inl empty)
      · rcases right hq with ⟨y, hy, ok⟩ | empty
        · exact .inl ⟨y, hy, Or.inr ok⟩
        · exact .inr (Or.inr empty)
    | both p q left right =>
      rintro ⟨hp, hq⟩
      rcases left hp with ⟨x, hx, px⟩ | pe <;> rcases right hq with ⟨y, hy, qy⟩ | qe
      · obtain ⟨z, hz, zx, zy⟩ := down x y hx hy
        exact .inl ⟨z, hz, p.Holds_mono (lower zx) px, q.Holds_mono (lower zy) qy⟩
      · exact .inl ⟨x, hx, px, q.Holds_mono (fun _ h => False.elim h) qe⟩
      · exact .inl ⟨y, hy, p.Holds_mono (fun _ h => False.elim h) pe, qy⟩
      · exact .inr ⟨pe, qe⟩

theorem quantify_iff (a : C) (R : C → Prop)
    (down : ∀ x y, R x → R y → ∃ z, R z ∧ Comp.le M z x ∧ Comp.le M z y)
    (q : Circuit (C × C)) (nontrivial : ¬ q.Holds (fun _ => False)) :
    (∃ b, R b ∧ q.Holds (fun p => Comp.le M p.1 a ∧ Comp.le M b p.2)) ↔
    q.Holds (fun p => Comp.le M p.1 a ∧ ∃ b, R b ∧ Comp.le M b p.2) := by
  rw [← quantify_or_iff a R down q, or_iff_left nontrivial]

end Yulang.Demand
