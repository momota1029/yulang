import Yulang.DemandResolve

/-!
# Eliminating shared unknown computations

Each slot inherits the lower bounds of all predecessors in a fixed
flow relation. No greatest effect row is assumed. A least simultaneous
assignment exists precisely when every lower bound is below every
reachable upper bound.
-/

namespace Yulang.Demand

open Inference (Comp)
open SignedStructural

structure Flow (ι : Type) where
  reach : ι → ι → Bool
  refl : ∀ i, reach i i = true
  trans : ∀ {i j k}, reach i j = true → reach j k = true → reach i k = true

def Flow.isolated (ι : Type) [DecidableEq ι] : Flow ι where
  reach i j := decide (i = j)
  refl := by simp
  trans := by simp

inductive Bound (ι C : Type) where
  | lo (i : ι) (a : C)
  | hi (i : ι) (a : C)

variable {d : Nat} {K ι : Type}
local notation "M" => model d K
local notation "C" => Comp M

def Flow.Respects (g : Flow ι) (v : ι → C) :=
  ∀ i j, g.reach i j = true → Comp.le M (v i) (v j)

namespace Bound

def Holds (v : ι → C) : Bound ι C → Prop
  | .lo i a => Comp.le M a (v i)
  | .hi i a => Comp.le M (v i) a

def compatible [DecidableEq K] (g : Flow ι) : Bound ι C → Bound ι C → Bool
  | .lo i a, .hi j b => !g.reach i j || checkComp a b
  | _, _ => true

def least (g : Flow ι) (i : ι) : List (Bound ι C) → C
  | [] => (.bottom, [])
  | .lo j a :: xs =>
    let rest := least g i xs
    if g.reach j i then (.union a.1 rest.1, (M).join a.2 rest.2) else rest
  | .hi _ _ :: xs => least g i xs

private theorem through {a b c : C} (ab : Comp.le M a b) (bc : Comp.le M b c) :
    Comp.le M a c := ⟨.trans ab.1 bc.1, fun o h => bc.2 o (ab.2 o h)⟩

theorem least_iff (g : Flow ι) (i : ι) (xs : List (Bound ι C)) (b : C) :
    Comp.le M (least g i xs) b ↔ ∀ j a, lo j a ∈ xs → g.reach j i = true → Comp.le M a b := by
  induction xs with
  | nil => exact iff_of_true ⟨.bottom _, row_bottom _⟩ (by simp)
  | cons x xs ih =>
    cases x with
    | hi j a => simpa [least] using ih
    | lo j a =>
      simp only [least, List.mem_cons, lo.injEq]
      split
      · rename_i reach
        constructor
        · intro le k p mem path
          rcases mem with ⟨rfl, rfl⟩ | mem
          · exact ⟨.trans (.unionLeft _ _) le.1, fun o h => le.2 o (row_join_left _ _ o h)⟩
          · exact ih.mp ⟨.trans (.unionRight _ _) le.1,
              fun o h => le.2 o (row_join_right _ _ o h)⟩ _ _ mem path
        · intro h
          have left := h j a (.inl ⟨rfl, rfl⟩) reach
          have right := ih.mpr fun k c mem => h k c (.inr mem)
          exact ⟨.unionElim left.1 right.1, row_join_least left.2 right.2⟩
      · rw [ih]
        grind

theorem least_respects (g : Flow ι) (xs : List (Bound ι C)) :
    g.Respects (fun i => least g i xs) := by
  intro i j path
  refine (least_iff ..).mpr fun k a mem reach => ?_
  exact (least_iff g j xs _).mp ⟨.refl _, row_refl _⟩ k a mem (g.trans reach path)

theorem least_below (g : Flow ι) (xs : List (Bound ι C)) {v : ι → C}
    (flow : g.Respects v) (sat : ∀ x ∈ xs, Holds v x) (i : ι) :
    Comp.le M (least g i xs) (v i) :=
  (least_iff ..).mpr fun j a mem path => through (sat (.lo j a) mem) (flow j i path)

variable [DecidableEq K]

theorem compatible_of (g : Flow ι) {v : ι → C} (flow : g.Respects v)
    {a b : Bound ι C} (x : Holds v a) (y : Holds v b) : compatible g a b = true := by
  cases a <;> cases b <;> try rfl
  rename_i i a j b
  cases h : g.reach i j with
  | false => simp [compatible, h]
  | true =>
    have le := through (a := a) (b := v i) x (through (flow i j h) (c := b) y)
    simp [compatible, h, le]

theorem least_solves (g : Flow ι) (xs : List (Bound ι C))
    (ok : ∀ a ∈ xs, ∀ b ∈ xs, compatible g a b = true) :
    ∀ x ∈ xs, Holds (fun i => least g i xs) x := by
  rintro (⟨i, a⟩ | ⟨i, a⟩) mem
  · exact (least_iff g i xs _).mp ⟨.refl _, row_refl _⟩ i a mem (g.refl i)
  · refine (least_iff ..).mpr fun j b hb path => ?_
    simpa [compatible, path] using ok (.lo j b) hb (.hi i a) mem

theorem eliminate (g : Flow ι) (xs : List (Bound ι C)) :
    (∃ v, g.Respects v ∧ ∀ x ∈ xs, Holds v x) ↔
    ∀ a ∈ xs, ∀ b ∈ xs, compatible g a b = true := by
  constructor
  · rintro ⟨_, flow, sat⟩ a ha b hb
    exact compatible_of g flow (sat a ha) (sat b hb)
  · exact fun ok => ⟨_, least_respects g xs, least_solves g xs ok⟩

end Bound
end Yulang.Demand
