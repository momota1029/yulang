import Yulang.DemandBinary
import Yulang.DemandInterval

/-!
# Exact elimination of binary alternatives over intervals

A side of a choice is an entire conjunction. Compatibility checks
include all pairs inside a selected side, not just pairs in different
clauses. There is no need to form any of the possible assignments.
-/

namespace Yulang.Demand

open Inference (Comp)
open SignedStructural

structure Batch (α : Type) where
  fixed : List α := []
  choices : List (List α × List α) := []

namespace Batch
variable {α : Type}

def Holds (R : α → Prop) (b : Batch α) :=
  (∀ x ∈ b.fixed, R x) ∧ ∀ p ∈ b.choices, (∀ x ∈ p.1, R x) ∨ (∀ x ∈ p.2, R x)

def push (b : Batch α) (x : α) : Batch α := {b with fixed := x :: b.fixed}

def choose (b : Batch α) (x y : List α) : Batch α :=
  {b with choices := (x, y) :: b.choices}

theorem push_iff (R : α → Prop) (b : Batch α) (x : α) :
    (b.push x).Holds R ↔ R x ∧ b.Holds R := by
  simp only [Holds, push, List.forall_mem_cons, and_assoc]

theorem choose_iff (R : α → Prop) (b : Batch α) (x y : List α) :
    (b.choose x y).Holds R ↔ ((∀ a ∈ x, R a) ∨ (∀ a ∈ y, R a)) ∧ b.Holds R := by
  simp only [Holds, choose, List.forall_mem_cons, and_left_comm]

def clauses (b : Batch α) :=
  if b.fixed.isEmpty then b.choices else (b.fixed, b.fixed) :: b.choices

theorem clauses_iff (R : α → Prop) (b : Batch α) :
    (∀ p ∈ b.clauses, (∀ x ∈ p.1, R x) ∨ (∀ x ∈ p.2, R x)) ↔ b.Holds R := by
  obtain ⟨xs, ps⟩ := b
  cases xs <;> simp [Holds, clauses]

private theorem cover {β : Type} (xs : List (β × β)) (P : β → Prop)
    (h : ∀ p ∈ xs, P p.1 ∨ P p.2) :
    ∃ ys : List β, (∀ p ∈ xs, p.1 ∈ ys ∨ p.2 ∈ ys) ∧ ∀ a ∈ ys, P a := by
  induction xs with
  | nil => exact ⟨[], by simp⟩
  | cons p xs ih =>
    obtain ⟨head, tail⟩ := List.forall_mem_cons.mp h
    obtain ⟨ys, hit, ok⟩ := ih tail
    have add (x) (hx : P x) (eq : p.1 = x ∨ p.2 = x) :
        (∀ q ∈ p :: xs, q.1 ∈ x :: ys ∨ q.2 ∈ x :: ys) ∧ ∀ a ∈ x :: ys, P a := by
      refine ⟨List.forall_mem_cons.mpr ⟨?_, ?_⟩, List.forall_mem_cons.mpr ⟨hx, ok⟩⟩
      · exact eq.imp (fun h => List.mem_cons.mpr (.inl h)) (fun h => List.mem_cons.mpr (.inl h))
      · exact fun q mem => (hit q mem).imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)
    exact head.elim (fun h => ⟨_, add _ h (.inl rfl)⟩) (fun h => ⟨_, add _ h (.inr rfl)⟩)

variable {d : Nat} {K ι : Type} [DecidableEq K]
local notation "C" => Comp (model d K)
local notation "B" => Bound ι C

def agree (g : Flow ι) (x y : List B) :=
  x.all fun a => y.all fun b => Bound.compatible g a b

def solve (g : Flow ι) (b : Batch B) :=
  match b.choices with
  | [] => agree g b.fixed b.fixed
  | _ :: _ => Binary.decidePairs (agree g) b.clauses

private theorem agree_iff (g : Flow ι) (x y : List B) :
    agree g x y = true ↔ ∀ a ∈ x, ∀ b ∈ y, Bound.compatible g a b = true := by
  simp [agree]

theorem solve_iff (g : Flow ι) (b : Batch B) :
    solve g b = true ↔ ∃ v, g.Respects v ∧ b.Holds (Bound.Holds v) := by
  unfold solve
  split
  · rename_i empty
    simp only [agree_iff, ← Bound.eliminate, Holds, empty, List.not_mem_nil,
      false_implies, implies_true, and_true]
  · rw [Binary.decidePairs_iff]
    constructor
    · rintro ⟨ys, all, good⟩
      have consistent : ∀ a ∈ ys.flatten, ∀ b ∈ ys.flatten, Bound.compatible g a b = true := by
        intro a ha b hb
        obtain ⟨x, hx, ax⟩ := List.mem_flatten.mp ha
        obtain ⟨y, hy, by'⟩ := List.mem_flatten.mp hb
        exact (agree_iff ..).mp (good x hx y hy) _ ax _ by'
      obtain ⟨v, flow, sat⟩ := (Bound.eliminate ..).mpr consistent
      have block (x : List B) (hx : x ∈ ys) : ∀ a ∈ x, Bound.Holds v a :=
        fun a mem => sat a (List.mem_flatten.mpr ⟨x, hx, mem⟩)
      exact ⟨v, flow, (clauses_iff ..).mp fun p h => (all p h).imp (block _) (block _)⟩
    · rintro ⟨v, flow, sat⟩
      obtain ⟨ys, all, good⟩ := cover b.clauses (fun x => ∀ a ∈ x, Bound.Holds v a)
        ((clauses_iff ..).mpr sat)
      exact ⟨ys, all, fun x hx y hy => (agree_iff ..).mpr fun a ha b hb =>
        Bound.compatible_of g flow (good x hx a ha) (good y hy b hb)⟩

end Batch
end Yulang.Demand
