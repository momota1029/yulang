import Yulang.DemandResolve

/-!
# Bounds on a single arrow without distributing intersections over unions

Every arrow leaf imposes a lower bound on the argument and an upper bound
on the result, including their signed rows. The same pair of unknowns is
used throughout the circuit. A union keeps a choice of whole constraints.
-/

namespace Yulang.Demand

open SignedStructural
open Inference (Comp)
open StructuralDecisions (Comparison nodes)

inductive Circuit (α : Type) where
  | yes
  | no
  | atom (a : α)
  | both (p q : Circuit α)
  | either (p q : Circuit α)

namespace Circuit

variable {α : Type}

def Holds (R : α → Prop) : Circuit α → Prop
  | .yes => True
  | .no => False
  | .atom a => R a
  | .both p q => Holds R p ∧ Holds R q
  | .either p q => Holds R p ∨ Holds R q

def atomCount : Circuit α → Nat
  | .yes | .no => 0
  | .atom _ => 1
  | .both p q | .either p q => p.atomCount + q.atomCount

def nodeCount : Circuit α → Nat
  | .yes | .no | .atom _ => 1
  | .both p q | .either p q => 1 + p.nodeCount + q.nodeCount

end Circuit

variable {d : Nat} {K : Type}
local notation "M" => model d K
local notation "C" => Comp M
local notation "T" => Ty d K

def arrowCircuit : T → Circuit (C × C)
  | .top => .yes
  | .arrow a r b u => .atom ((a, r), (b, u))
  | .union x y => .either (arrowCircuit x) (arrowCircuit y)
  | .inter x y => .both (arrowCircuit x) (arrowCircuit y)
  | _ => .no

private theorem rows_trans {r s u : Directed.Row d K} (h : RowLe r s) (k : RowLe s u) :
    RowLe r u := fun o ho => k o (h o ho)

theorem arrowCircuit_iff (a b : C) (t : T) :
    Circuit.Holds (fun p : C × C => Comp.le M p.1 a ∧ Comp.le M b p.2) (arrowCircuit t) ↔
      Subtype (Comp.arrow M a b) t := by
  obtain ⟨a, r⟩ := a
  obtain ⟨b, u⟩ := b
  change Circuit.Holds _ (arrowCircuit t) ↔ Subtype (.arrow a r b u : T) t
  induction t with
  | top => exact ⟨fun _ => .top _, fun _ => trivial⟩
  | union x y left right =>
    rw [arrowCircuit, Circuit.Holds, left, right]
    constructor
    · rintro (h | h)
      · exact .trans h (.unionLeft _ _)
      · exact .trans h (.unionRight _ _)
    · intro h
      cases Comparison.complete (leRow := @RowLe d K) rows_trans h with
      | unionLeft h => exact .inl h.sound
      | unionRight h => exact .inr h.sound
      | record shape => cases shape
  | inter x y left right =>
    rw [arrowCircuit, Circuit.Holds, left, right]
    exact (StructuralBase.inter_is_meet _ _ _).symm
  | arrow x s y v =>
    rw [arrowCircuit, Circuit.Holds]
    constructor
    · rintro ⟨input, output⟩
      exact .arrow input.1 input.2 output.1 output.2
    · exact fun h => arrowBounds (a := (x, s)) (b := (y, v)) (p := (a, r)) (q := (b, u)) h
  | _ =>
    simp only [arrowCircuit, Circuit.Holds, false_iff]
    intro h
    cases Comparison.complete (leRow := @RowLe d K) rows_trans h with
    | record shape => cases shape

/-- Each atom stands for a distinct arrow occurrence. Its input and
output types contribute at least two further nodes of the original tree.
This counts circuit nodes before any sharing or simplification. -/
theorem arrowCircuit_size_le (t : T) :
    (arrowCircuit t).nodeCount + 2 * (arrowCircuit t).atomCount ≤ nodes t := by
  have positive (u : T) : 0 < nodes u := by
    cases u <;> simp only [nodes] <;> omega
  induction t with
  | arrow x _ y _ =>
    have left := positive x
    have right := positive y
    simp only [arrowCircuit, Circuit.nodeCount, Circuit.atomCount, nodes]
    omega
  | _ =>
    simp only [arrowCircuit, Circuit.nodeCount, Circuit.atomCount, nodes]
    omega

theorem arrowCircuit_atoms_le (t : T) : (arrowCircuit t).atomCount ≤ nodes t := by
  have := arrowCircuit_size_le t
  omega

end Yulang.Demand
