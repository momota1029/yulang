import Yulang.DemandIndependent

/-!
# Removing neutral bounds before indexing

If all lower rows are empty, any solution has a representative with
the same values and empty rows. Use this solely under existential
quantification, never to constrain an open type or to select evidence.
-/
namespace Yulang.Demand.Circuit

open Inference (Comp)
open SignedStructural

variable {α : Type}

def conj : Circuit α → Circuit α → Circuit α
  | .no, _ | _, .no => .no
  | .yes, q | q, .yes => q
  | p, q => .both p q

def disj : Circuit α → Circuit α → Circuit α
  | .yes, _ | _, .yes => .yes
  | .no, q | q, .no => q
  | p, q => .either p q

theorem conj_iff (p q : Circuit α) (R : α → Prop) :
    (conj p q).Holds R ↔ p.Holds R ∧ q.Holds R := by
  cases p <;> cases q <;> simp [conj, Holds]

theorem disj_iff (p q : Circuit α) (R : α → Prop) :
    (disj p q).Holds R ↔ p.Holds R ∨ q.Holds R := by
  cases p <;> cases q <;> simp [disj, Holds]

variable {d : Nat} {K ι : Type}
local notation "M" => model d K
local notation "C" => Comp M
local notation "B" => Bound ι C

private def pureInputs : Circuit B → Bool
  | .yes | .no | .atom (.hi ..) => true
  | .atom (.lo _ c) => c.2.isEmpty
  | .both p q | .either p q => pureInputs p && pureInputs q

private def neutral (pure : Bool) : B → Bool
  | .lo _ (.bottom, []) => true
  | .hi _ (.top, _) => pure
  | _ => false

private def reduce (pure : Bool) : Circuit B → Circuit B
  | .yes => .yes
  | .no => .no
  | .atom a => if neutral pure a then .yes else .atom a
  | .both p q => conj (reduce pure p) (reduce pure q)
  | .either p q => disj (reduce pure p) (reduce pure q)

def trim (p : Circuit B) := reduce (pureInputs p) p

private def normalize (pure : Bool) (v : ι → C) (i : ι) : C :=
  if pure then ((v i).1, []) else v i

private theorem reduce_spec (pure : Bool) (v : ι → C) (p : Circuit B) (ok : pure → pureInputs p) :
    ((reduce pure p).Holds (Bound.Holds v) → p.Holds (Bound.Holds (normalize pure v))) ∧
    (p.Holds (Bound.Holds v) → (reduce pure p).Holds (Bound.Holds v)) := by
  induction p with
  | yes | no => exact ⟨id, id⟩
  | atom a =>
    rw [reduce]
    split
    · rename_i hit
      refine ⟨fun _ => ?_, fun _ => trivial⟩
      unfold neutral at hit
      split at hit
      · exact ⟨.bottom _, row_bottom _⟩
      · subst pure
        exact ⟨.top _, row_bottom _⟩
      · contradiction
    · refine ⟨fun sat => ?_, id⟩
      cases pure
      · exact sat
      cases a with
      | lo i c =>
        have eq : c.2 = [] := List.isEmpty_iff.mp (ok rfl)
        exact ⟨sat.1, by rw [eq]; exact row_bottom _⟩
      | hi => exact ⟨sat.1, row_bottom _⟩
  | both p q hp hq | either p q hp hq =>
    simp only [pureInputs, Bool.and_eq_true] at ok
    obtain ⟨x, y⟩ := hp (fun h => (ok h).1)
    obtain ⟨a, b⟩ := hq (fun h => (ok h).2)
    simp only [reduce, conj_iff, disj_iff, Holds]
    first
    | exact ⟨And.imp x a, And.imp y b⟩
    | exact ⟨Or.imp x a, Or.imp y b⟩

theorem trim_iff (g : Flow ι) (p : Circuit B) :
    Feasible g p.trim ↔ Feasible g p := by
  constructor
  · rintro ⟨v, flow, sat⟩
    refine ⟨_, ?_, (reduce_spec _ v p id).1 sat⟩
    intro i j reach
    cases pureInputs p
    · exact flow i j reach
    · exact ⟨(flow i j reach).1, row_bottom _⟩
  · rintro ⟨v, flow, sat⟩
    exact ⟨v, flow, (reduce_spec _ v p id).2 sat⟩

end Yulang.Demand.Circuit
