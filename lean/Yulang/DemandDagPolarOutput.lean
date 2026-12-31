import Yulang.DemandDagTargets
import Yulang.DemandDagPolar

/-!
# Projecting a demand against a producer

At a negative position a type union is ruled out by the polarity
condition of §4.7b. Arrow inputs reverse the polarity, but projection
of a symbolic output never descends into an arrow. Joins in the producer
therefore give conjunctions, even when their operands share registers.
-/

namespace Yulang.Demand.Interface.Dag

open SignedStructural

variable {d m : Nat} {K ι : Type}
local notation "T" => Ty d K

theorem Polar.target {positive : Bool} {t u : T} (h : Polar positive t) (hu : u ∈ targets t) :
    Polar positive u := by
  induction t with
  | pair a b l r | inter a b l r | union a b l r =>
    have children : Polar positive a ∧ Polar positive b := by
      first | exact h | exact h.2
    rw [targets_eq] at hu
    simp only [List.mem_cons, List.mem_append] at hu
    rcases hu with rfl | ha | hb
    · exact h
    · exact l children.1 ha
    · exact r children.2 hb
  | variant j a ih =>
    rw [targets_eq] at hu
    rcases List.mem_cons.mp hu with rfl | ha
    · exact h
    · exact ih h ha
  | _ =>
    rw [targets_eq] at hu
    obtain rfl := List.mem_singleton.mp hu
    exact h

private theorem polar_conj {α : Type} {p q : Circuit α}
    (l : Conjunctive p) (r : Conjunctive q) : Conjunctive (p.conj q) := by
  unfold Circuit.conj
  split
  · trivial
  · trivial
  · exact r
  · exact l
  · exact ⟨l, r⟩

variable [DecidableEq K]

theorem test_conjunctive {t : T} (o : Output ι d K) (h : Polar false t) :
    Conjunctive (o.test t) := by
  induction o generalizing t with
  | known s =>
    have check (u : T) : Conjunctive (α := Test ι d K)
        (if StructuralDecisions.checkSigned s u then .yes else .no) := by
      split <;> trivial
    cases t with
    | top => trivial
    | _ => exact check _
  | slot i => cases t <;> trivial
  | join p q l r =>
    have both := polar_conj (l h) (r h)
    cases t with
    | top => trivial
    | _ => exact both
  | pair p q l r =>
    induction t with
    | union => exact False.elim (Bool.false_ne_true h.1)
    | inter _ _ x y => exact polar_conj (x h.2.1) (y h.2.2)
    | pair => exact polar_conj (l h.1) (r h.2)
    | _ => trivial
  | tag l p ih =>
    induction t with
    | union => exact False.elim (Bool.false_ne_true h.1)
    | inter _ _ x y => exact polar_conj (x h.2.1) (y h.2.2)
    | variant j a =>
      change Conjunctive (if l = j then p.test a else .no)
      split
      · exact ih h
      · trivial
    | _ => trivial

theorem polar_budget {lookup : Nat → Option (Port (ι ⊕ Nat) d K)}
    {o : Output (ι ⊕ Nat) d K} {t : T}
    (scope : ∀ i p, lookup i = some p → Earlier i p) (early : EarlierOut m o)
    (h : Polar false t) :
    ∃ B : List (Nat × Need d K), B.length ≤ m * StructuralDecisions.nodes t ∧
      Covered B (o.test t) ∧
      ∀ i x, (i, x) ∈ B → ∀ p, lookup i = some p → Covered B (Need.project x p) := by
  refine ⟨targetBudget m t, targetBudget_size m t,
    ⟨test_conjunctive o h, targetBudget_requires early (targets_self t)⟩, ?_⟩
  intro i x mem p hp
  obtain ⟨lt, u, rfl, hu⟩ := targetBudget_mem.mp mem
  exact ⟨test_conjunctive p.out (h.target hu),
    targetBudget_requires ((scope i p hp).1.weaken (Nat.le_of_lt lt)) hu⟩

/-- The expansion count for a single negative target is bounded by
the product of the register count and the size of the target. -/
theorem discharge_polar_output_le {lookup : Nat → Option (Port (ι ⊕ Nat) d K)}
    {o : Output (ι ⊕ Nat) d K} {t : T} {fuel n : Nat}
    {r : Circuit (Test ι d K)} {s : Seen d K}
    (scope : ∀ i p, lookup i = some p → Earlier i p) (early : EarlierOut m o)
    (h : Polar false t)
    (found : discharge lookup fuel (o.test t) = some (r, s, n)) :
    n ≤ m * StructuralDecisions.nodes t := by
  obtain ⟨B, size, cover, closed⟩ := polar_budget scope early h
  exact Nat.le_trans (discharge_work_le B cover closed found) size

end Yulang.Demand.Interface.Dag
