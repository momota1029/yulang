import Yulang.DemandCost
import Yulang.DemandRealization

/-!
# Lower bounds over the actual binding judgment

There is no need to assume that a competing plan handles every upward
predicate. It is enough to test one expression in all binding environments.
These environments include unrestricted semantic signature instantiators,
so the quantifier does not restrict them to images of source elaboration.
-/

namespace Yulang.Demand

open RecursiveEffects SignedStructural
open Inference (Comp)

variable {d : Nat} {K Op : Type} [DecidableEq K]
local notation "M" => model d K
local notation "V" => rowView d K
local notation "C" => Comp M

/-- Probe either class of right-hand side, preserving the supplied computations. -/
def probe (v : Bool) : Expr Op K (Fin d) :=
  if v then .var 0 else .branch (.lit .bool) (.var 0) (.var 0)

omit [DecidableEq K] in
@[simp] theorem probe_value (v : Bool) :
    (probe v : Expr Op K (Fin d)).isValue = v := by
  cases v <;> rfl

variable (s : Op → Signature (model d K) K)

theorem probe_iff (v : Bool) (Γ : List (Binding M Op K (Fin d))) (c : C) :
    Typing M V s Γ (probe v) c ↔ BindingLookup M V s Γ 0 c := by
  cases v with
  | true => exact Typing.var_iff ..
  | false =>
    have g : Typing M V s Γ (.lit .bool) (.base .bool, c.2) := .lit ⟨.refl _, row_bottom _⟩
    simp only [probe, Bool.false_eq_true, ite_false, branch_iff, g, true_and, and_self,
      Typing.var_iff]

private theorem finite_test (v : Bool) (xs : List C) :
    ∃ Γ, ∀ c, Typing M V s Γ (probe v) c ↔ ∃ a ∈ xs, Comp.le M a c := by
  obtain ⟨Γ, eq⟩ := realize s (xs.map (fun a => (0, a)))
  refine ⟨Γ, fun c => ?_⟩
  rw [probe_iff, eq]
  simp only [List.mem_map, Prod.mk.injEq, true_and, exists_eq_right]

/-- Each successful conjunction supplies its own finite test environment. -/
private theorem lift_implication (v : Bool) (left right : List (List C))
    (implies : ∀ Γ, (∃ xs ∈ left, ∀ p ∈ xs, Typing M V s Γ (probe v) p) →
      ∃ xs ∈ right, ∀ p ∈ xs, Typing M V s Γ (probe v) p)
    (R : C → Prop) (up : ∀ {x y}, R x → Comp.le M x y → R y) :
    (∃ xs ∈ left, ∀ p ∈ xs, R p) → ∃ xs ∈ right, ∀ p ∈ xs, R p := by
  rintro ⟨xs, hx, ok⟩
  obtain ⟨Γ, eq⟩ := finite_test s v xs
  obtain ⟨ys, hy, sat⟩ := implies Γ ⟨xs, hx, fun p hp =>
    (eq _).mpr ⟨p, hp, .refl _, row_refl _⟩⟩
  refine ⟨ys, hy, fun p hp => ?_⟩
  obtain ⟨a, ha, le⟩ := (eq _).mp (sat p hp)
  exact up (ok a ha) le

/-- Optimal number of alternatives AND total number of occurrences in a
positive DNF plan. A competitor can use arbitrary computations as tests. -/
theorem optimal (v : Bool) (ε : Directed.Row d K) (ds : List C) (other : List (List C))
    (same : ∀ Γ,
      ((∃ xs ∈ other, ∀ p ∈ xs, Typing M V s Γ (probe v) p) ↔
        Typing M V s Γ (probe v) (meet (targets ds), ε) ∨
        v = true ∧ ∀ t ∈ targets ds, Typing M V s Γ (probe v) (t, []))) :
    (schedule v ε (targets ds)).length ≤ other.length ∧
    (schedule v ε (targets ds)).flatten.length ≤ other.flatten.length := by
  let plan := schedule v ε (targets ds)
  have agree (Γ) :
      (∃ xs ∈ other, ∀ p ∈ xs, Typing M V s Γ (probe v) p) ↔
      ∃ xs ∈ plan, ∀ p ∈ xs, Typing M V s Γ (probe v) p :=
    (same Γ).trans (schedule_iff v ε _ (targets_ne ds)
      (Typing M V s Γ (probe v)) (fun h le => widen h le)).symm
  have all (R : C → Prop) (up : ∀ {x y}, R x → Comp.le M x y → R y) :
      (∃ xs ∈ other, ∀ p ∈ xs, R p) ↔ ∃ xs ∈ plan, ∀ p ∈ xs, R p :=
    ⟨lift_implication s v _ _ (fun Γ => (agree Γ).mp) R up,
     lift_implication s v _ _ (fun Γ => (agree Γ).mpr) R up⟩
  exact ⟨schedule_minimal _ _ _ _ all, schedule_cost_minimal _ _ _ _ all⟩

end Yulang.Demand
