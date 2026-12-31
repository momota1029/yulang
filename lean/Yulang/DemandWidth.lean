import Yulang.DemandBudget
import Yulang.DemandSeparation

/-!
# Realizable wide frontiers

The full-scan cost is attainable on arbitrarily many individually valid
uses of a single expression. Its width cannot be bounded by counting
distinct definitions. The cost below counts comparison calls only.
-/

namespace Yulang.Demand

open SignedStructural RecursiveEffects
open Inference (Comp)
open StructuralDecisions (checkSigned checkSigned_rejects)
open DemandSeparation (demand)

variable {d : Nat} {K Op : Type} [DecidableEq K]
local notation "M" => model d K
local notation "V" => rowView d K
local notation "C" => Comp M

theorem wide (s : Op → Signature M K) (Γ : List (Binding M Op K (Fin d))) (n : Nat)
    (positive : 0 < n) :
    ∃ ds : List C, ds.length = n ∧
      (∀ c ∈ ds, Typing M V s Γ (.lam (.var 0)) c) ∧
      (targets ds).length = n ∧
      DemandFront.scanBudget checkSigned (requests ds) + n = n * n := by
  let ds := (List.range n).map (fun i => ((demand d K i, []) : C))
  have len : ds.length = n := by simp [ds]
  have req : requests ds = (List.range n).map (demand d K) := by
    have nonempty : ds ≠ [] := List.ne_nil_of_length_pos (len.symm ▸ positive)
    have eq : requests ds = ds.map Prod.fst := by
      cases hds : ds with
      | nil => exact False.elim (nonempty hds)
      | cons => rfl
    rw [eq]
    simp [ds, Function.comp_def]
    rfl
  have anti : (requests ds).Pairwise
      (fun a b => checkSigned a b = false ∧ checkSigned b a = false) := by
    rw [req, List.pairwise_map]
    apply (List.nodup_range (n := n)).imp
    intro i j neq
    simp only [checkSigned_rejects, DemandSeparation.incomparable]
    exact ⟨neq, Ne.symm neq⟩
  refine ⟨ds, len, ?_, ?_, ?_⟩
  · intro c hc
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc
    exact DemandSeparation.accepts s Γ i
  · rw [targets, DemandFront.prune_of_antichain _ _ anti, req, List.length_map, List.length_range]
  · have h := DemandFront.scanBudget_wide _ _ anti
    rw [req, List.length_map, List.length_range] at h
    rw [req]
    exact h

end Yulang.Demand
