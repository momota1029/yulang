import Yulang.HeadDemand
import Yulang.LeafExtension

namespace Yulang.ModuleInterfaceCache.HeadDemand

open Demand

/-- An optional template lookup can record the same absent declaration
before the required call. Only the required call publishes a dependency.
Both traces have the same blocker, even with other failed lookups. -/
theorem optional_then_required {K : Type} [DecidableEq K]
    (prior : Missing K) (key : K) (later : List K) :
    (key :: key :: later).foldl Missing.wait prior =
      (key :: later).foldl Missing.wait prior := by
  have same : (prior.wait key).wait key = prior.wait key := by
    cases prior with
    | clear => simp [Missing.wait]
    | blocked j => by_cases h : key = j <;> simp [Missing.wait, h]
    | retry => rfl
  simp only [List.foldl_cons, same]

#print axioms Job.early_exact
#print axioms optional_then_required
#print axioms Yulang.UnifiedInference.LeafExtension.same_head
#print axioms Yulang.UnifiedInference.LeafExtension.observation
end Yulang.ModuleInterfaceCache.HeadDemand
