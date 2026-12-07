import Yulang.I143UniformBundles681

namespace Yulang.I143.C681.UniformBundlesAudit
open Common (Row)
open StableTagSupport (support close supported)
open UniformBundles (commonBundle)

def twoNode : CommonSyntax.Graph Row (Fin 2) := fun i =>
  if i = 0 then .variant 4 1 else .inter (.variant 12 0) (.record 88 0 .emptyRecord)

theorem exact_support_with_cycle : support twoNode = [4,12] := by rfl

theorem cycle_all_depths : supported (close twoNode (0 : Fin 2)) [4,12] := by
  rw [← exact_support_with_cycle]
  exact StableTagSupport.close_supported twoNode 0

theorem fixed_palette_for_cycle (k : Nat) :
    (∀ xs, xs.length ≤ k → ArgumentProjection.guards (close twoNode (0 : Fin 2))
      (ArgumentProjection.knownDomain (commonBundle xs))) ↔
    (∀ xs, xs.length ≤ k → TagSlots.alphabet [4,12] k xs →
      ArgumentProjection.guards (close twoNode (0 : Fin 2))
        (ArgumentProjection.knownDomain (commonBundle xs))) :=
  UniformBundles.uniform_finite_test _ _ cycle_all_depths k

end Yulang.I143.C681.UniformBundlesAudit

#print axioms Yulang.I143.C681.StableTagSupport.eval_support
#print axioms Yulang.I143.C681.StableTagSupport.graph_support
#print axioms Yulang.I143.C681.StableTagSupport.close_observe
#print axioms Yulang.I143.C681.StableTagSupport.close_supported
#print axioms Yulang.I143.C681.StableTagSupport.branch_support
#print axioms Yulang.I143.C681.StableTagSupport.guarded_support
#print axioms Yulang.I143.C681.UniformBundles.bundle_observe
#print axioms Yulang.I143.C681.UniformBundles.domain_observe
#print axioms Yulang.I143.C681.UniformBundles.guard_stable
#print axioms Yulang.I143.C681.UniformBundles.uniform_finite_test
#print axioms Yulang.I143.C681.UniformBundles.closed_block_test
#print axioms Yulang.I143.C681.UniformBundles.one_failed_bundle_refutes
#print axioms Yulang.I143.C681.UniformBundlesAudit.exact_support_with_cycle
#print axioms Yulang.I143.C681.UniformBundlesAudit.fixed_palette_for_cycle
