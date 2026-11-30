import Yulang.GeneralDeclarativeI65I74G15SupportSeparation529

set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.OriginalWhere529

open GeneralDeclarativeI65 (AuthoredBodyFrame393 OriginalWhereRequest400)
open RetainedFull445 (FullProblem)
open CommonRoleOutermostResolver (Tree)

theorem an_actual_raw_K2_where_child_is_rejected_at_its_diagnostic_slot_and_cannot_produce_support529
    {R : SourcePrimitives} {p : FullProblem}
    {f : AuthoredBodyFrame393 p.old.state.core p.old.root}
    (x : SameSourceWhere529 R p f) (i : Nat) (c : GeneralDeclarations.Clause)
    (clause : f.decl.requirements[i]? = some c)
    (loop : RootCycle p.old.state (OriginalWhereRequest400 p.old.root i (f.whereFor c))) :
    x.trees[i]? = some Tree.rejected ∧
    ∀ (j : Nat) (need : OutputNeed p.old.state), x.needs[j]? = some need →
      need.producer ≠ OriginalWhereRequest400 p.old.root i (f.whereFor c) := by
  obtain ⟨t,e,displays,⟨trace⟩⟩ :=
    every_original_clause_has_its_independent_diagnostic_derivation_at_the_same_ordinal529 x i c clause
  have rejects := root_k2_forces_original_trace_verdict loop trace
  refine ⟨rejects ▸ displays,?_⟩
  intro j need slot same
  have supported := x.support.atOriginal j slot
  exact exact_output_support_cannot_use_root_k2 supported (same.symm ▸ loop)

end Yulang.GeneralDeclarativeI65.I72.OriginalWhere529
