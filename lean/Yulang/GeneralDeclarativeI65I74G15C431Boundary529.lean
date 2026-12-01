import Yulang.GeneralDeclarativeI65I74G15WhereAt529
import Yulang.GeneralDeclarativeI65I74StructuralWhereEntry431

set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.OriginalWhere529

open StructuralWhere431
open RetainedFull445 (liftProblem)

def originalC431WhereWitness529 {s : State} {q : Request} (a : ActualPair s q) :
    SameSourceWhere529 R15.named426 (liftProblem ⟨s,q⟩) a.parent.frame where
  event := a.parent
  frameExact := rfl
  needs := []
  trees := [a.childTree]
  safe := a.pair.root.safe s.b6
  selected := parent_picked431 a
  support := .nil
  children := (OriginalWhereFromSource431 a).1.symm ▸ sourceForest431 a

theorem existing_actual_C431_singleton_recovers_the_identical_source_tree529
    {s : State} {q : Request} (a : ActualPair s q) :
    (originalC431WhereWitness529 a).report.tree = a.report.tree ∧
      DiagnosticClause529 a.parent.frame (originalC431WhereWitness529 a).report :=
  ⟨rfl,exact_selected_report_preserves_every_original_clause_and_child529
    (originalC431WhereWitness529 a)⟩

end Yulang.GeneralDeclarativeI65.I72.OriginalWhere529
