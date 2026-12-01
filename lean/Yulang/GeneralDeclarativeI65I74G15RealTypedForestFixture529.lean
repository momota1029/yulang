import Yulang.GeneralDeclarativeI65I74G15ExistingSelectedForest529
import Yulang.GeneralDeclarativeI65I74G07UnretainedEvents509

set_option maxHeartbeats 18000000
set_option maxRecDepth 16000
namespace Yulang.GeneralDeclarativeI65.I72.OriginalWhere529.Fixture

open ResidualScope508.Counterexample509
open CommonRoleOutermostResolver (Tree)

def g15RealExistingTree529 := sourceWhereOfPriorActualTree529 selectedTree509

theorem a_real_compound_selected_source_and_its_existing_scoped_child_reappear_exactly529 :
    g15RealExistingTree529.event = parentEvent509 ∧
    g15RealExistingTree529.report.tree = Tree.selected 81 [Tree.selected 82 []] ∧
    g15RealExistingTree529.needs = [] ∧
    g15RealExistingTree529.event.kids[0]? = some child509 ∧
    (g15RealExistingTree529.report.clauses[0]?.map ClauseWire529.childOccurrence) = some [61,4,0] := by
  exact ⟨rfl,by
    have h := (old_actual_dictionary_tree_replays_as_same_G15_diagnostic_tree_without_new_support529 selectedTree509).1
    simpa [g15RealExistingTree529,fullDict509,GeneralDeclarativeWitnessTree349.dictionaryTree,
      GeneralDeclarativeWitnessTree349.dictionaryForest] using h,rfl,rfl,rfl⟩

theorem the_original_legacy_certificate_has_one_real_child_not_an_inserted_producer529 :
    checkWhereReport529 g15RealExistingTree529.event.frame g15RealExistingTree529.trees
      g15RealExistingTree529.report = true ∧
    checkWhereReport529 g15RealExistingTree529.event.frame g15RealExistingTree529.trees
      {g15RealExistingTree529.report with tree := .selected 81 [.selected 82 [],.selected 81 []]} = false := by
  decide +kernel

end Yulang.GeneralDeclarativeI65.I72.OriginalWhere529.Fixture
