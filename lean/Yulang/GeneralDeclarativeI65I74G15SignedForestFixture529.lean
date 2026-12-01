import Yulang.GeneralDeclarativeI65I74G15ExistingSignedForest529
import Yulang.GeneralDeclarativeI65I74G12ActualSignedDefault526

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 80000000
set_option maxRecDepth 64000
namespace Yulang.GeneralDeclarativeI65.I72.OriginalWhere529.Fixture

open OriginalDefault526 OriginalDefault526.Fixture
open OriginalElection524 OriginalElection524.Fixture
open WholeMerge517 WholeMerge517.Fixture
open CandidateTape485
open CommonRoleOutermostResolver (Tree Dictionary)
open GeneralDeclarativeWitnessTree349 (eqTree eq_tree dictionaryForest)
open GeneralDeclarativeI65 (frameWhereKids400)

theorem actual_signed_compilation_supplies_an_original_G15_where_forest_with_the_same_parent_and_child529 :
    ∃ r, actualSignedDefaultRun526 [signedDefaultHeadCatalogue526] [signedDefaultChild526] = some r ∧
      r.tree = Tree.selected 81 [Tree.selected 82 []] ∧
      ∃ (seat : Seat524) (f : SelectedOutputFrame526
          (signedDefaultReader526 [signedDefaultHeadCatalogue526]) seat) (ds : List Dictionary),
        r.tree = .selected f.frame.decl.id (dictionaryForest ds) ∧
        Nonempty (WhereForest priorCertifiedSelection529
          (originalWhereSource526 [signedDefaultChild526]).old.state
          (frameWhereKids400 f.frame) (dictionaryForest ds)) := by
  have tested :
      (actualSignedDefaultRun526 [signedDefaultHeadCatalogue526] [signedDefaultChild526]).map
        (fun r => eqTree r.tree (.selected 81 [.selected 82 []])) = some true := by
    decide +kernel
  obtain ⟨r,run,yes⟩ := Option.map_eq_some_iff.mp tested
  have good := (eq_tree _ _).mp yes
  have run' := run
  unfold actualSignedDefaultRun526 at run'
  obtain ⟨⟨coords,receipt⟩,_,compiled⟩ := Option.bind_eq_some_iff.mp run'
  obtain ⟨seat,f,ds,_,tree,children⟩ :=
    the_old_signed_G12_emission_provides_the_same_real_where_forest_for_G15_529
      (signedDefaultReader526 [signedDefaultHeadCatalogue526]) signedDefaultChecked526
      openLowerDefinedPositions519 openLowerDefinedRel519 coords outerPermission520 receipt
      [signedDefaultChild526] r compiled
  exact ⟨r,run,good,seat,f,ds,tree,children⟩

end Yulang.GeneralDeclarativeI65.I72.OriginalWhere529.Fixture
