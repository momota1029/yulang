import Yulang.GeneralDeclarativeI65I74SurfaceA2I118FixtureSource620

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I118.Examples
open I118
set_option maxRecDepth 18000
set_option maxHeartbeats 1400000

theorem positive_physical_evaluation_of_decoded_original :
    evaluateFile f 11 = some (report,wire) := by rfl

theorem swapped_physical_evaluation_keeps_same_dictionary_members :
    ((evaluateFile swapped 11).map fun (r,_) => r.dict) =
      some (dictionary {s with left:=9,right:=8}) ∧
    ((evaluateFile swapped 11).map fun (_,w) => w.writes.map ClaimedWrite.value) =
      some [3,2,2] := by
  exact ⟨rfl,rfl⟩

theorem true_overlap_and_late_mismatch_run_to_no_positive_outcome :
    evaluateFile multiple 12 = none ∧ evaluateFile late 11 = none := by
  exact ⟨rfl,rfl⟩

theorem exact_positive_physical_claim : ExactPhysical f 11 0 c "seed" s report wire := by
  let anchor : SurfaceA1Goal570.Located Row := ⟨⟨650,687⟩,⟨.call c,none⟩⟩
  let en : SurfaceA1Goal570.Located Row := ⟨⟨0,15⟩,⟨.enum "seed" "one",none⟩⟩
  let a : SurfaceA1Goal570.Located Row := ⟨⟨496,648⟩,⟨.impl parent,some whereR⟩⟩
  let al : SurfaceA1Goal570.Located Row := ⟨⟨344,416⟩,⟨.impl left,none⟩⟩
  let ar : SurfaceA1Goal570.Located Row := ⟨⟨418,494⟩,⟨.impl right,none⟩⟩
  refine ⟨positive_in_independent_reference,anchor,en,a,al,ar,parent,left,right,whereL,whereR,
    ⟨"out",.outVar "x"⟩,rfl,rfl,⟨rfl,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl⟩,rfl,rfl,rfl,?_,
    rfl,rfl,rfl,rfl,rfl,?_,?_,?_,rfl,rfl,?_⟩
  · rfl
  · exact ordered_original_tape_is_exact f (.root c.method)
  · exact ordered_original_tape_is_exact f (.child whereL.role "seed")
  · exact ordered_original_tape_is_exact f (.child whereR.role "seed")
  · exact assigned_ground_state_really_fits_the_three_physical_writes
      (n:=12) (q:=11) (owner:=10) (e:=0) (by decide) (by decide) _ _ _ 2 3 2

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I118.Examples
