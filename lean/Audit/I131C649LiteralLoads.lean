import Audit.I131C649LiteralFiles
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open I125Upper643
set_option maxRecDepth 6000
set_option maxHeartbeats 900000
private def vacantBlock649 : Block := ⟨"",⟨"",0,0,0⟩⟩
private def nestedMod1 : Block := (nestedRootBlocks649[0]?).getD vacantBlock649
private def nestedMod2 : Block := (nestedRootBlocks649[1]?).getD vacantBlock649
private def nestedEnum : Block := (nestedRootBlocks649[2]?).getD vacantBlock649
def nestedChild1 : DirectChild := ⟨"nestedgood",nestedMod1.origin,nestedGoodFile649,nestedGoodBlocks649⟩
def nestedChild2 : DirectChild := ⟨"nestedother",nestedMod2.origin,nestedOtherFile649,nestedOtherBlocks649⟩
def nestedActual649 : ReadEntry := ⟨nestedRootFile649,[nestedMod1,nestedMod2],[nestedChild1,nestedChild2],[],nestedRootBlocks649.drop 2⟩
private theorem nested_child1_649 : ChildWritten nestedFiles648 nestedMod1 nestedChild1 := by
  rw [nested_bundle_exact649]
  refine ⟨(direct_mod_exact _ _).mp (show readDirectMod nestedMod1 = some "nestedgood" from rfl),rfl,rfl,rfl,?_⟩
  exact (original_blocks_exact _ _).mp nestedGood_blocks649

private theorem nested_child2_649 : ChildWritten nestedFiles648 nestedMod2 nestedChild2 := by
  rw [nested_bundle_exact649]
  refine ⟨(direct_mod_exact _ _).mp (show readDirectMod nestedMod2 = some "nestedother" from rfl),rfl,rfl,rfl,?_⟩
  exact (original_blocks_exact _ _).mp nestedOther_blocks649

theorem nested_loaded649 : readEntry nestedFiles648 "entry.yu" = some nestedActual649 := by
  apply (direct_entry_exact _ _ _).mpr
  have h1 : nestedMod1.text.startsWith "mod " = true := by exact String.startsWith_string_iff.mpr (by decide)
  have h2 : nestedMod2.text.startsWith "mod " = true := by exact String.startsWith_string_iff.mpr (by decide)
  have k1 : nestedMod1.text.startsWith "use " = false := by exact String.startsWith_string_eq_false_iff.mpr (by decide)
  have k2 : nestedMod2.text.startsWith "use " = false := by exact String.startsWith_string_eq_false_iff.mpr (by decide)
  have h3 : nestedEnum.text.startsWith "mod " = false := by exact String.startsWith_string_eq_false_iff.mpr (by decide)
  have k3 : nestedEnum.text.startsWith "use " = false := by exact String.startsWith_string_eq_false_iff.mpr (by decide)
  refine ⟨⟨"entry","entry",rfl,rfl⟩,?_,⟨nestedRootBlocks649,(original_blocks_exact _ _).mp nestedRoot_blocks649,?_,rfl⟩,?_,?_,?_⟩
  · rw [nested_bundle_exact649]; rfl
  · change [nestedMod1,nestedMod2] =
      (nestedMod1::nestedMod2::nestedEnum::nestedRootBlocks649.drop 3).takeWhile _
    simp [List.takeWhile,h1,h2,h3,k3]
  · change Corresponds (ChildWritten nestedFiles648) ([nestedMod1,nestedMod2].filter _) _
    simp [h1,h2,Corresponds,nestedActual649,nested_child1_649,nested_child2_649]
  · change Corresponds UseWritten ([nestedMod1,nestedMod2].filter _) []
    simp [k1,k2,Corresponds]
  · refine ⟨by decide, ?_, ?_,?_,?_⟩
    · intro c h; change c ∈ [nestedChild1,nestedChild2] at h
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl <;> decide
    · intro c h; change c ∈ [nestedChild1,nestedChild2] at h
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl
      · intro b hb; change b ∈ nestedGoodBlocks649 at hb
        simp only [nestedGoodBlocks649,List.mem_cons,List.not_mem_nil,or_false] at hb
        subst b; exact String.startsWith_string_eq_false_iff.mpr (by decide)
      · intro b hb; change b ∈ nestedOtherBlocks649 at hb
        simp only [nestedOtherBlocks649,List.mem_cons,List.not_mem_nil,or_false] at hb
        subst b; exact String.startsWith_string_eq_false_iff.mpr (by decide)
    · intro u hu; exact False.elim (List.not_mem_nil hu)
    · intro impossible; cases impossible

private def directMod1 : Block := (directRootBlocks649[0]?).getD vacantBlock649
private def directMod2 : Block := (directRootBlocks649[1]?).getD vacantBlock649
private def directEnum : Block := (directRootBlocks649[2]?).getD vacantBlock649
def directChild1 : DirectChild := ⟨"directgood",directMod1.origin,directGoodFile649,directGoodBlocks649⟩
def directChild2 : DirectChild := ⟨"directother",directMod2.origin,directOtherFile649,directOtherBlocks649⟩
def directActual649 : ReadEntry := ⟨directRootFile649,[directMod1,directMod2],[directChild1,directChild2],[],directRootBlocks649.drop 2⟩
private theorem direct_child1_649 : ChildWritten directFiles648 directMod1 directChild1 := by
  rw [direct_bundle_exact649]
  refine ⟨(direct_mod_exact _ _).mp (show readDirectMod directMod1 = some "directgood" from rfl),rfl,rfl,rfl,?_⟩
  exact (original_blocks_exact _ _).mp directGood_blocks649

private theorem direct_child2_649 : ChildWritten directFiles648 directMod2 directChild2 := by
  rw [direct_bundle_exact649]
  refine ⟨(direct_mod_exact _ _).mp (show readDirectMod directMod2 = some "directother" from rfl),rfl,rfl,rfl,?_⟩
  exact (original_blocks_exact _ _).mp directOther_blocks649

theorem direct_loaded649 : readEntry directFiles648 "entry.yu" = some directActual649 := by
  apply (direct_entry_exact _ _ _).mpr
  have h1 : directMod1.text.startsWith "mod " = true := by exact String.startsWith_string_iff.mpr (by decide)
  have h2 : directMod2.text.startsWith "mod " = true := by exact String.startsWith_string_iff.mpr (by decide)
  have k1 : directMod1.text.startsWith "use " = false := by exact String.startsWith_string_eq_false_iff.mpr (by decide)
  have k2 : directMod2.text.startsWith "use " = false := by exact String.startsWith_string_eq_false_iff.mpr (by decide)
  have h3 : directEnum.text.startsWith "mod " = false := by exact String.startsWith_string_eq_false_iff.mpr (by decide)
  have k3 : directEnum.text.startsWith "use " = false := by exact String.startsWith_string_eq_false_iff.mpr (by decide)
  refine ⟨⟨"entry","entry",rfl,rfl⟩,?_,⟨directRootBlocks649,(original_blocks_exact _ _).mp directRoot_blocks649,?_,rfl⟩,?_,?_,?_⟩
  · rw [direct_bundle_exact649]; rfl
  · change [directMod1,directMod2] =
      (directMod1::directMod2::directEnum::directRootBlocks649.drop 3).takeWhile _
    simp [List.takeWhile,h1,h2,h3,k3]
  · change Corresponds (ChildWritten directFiles648) ([directMod1,directMod2].filter _) _
    simp [h1,h2,Corresponds,directActual649,direct_child1_649,direct_child2_649]
  · change Corresponds UseWritten ([directMod1,directMod2].filter _) []
    simp [k1,k2,Corresponds]
  · refine ⟨by decide, ?_, ?_,?_,?_⟩
    · intro c h; change c ∈ [directChild1,directChild2] at h
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl <;> decide
    · intro c h; change c ∈ [directChild1,directChild2] at h
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl
      · intro b hb; change b ∈ directGoodBlocks649 at hb
        simp only [directGoodBlocks649,List.mem_cons,List.not_mem_nil,or_false] at hb
        subst b; exact String.startsWith_string_eq_false_iff.mpr (by decide)
      · intro b hb; change b ∈ directOtherBlocks649 at hb
        simp only [directOtherBlocks649,List.mem_cons,List.not_mem_nil,or_false] at hb
        subst b; exact String.startsWith_string_eq_false_iff.mpr (by decide)
    · intro u hu; exact False.elim (List.not_mem_nil hu)
    · intro impossible; cases impossible

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
