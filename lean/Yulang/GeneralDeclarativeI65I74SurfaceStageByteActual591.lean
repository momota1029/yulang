import Yulang.GeneralDeclarativeI65I74SurfaceStageByteCoverage591
import Yulang.GeneralDeclarativeI65I74SurfaceS2ThirdExact575

/-! The actual recursive ShowPack and Keep source share a static written
where span, even though the applications have different methods and the
independent positive predicate has no election for recursive ShowPack. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570
namespace Provenance591

open Positive S1 S1.S2 S1.S2.S3 Third575

def sameWrittenWhere : WhereSeed := ⟨2,6,⟨269,287⟩,2,key 6⟩

theorem recursive_showpack_has_byte_backed_static_where_without_a_positive_election :
    (∀ s, ¬ Selects thirdFile thirdCall s) ∧
    ∃ t p s, Emit574.emit thirdFile 10 = some t ∧
      Lower576.lower t = some p ∧ Lower578.lower t = some s ∧
      StageByteCoverage thirdFile 10 thirdCall p s ∧
      sameWrittenWhere ∈ s.whereSeeds ∧ WhereSeedBytes thirdFile sameWrittenWhere := by
  have ⟨sc,call⟩ := third_has_actual_syntax_and_call
  obtain ⟨t,p,s,em,pout,sout,cover⟩ :=
    executable_stage_outputs_byte_backed_raw_and_where_origins thirdFile 10 thirdCall sc call
  have w : OriginalWhereSeed thirdFile sameWrittenWhere :=
    ⟨captureImpl2,⟨⟨269,287⟩,⟨"a","ShowAtom"⟩⟩,rfl,rfl,rfl,
      ⟨"show_atom","a","x",⟨59,85⟩,rfl⟩,rfl,rfl⟩
  have m := (cover.1 _).mpr w
  exact ⟨the_same_S2_prefix_needs_no_positive_source_selection,t,p,s,em,pout,sout,cover,m,
    cover.2.1 _ m⟩

theorem recursive_keep_retains_the_same_static_where_without_requiring_it :
    ∃ t p s, Emit574.emit captureFile 10 = some t ∧
      Lower576.lower t = some p ∧ Lower578.lower t = some s ∧
      StageByteCoverage captureFile 10 captureCall p s ∧
      sameWrittenWhere ∈ s.whereSeeds ∧ WhereSeedBytes captureFile sameWrittenWhere ∧
      captureElection.childOrdinal = none := by
  obtain ⟨t,p,s,em,pout,sout,cover⟩ :=
    executable_stage_outputs_byte_backed_raw_and_where_origins captureFile 10 captureCall capture_scope capture_call
  have w : OriginalWhereSeed captureFile sameWrittenWhere :=
    ⟨captureImpl2,⟨⟨269,287⟩,⟨"a","ShowAtom"⟩⟩,rfl,rfl,rfl,
      ⟨"show_atom","a","x",⟨59,85⟩,rfl⟩,rfl,rfl⟩
  have m := (cover.1 _).mpr w
  exact ⟨t,p,s,em,pout,sout,cover,m,cover.2.1 _ m,rfl⟩

end Provenance591
end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570
