import CycleHead660

open C656OrdinaryData C656OrdinaryArgument C656OrdinaryElection
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C654
open I133

namespace C660
set_option maxRecDepth 30000
set_option maxHeartbeats 45000000
set_option cbv.maxSteps 11000000
attribute [local cbv_eval] String.contains_char_eq

private def whereLine := "    where L('a, a = e)"
private def methodLine := "    our x.v y = \"\""

theorem authored_where660 : OriginalWhereWritten cyclicFile cyclicBlock actualHead [whereClause] := by
  refine ⟨child_head_written,hText,[whereLine,methodLine],by cbv,?_⟩
  have pref : ([whereLine,methodLine].takeWhile (·.startsWith "    where ")) = [whereLine] := by cbv
  rw [pref]
  have site : tokenSite cyclicBlock (hText ++ "\n") whereLine = whereClause.span := by cbv
  have span : sliceWritten cyclicFile whereClause.span whereLine :=
    ⟨rfl,by decide,by decide,by cbv⟩
  have word : parseWhere2 whereLine = some whereClause.clause := by cbv
  have line : whereClause.clause.emit = whereLine := by cbv
  have distinct : RowBinderOutOfWhere actualHead whereClause.clause := by decide
  have name := WhereWindowsWritten.step word line distinct (site.symm ▸ span)
    (.nil ((hText ++ "\n") ++ whereLine ++ "\n"))
  simpa only [site] using name

theorem child_where : readOriginalWhere cyclicFile cyclicBlock = some (actualHead,[whereClause]) :=
  (original_where_exact _ _ _ _).mpr authored_where660

theorem source_cycle_written :
    WhereCycleWritten actualHead receiver [whereClause] := by
  refine ⟨⟨.captureOrMatch,?_,by decide⟩,whereClause,List.mem_cons_self,"a",List.mem_cons_self,?_⟩
  · exact .recordValue "n" (.capture "a" (.cycle 13))
  · exact .inRecord "n" (.capture "a" 13)

#print axioms child_where
#print axioms source_cycle_written

end C660
