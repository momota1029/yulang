import ActualWhereWindows658

open C658SourceWhere
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653

namespace C658SourceWhere
set_option maxRecDepth 14000
set_option maxHeartbeats 10000000
set_option cbv.maxSteps 1400000
attribute [local cbv_eval] String.contains_char_eq

private theorem no_row_binder_in_windows {f : OriginalFile} {b : Block} {h : HeadRead}
    {pre : String} {ls : List String} {ws : List WhereAt}
    (written : WhereWindowsWritten f b h pre ls ws) :
    ∀ w ∈ ws, RowBinderOutOfWhere h w.clause := by
  induction written with
  | nil _ => intro w mem; exact (List.not_mem_nil mem).elim
  | step _ _ guard _ _ ih =>
    intro w mem
    rcases List.mem_cons.mp mem with eq | prev
    · subst w
      exact guard
    · exact ih w prev

/-- The lexical boundary rejects a row-kind binder in any written ordinary
where argument before the direct capture/cycle classifier is consulted. -/
theorem original_where_excludes_distinguished_row658 {f : OriginalFile} {b : Block}
    {h : HeadRead} {ws : List WhereAt} (source : OriginalWhereWritten f b h ws) :
    ∀ w ∈ ws, h.head.binder ∉ w.clause.args.flatMap Pat.vars := by
  obtain ⟨_,_,_,_,written⟩ := source
  exact no_row_binder_in_windows written

def rowFile : OriginalFile :=
  ⟨"h.yu",(include_str "fixtures/where-row-child.yu").toUTF8⟩
def rowBlock : Block :=
  ⟨"our impl V ({w: 'a}) (A 'r):\n    where Q('r)\n    our x.v y = \"\"",⟨"h.yu",0,0,63⟩⟩

theorem actual_same_width_row_binder_rejected658 :
    readOriginalWhere rowFile rowBlock = none := by cbv

#print axioms original_where_excludes_distinguished_row658
#print axioms actual_same_width_row_binder_rejected658
end C658SourceWhere
