import Yulang.GeneralDeclarativeI65I74G18PathRead532
import Yulang.GeneralDeclarativeI65I74G18C438Bridge532

set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.CompletedRelease532
open WhereAssociated432 (ActualForestTraceAt432)
open OriginalHandoff530 (eventRows530 traceRows530 forestRows530)

noncomputable def beforeChild532 {R : SourcePrimitives} {s : State} {qs ts}
    (forest : WhereForest R s qs ts) (i : Nat) : Option Nat :=
  match forest,i with
  | .nil,_ => none
  | .cons _ _,0 => some 0
  | .cons first rest,i+1 => (beforeChild532 rest i).map ((traceRows530 first).length + ·)

theorem sibling_prefix_keeps_the_actual_where_child_block532
    {R : SourcePrimitives} {s : State} {qs ts i q t e}
    {f : WhereForest R s qs ts} {tr : SourceTrace R s q t (some e)}
    (hit : ActualForestTraceAt432 R s f i tr) :
    ∃ (before after : List (RetainedEquation s)),
      forestRows530 f = before ++ traceRows530 tr ++ after ∧
      beforeChild532 f i = some before.length := by
  induction hit with
  | here first rest => exact ⟨[],forestRows530 rest,rfl,rfl⟩
  | there first hit ih =>
    obtain ⟨p,suf,rows,offset⟩ := ih
    refine ⟨traceRows530 first ++ p,suf,?_,?_⟩
    · change traceRows530 first ++ forestRows530 _ = _
      rw [rows]
      simp only [List.append_assoc]
    · simp [beforeChild532,offset]

noncomputable def beforeWherePath532 {R : SourcePrimitives} {s : State} {q t e}
    (root : SourceTrace R s q t (some e)) (path : List Nat) : Option Nat :=
  match path with
  | [] => some 0
  | i :: rest =>
    match root with
    | .selected _ _ _ _ kids => do
      let first ← pickOriginalChild532 kids i
      let siblings ← beforeChild532 kids i
      let below ← beforeWherePath532 first.source rest
      return q.demand.outputs.length + siblings + below

theorem whole_prefix_keeps_original_descendant_block_and_offset532
    {R : SourcePrimitives} {s : State} {q t e k kt ke path}
    {root : SourceTrace R s q t (some e)} {leaf : SourceTrace R s k kt (some ke)}
    (hit : CompletedWherePath532 R s root path leaf) :
    ∃ (before after : List (RetainedEquation s)),
      traceRows530 root = before ++ traceRows530 leaf ++ after ∧
      beforeWherePath532 root path = some before.length := by
  induction hit with
  | here tr => exact ⟨[],[],by simp,rfl⟩
  | @step q t e k kt ke l lt le i rest root first leaf atChild tail ih =>
    cases root with
    | selected _ _ _ _ kids =>
      change ActualForestTraceAt432 R s kids i first at atChild
      obtain ⟨siblings,following,firstRows,firstBefore⟩ :=
        sibling_prefix_keeps_the_actual_where_child_block532 atChild
      obtain ⟨below,above,belowRows,belowBefore⟩ := ih
      refine ⟨eventRows530 e ++ siblings ++ below,above ++ following,?_,?_⟩
      · change eventRows530 e ++ forestRows530 kids = _
        rw [firstRows,belowRows]
        simp only [List.append_assoc]
      · simp [beforeWherePath532,pick_exact_original_child_complete532 atChild,
          firstBefore,belowBefore,eventRows530,Option.bind,Nat.add_assoc]

theorem original_where_path_has_a_canonical_literal_postwrite_index532
    {R : SourcePrimitives} (pre : FullState) {root : OriginalCompleted532 R pre.base}
    (out : OriginalCompletedOutput532 root) :
    ∃ before, beforeWherePath532 root.seen.source out.path = some before ∧
      (completedPost532 pre root).retained[(pre.retained.length+before)+out.output.val]? = some out.row := by
  obtain ⟨prefixRows,suffixRows,rewritten,offset⟩ :=
    whole_prefix_keeps_original_descendant_block_and_offset532 out.atOriginal
  refine ⟨prefixRows.length,offset,?_⟩
  have hit : (pre.retained ++ traceRows530 root.seen.source)[pre.retained.length+prefixRows.length+out.output.val]? = some (out.row : RetainedEquation pre.base) := by
    rw [rewritten]
    have concat : pre.retained ++ (prefixRows ++ traceRows530 out.source ++ suffixRows) =
        (pre.retained ++ prefixRows) ++ (traceRows530 out.source ++ suffixRows) := by
      simp only [List.append_assoc]
    rw [concat]
    have atLeast : (pre.retained ++ prefixRows).length ≤ pre.retained.length+prefixRows.length+out.output.val := by
      simp
    rw [List.getElem?_append_right atLeast]
    simp only [List.length_append,Nat.add_sub_cancel_left]
    have leaf := root_output_stays_at_its_original_output_ordinal532 out.source out.output
    have less : out.output.val < (traceRows530 out.source).length :=
      (List.getElem?_eq_some_iff.mp leaf).choose
    rw [List.getElem?_append_left less]
    exact leaf
  exact hit

end Yulang.GeneralDeclarativeI65.I72.CompletedRelease532
