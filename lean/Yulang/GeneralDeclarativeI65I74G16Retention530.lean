import Yulang.GeneralDeclarativeI65I74G16Route530

set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.OriginalHandoff530
open GeneralDeclarativeI65 (AuthoredBodyFrame393)
open GeneralDeclarations (OutputBinder Equation)
open CommonNominalFullCarrier (Ty Equivalent subtype_trans)
open OriginalWhere529 (SameSourceWhere529)
open RetainedFull445 (FullProblem eventRow)

def appendActualHandoff530 (s : FullState) (rows : List (RetainedEquation s.base)) : FullState :=
  ⟨s.base,s.retained ++ rows⟩

theorem all_and_only_original_and_new_row_obligations_after_append530
    (s : FullState) (rows : List (RetainedEquation s.base)) (m : Model) :
    FitsFull (appendActualHandoff530 s rows) m ↔ FitsFull s m ∧ ∀ r ∈ rows, r.Means m := by
  constructor
  · intro h
    exact ⟨⟨h.1,fun r mem => h.2 r (List.mem_append_left _ mem)⟩,
      fun r mem => h.2 r (List.mem_append_right _ mem)⟩
  · rintro ⟨old,added⟩
    exact ⟨old.1,fun r mem => (List.mem_append.mp mem).elim (old.2 r) (added r)⟩

theorem exact_original_row_pair_obligations_are_in_the_appended_state530
    {R : SourcePrimitives} {p : FullProblem}
    {f : AuthoredBodyFrame393 p.old.state.core p.old.root} {x : SameSourceWhere529 R p f}
    (old : List (RetainedEquation p.old.state)) {rs : List (OriginalRoute530 x)} {r : OriginalRoute530 x}
    (inOrder : r ∈ rs) (m : Model)
    (fit : FitsFull (appendActualHandoff530 ⟨p.old.state,old⟩ (routeRows530 rs)) m) :
    r.source.Means m ∧ r.receiver.Means m := by
  have obligations :=
    (all_and_only_original_and_new_row_obligations_after_append530 ⟨p.old.state,old⟩ (routeRows530 rs) m).mp fit
  exact ⟨obligations.2 _ (List.mem_flatMap.mpr ⟨r,inOrder,by simp⟩),
    obligations.2 _ (List.mem_flatMap.mpr ⟨r,inOrder,by simp⟩)⟩

/-- The two original typed rows have equivalent values in a model of the
same appended state. No equality of values was used to pick the rows,
and no satisfiability of the new state follows merely from a trace. -/
theorem actual_sibling_and_producer_agree_at_the_same_shared_target_after_append530
    {R : SourcePrimitives} {p : FullProblem}
    {f : AuthoredBodyFrame393 p.old.state.core p.old.root} {x : SameSourceWhere529 R p f}
    {binder : OutputBinder} {body : Equation} {a : OriginalProducer530 x binder body}
    (u : OriginalSiblingUse530 a) (old : List (RetainedEquation p.old.state)) {rs : List (OriginalRoute530 x)}
    (inOrder : OriginalRoute530.sibling a u ∈ rs) (m : Model)
    (fit : FitsFull (appendActualHandoff530 ⟨p.old.state,old⟩ (routeRows530 rs)) m) :
    ∃ v w : Ty,
      (a.event.outputs a.origin.outputIndex).receipt.actualEquation m = some (a.origin.output.target,v) ∧
      (u.event.outputs u.output).receipt.actualEquation m = some (a.origin.output.target,w) ∧
      Equivalent v w := by
  have pair := exact_original_row_pair_obligations_are_in_the_appended_state530 old inOrder m fit
  have uExact := (actual_sibling_reads_the_same_old_target_at_a_distinct_source_occurrence530 u).2.2
  obtain ⟨v,receipted,vFit⟩ := pair.1
  obtain ⟨w,received,wFit⟩ := pair.2
  have aa : (OriginalRoute530.sibling a u).source.target = a.origin.output.target :=
    congrArg GeneralSourceState.Output.target
      (actual_original_producer_keeps_lexical_location_and_request530 a).2.2.2.1
  have uu : (OriginalRoute530.sibling a u).receiver.target = a.origin.output.target := uExact
  rw [aa] at receipted vFit
  rw [uu] at received wFit
  exact ⟨v,w,receipted,received,⟨subtype_trans vFit.2 wFit.1,subtype_trans wFit.2 vFit.1⟩⟩

end Yulang.GeneralDeclarativeI65.I72.OriginalHandoff530
