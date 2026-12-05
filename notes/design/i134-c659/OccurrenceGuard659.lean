import DecisionJoin659

open C659
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655

namespace C659

private theorem ingress_has_call659 {files : List OriginalFile} {q : OriginalOccurrence}
    {p : InputRead} (w : SourceIngress files q p) :
    ∃ e b, EntryReadWritten files q.path e ∧ CallWritten e q b := by
  obtain ⟨e, er, arg, _, _⟩ := w
  obtain ⟨b, _, _, _, _, _, _, _, _, _, _, _, _, _, _, cw, _⟩ := arg
  exact ⟨e,b,er,cw⟩

/-- The raw graph has one authored occurrence per path for fixed files,
even when there are no candidates or no successful final decision. -/
theorem graph_occurrence_unique659 {files : List OriginalFile} {q q' : OriginalOccurrence}
    {g g' : SharedGraph} (first : GraphWritten files q g)
    (second : GraphWritten files q' g') (path : q.path = q'.path) :
    q = q' ∧ g = g' := by
  have got := (make_graph_exact659 _ _ _).mpr first
  have got' := (make_graph_exact659 _ _ _).mpr second
  obtain ⟨_,ing,_⟩ := first
  obtain ⟨_,ing',_⟩ := second
  obtain ⟨e,b,r,c⟩ := ingress_has_call659 ing
  obtain ⟨e',b',r',c'⟩ := ingress_has_call659 ing'
  have read := (direct_entry_exact _ _ _).mpr r
  have read' := (direct_entry_exact _ _ _).mpr r'
  rw [path] at read
  have eq := Option.some.inj (read.symm.trans read')
  have sameCall : CallWritten e q' b' := eq.symm ▸ c'
  have same := (same_entry_original_call_unique656 c sameCall).2
  refine ⟨same,?_⟩
  subst q'
  exact Option.some.inj (got.symm.trans got')

theorem wrong_occurrence_rules_out_every_graph659 {files : List OriginalFile}
    {q q' : OriginalOccurrence} {g : SharedGraph} (got : GraphWritten files q g)
    (path : q.path = q'.path) (row : q.row ≠ q'.row) :
    runGraph files q' = none ∧ ∀ g', checkGraph files q' g' = false := by
  have notWritten : ∀ g', ¬ GraphWritten files q' g' :=
    fun _ w => row (congrArg OriginalOccurrence.row (graph_occurrence_unique659 got w path).1)
  have none : runGraph files q' = none := by
    cases r : runGraph files q' with
    | none => rfl
    | some g' => exact False.elim (notWritten g' ((make_graph_exact659 _ _ _).mp r))
  refine ⟨none,fun g' => ?_⟩
  cases c : checkGraph files q' g' with
  | false => rfl
  | true => exact False.elim (notWritten g' ((checked_graph_exact659 _ _ _).mp c))

theorem wrong_occurrence_rules_out_joint659 {files : List OriginalFile}
    {q q' : OriginalOccurrence} {j : JointReport}
    (got : runJoint files q = some j) (path : q.path = q'.path) (row : q.row ≠ q'.row) :
    runJoint files q' = none := by
  obtain ⟨v,old,_⟩ := Option.map_eq_some_iff.mp got
  simp [runJoint,wrong_row_final_none656 old path row]

#print axioms graph_occurrence_unique659
#print axioms wrong_occurrence_rules_out_every_graph659
#print axioms wrong_occurrence_rules_out_joint659
end C659
