import DemandExact660

open C659 C660
open Yulang
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C654

namespace C660
set_option maxRecDepth 9000
set_option maxHeartbeats 12000000

theorem written_ready_head_was_kept660 {files : List OriginalFile} {q : OriginalOccurrence}
    {p : ScopedTypedWhere654} {d : ReadyWhereDict654}
    (w : ReadyDictionaryWritten files q p d) :
    p.decision = .kept d.selected.head := by
  have eq {h : HeadRead} {c : WhereCandidate654}
      (one : visibleForHead p.inputs h = [c]) : c.head = h := by
    have m : c ∈ visibleForHead p.inputs h := by rw [one]; exact List.mem_cons_self
    have test := (List.mem_filter.mp m).2
    exact beq_iff_eq.mp ((Bool.and_eq_true_iff.mp test).2)
  cases d with
  | string c =>
    obtain ⟨h,_,decision,found,_⟩ := w
    exact (congrArg OriginalElection.kept (eq found)).symm ▸ decision
  | nominal c =>
    obtain ⟨h,_,decision,found,_⟩ := w
    exact (congrArg OriginalElection.kept (eq found)).symm ▸ decision

theorem kept_first_argument_matched660 {p : WhereInput654} {h : HeadRead}
    (chosen : WhereElectionWritten p.receiver p.visible (.kept h)) :
    firstMatch p.receiver h = true := by
  rcases chosen with ⟨_,bad⟩ | ⟨_,plain⟩
  · contradiction
  · have fits := (eligible_written_exact p.receiver _ [h]).mpr plain.2
    have m : h ∈ (p.visible.map Prod.fst).filter (firstMatch p.receiver) := by
      rw [fits]; exact List.mem_cons_self
    exact (List.mem_filter.mp m).2

theorem matching_renumbered_fields660 {site : Nat} {s : Shape} {h : HeadRead}
    {label field binder : String}
    (read : renumberReceiver site s = .record label (.cycle site))
    (pattern : h.head.first = .record field (.var binder))
    (matched : firstMatch s h = true) : field = label := by
  cases s with
  | nominal _ => cases read
  | list _ => cases read
  | cycle _ => cases read
  | record outer inner =>
    have e : outer = label := (Shape.record.inj read).1
    subst outer
    have w := (first_match_exact _ _).mp matched
    obtain ⟨trace,found,no⟩ := w
    rw [pattern] at found
    by_cases same : field = label
    · exact same
    · have miss := WrittenVisit.recordFieldMismatch field label (.var binder) inner same
      have exactMatch := (written_visit_exact found).symm.trans (written_visit_exact miss)
      exact False.elim (no exactMatch)

/-- When both written forms are in the bounded record fragment, the
matching field is reconstructed from the original election; it is not
handed to the checker as an equality proof or a guessed value type. -/
theorem ready_record_field_comes_from_original_match660
    {files : List OriginalFile} {q : OriginalOccurrence}
    {j : JointReport} {p : ScopedTypedWhere654} {d : ReadyWhereDict654}
    (checked : checkJoint files q j = true) (ready : readyOn j.decision = some (p,d))
    {label field callee arg binder : String}
    (argAt : p.inputs.source.argument.call.receiver = .record label callee arg)
    (headAt : d.selected.head.head.first = .record field (.var binder)) :
    field = label ∧
      WrittenRegularCapture p.prelude.graph ((shapeAtRead p.prelude.graph p.inputs.source.argument.call.receiver)) d.selected.head
        (regularRecord label p.prelude.graph) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,ob⟩ := verified_ready_wire_and_physical_receipt659 checked ready
  have chosen := written_ready_head_was_kept660 ob.1.2
  have w : TypedElectionWritten files q p := ob.1.1
  have elected := w.2.2.2.2.2
  rw [chosen] at elected
  have matched := kept_first_argument_matched660 elected
  have relation : WherePreludeAgrees p.prelude p.inputs := w.2.2.2.2.1
  have read : renumberReceiver p.prelude.graph.actualItem p.inputs.receiver =
      .record label (.cycle p.prelude.graph.actualItem) := by
    rw [relation.2.2.2,argAt]
    rfl
  have same := matching_renumbered_fields660 read headAt matched
  have s : (shapeAtRead p.prelude.graph p.inputs.source.argument.call.receiver) = .record label (.cycle p.prelude.graph.actualItem) := by
    rw [argAt]
    rfl
  exact ⟨same,⟨label,binder,same ▸ headAt,s,independent_prelude_back_edge660 w.2.2.2.1,rfl⟩⟩

#print axioms written_ready_head_was_kept660
#print axioms kept_first_argument_matched660
#print axioms matching_renumbered_fields660
#print axioms ready_record_field_comes_from_original_match660
end C660
