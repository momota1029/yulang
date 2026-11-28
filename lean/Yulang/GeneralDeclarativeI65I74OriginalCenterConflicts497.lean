import Yulang.GeneralDeclarativeI65I74OriginalWhereCenter497
import Yulang.GeneralDeclarativeI65I74BackedHeadReceipts497
import Yulang.GeneralDeclarativeI65I74DecodeOriginalTail497

namespace Yulang.GeneralDeclarativeI65.I72.OpenTail414
open GeneralDeclarativeI65 (DeepHead)
open GeneralDeclarations (Declaration)
open GeneralDeclarativeWitnessOrigins350 (Table Attached)
open CommonRoleOutermostResolver (All₂)
open RetainedFull445 (FullProblem)
open CandidateTape485 (OriginalRosterCell485)

structure OriginalCenterConflict497 where
  center : OriginalWhereCenter497
  candidate : RawTailCandidateClaim493
  backed : BackedNonIntHeadReceipt497

def originalCenterConflictsAt497 (p : FullProblem) (t : Table) (i : Nat) :
    List OriginalCenterConflict497 :=
  (originalWhereCenters497 p).flatMap fun center =>
    match decodeOriginalTail497 p center.names i with
    | none => []
    | some c => (backedNonIntHeadReceipts497 p.old.state.core.current.ordinary t center.point.field).map
        (fun r => ⟨center,c,r⟩)

def OriginalCenterConflictMeaning497 {p : FullProblem} {t : Table}
    (att : Attached p.old.state.core.current.ordinary t) (i : Nat) (x : OriginalCenterConflict497) : Prop :=
  IsOriginalWhereCenter497 p x.center ∧ x.candidate.index = i ∧
  OriginalRosterTailCandidate493 p x.center.names x.candidate ∧
  BackedNonIntReceiptMeaning497 att x.center.point.field x.backed

theorem original_center_conflicts_at_its_real_cell_are_exact497 {p : FullProblem} {t : Table}
    (att : Attached p.old.state.core.current.ordinary t) (i : Nat) (x : OriginalCenterConflict497) :
    x ∈ originalCenterConflictsAt497 p t i ↔ OriginalCenterConflictMeaning497 att i x := by
  simp only [originalCenterConflictsAt497,List.mem_flatMap,original_where_center_reader_is_exact497,
    OriginalCenterConflictMeaning497]
  constructor
  · rintro ⟨v,src,h⟩
    cases ran : decodeOriginalTail497 p v.names i with
    | none => simp [ran] at h
    | some c =>
      rw [ran] at h
      obtain ⟨r,yes,rfl⟩ := List.mem_map.mp h
      exact ⟨src,(decode_original_tail_exact497 ..).mp ran |>.1,
        (decode_original_tail_exact497 ..).mp ran |>.2,
        (backed_nonint_receipt_list_exact497 att ..).mp yes⟩
  · rintro ⟨src,idx,shape,receipt⟩
    have read := (decode_original_tail_exact497 p x.center.names i x.candidate).mpr ⟨idx,shape⟩
    exact ⟨x.center,src,by
      rw [read]
      exact List.mem_map.mpr ⟨x.backed,(backed_nonint_receipt_list_exact497 att ..).mpr receipt,
        by cases x; rfl⟩⟩

theorem original_center_conflict_really_excludes_its_own_declaration497
    {p : FullProblem} {t : Table} {i : Nat} {x : OriginalCenterConflict497}
    (att : Attached p.old.state.core.current.ordinary t)
    (used : x ∈ originalCenterConflictsAt497 p t i) :
    ∃ d : Declaration, OriginalRosterCell485 p i (x.candidate.ordinal,d) ∧
      ∀ m : I72.Model, Fits p.old.state m → ∀ capture,
        ¬ All₂ (DeepHead p.old.state.core capture) p.old.root.demand.arguments d.head := by
  obtain ⟨src,idx,shape,receipt⟩ := (original_center_conflicts_at_its_real_cell_are_exact497 att i x).mp used
  have typed := (existence_of_a_backed_head_receipt_is_exactly_the_typed_test497 att x.center.point.field).mp
    ⟨x.backed,(backed_nonint_receipt_list_exact497 att ..).mpr receipt⟩
  obtain ⟨d,cell,refute⟩ := positive_typed_mismatch_excludes_that_original_where_head496
    (an_original_center_and_claim_suffice_for_the_c496_center_only_relation497 src shape) att typed
  exact ⟨d,idx ▸ cell,refute⟩

theorem an_old_scalar_mismatch_has_a_center_conflict_receipt497
    {p : FullProblem} {t : Table} {a : RawWhereSpan494} {c : RawTailCandidateClaim493} {ord : Nat}
    (att : Attached p.old.state.core.current.ordinary t)
    (accepted : checkOriginalWhereReport496 p a c t (.fieldMismatch ord) = true) :
    ∃ r, (⟨OriginalWhereCenter497.ofSpan a,c,r⟩ : OriginalCenterConflict497) ∈
      originalCenterConflictsAt497 p t c.index ∧ c.ordinal = ord := by
  obtain ⟨_,locator,scalar,same⟩ := (check_original_where_report_exact496 att a c _).mp accepted
  obtain ⟨src,cell⟩ := (exact_roster_locator_is_just_its_center_and_same_literal_claim497 ..).mp locator
  have positive := existing_backed_scalar_mismatch_is_retained_by_the_typed_test496 att _
    ((check_backed_nonint_exact496 att _).mpr scalar)
  obtain ⟨r,rcpt⟩ := (existence_of_a_backed_head_receipt_is_exactly_the_typed_test497 att _).mpr positive
  exact ⟨r,(original_center_conflicts_at_its_real_cell_are_exact497 att ..).mpr
    ⟨src,rfl,cell,(backed_nonint_receipt_list_exact497 att ..).mp rcpt⟩,same.symm⟩

end Yulang.GeneralDeclarativeI65.I72.OpenTail414
