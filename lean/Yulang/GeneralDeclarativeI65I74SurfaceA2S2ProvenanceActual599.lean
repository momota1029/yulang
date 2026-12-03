import Yulang.GeneralDeclarativeI65I74SurfaceA2S2ReservationProvenance599
import Yulang.GeneralDeclarativeI65I74SurfaceA2S2ReservationActual599

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S2.ProvenanceActual599

open SurfaceA2Goal594 SurfaceA2Goal594.Actual
open S1 S1.File596 S1.Frame597 S2 S2.Actual599 S2.ReservationActual599

set_option maxRecDepth 20000
set_option maxHeartbeats 800000

theorem two_checked_duplicate_where_sites_recover_different_full_original_owners :
    ∃ (t : LexicalTransfer) (h₁ h₂ : Frame) (a₁ t₁ c₁ a₂ t₂ c₂ : Mark),
      recoverLexicalTransfer twinText.toByteArray = some t ∧
      t.owners[7]? = some h₁ ∧ t.owners[8]? = some h₂ ∧
      WhereChainAt t.owners t.children h₁ twinLeftWhere.mark a₁ t₁ c₁ ∧
      WhereChainAt t.owners t.children h₂ twinRightWhere.mark a₂ t₂ c₂ ∧
      h₁.span ≠ h₂.span := by
  have good := duplicate_authored_where_rhs_keep_two_different_exact_source_receipts
  obtain ⟨a,headA,argA,tailA,whereA,lexA,locA,chainA⟩ :=
    accepted_where_reservation_retains_all_original_ancestry_under_its_own_statement good.1 good.2.1
  obtain ⟨b,headB,argB,tailB,whereB,lexB,locB,chainB⟩ :=
    accepted_where_reservation_retains_all_original_ancestry_under_its_own_statement good.1 good.2.2.1
  have same : b = a := Option.some.inj (lexB.symm.trans lexA)
  subst b
  have aSpan := (chainA.allAt twinLeftWhere.mark (List.mem_cons_self ..)).2.2.2.1
  have bSpan := (chainB.allAt twinRightWhere.mark (List.mem_cons_self ..)).2.2.2.1
  refine ⟨a,headA,headB,argA,tailA,whereA,argB,tailB,whereB,lexA,locA,locB,chainA,chainB,?_⟩
  rw [aSpan,bSpan]
  decide

def splicedTwinSlot : Reservation :=
  {twinRightWhere with mark := twinLeftWhere.mark, raw := twinLeftWhere.raw}

def splicedTwinPrefix : Prefix :=
  {twinObserved with reservations := twinObserved.reservations.take 4 ++
      [splicedTwinSlot] ++ twinObserved.reservations.drop 5}

private theorem changed_reservation_list_only_affects_its_own_field
    (p : Prefix) (rs : List Reservation) (different : rs ≠ p.reservations) :
    firstDifferentField {p with reservations := rs} p = some .outputReservations := by
  simp [firstDifferentField,orderedPrefixFields,fieldDiffers,different]

theorem copying_the_other_identical_where_text_cannot_certify_the_retained_slot_number :
    splicedTwinSlot.id = twinRightWhere.id ∧
    rawSpelling splicedTwinSlot.mark = rawSpelling twinRightWhere.mark ∧
    auditOriginalPrefix twinText.toByteArray 12 splicedTwinPrefix = .differsAt .outputReservations ∧
    checkPrefix twinText.toByteArray 12 splicedTwinPrefix = false := by
  have scope : SyntaxScope twinFile := (syntaxScope_fileOf_iff_grammar twinStmts).mpr (by decide)
  have auth : AuthoredFile twinText.toByteArray twinFile := by
    change AuthoredFile twinFile.text.toByteArray twinFile
    exact authored_scope_has_exact_range scope
  have bad : auditOriginalPrefix twinText.toByteArray 12 splicedTwinPrefix = .differsAt .outputReservations := by
    apply original_field_audit_reports_exactly_the_first_disagreement_of_an_authored_call.mpr
    refine ⟨twinFile,seedCall,twinAnchor,auth,rfl,rfl,?_⟩
    have aligned : twinObserved = writtenPrefixRecord twinFile 12 seedCall twinAnchor := rfl
    rw [←aligned]
    have recorded : splicedTwinPrefix.reservations ≠ twinObserved.reservations := by
      intro same
      have owners := congrArg (fun rs : List Reservation => (rs[4]?).map (fun r => r.mark.owner)) same
      have wrong : some 7 = some 8 := owners
      cases wrong
    exact first_different_field_iff_earlier_fields_all_agree.mp
      (changed_reservation_list_only_affects_its_own_field twinObserved splicedTwinPrefix.reservations recorded)
  exact ⟨rfl,rfl,bad,any_reported_field_error_is_not_a_positive_original_check bad⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S2.ProvenanceActual599
