import Yulang.GeneralDeclarativeI65I74BackedRawAliasPath495
import Audit.Cycle495I74IndexedTailMaskExamples

namespace Yulang.GeneralDeclarativeI65.I72.OpenTail414.SpecX4
open GeneralDeclarativeI65 (Origin)
open GeneralDeclarativeHead320 (Equation)
open GeneralDeclarativeWitnessOrigins350 (Attached Table support visible_iff)
open GeneralDeclarativeLowerKnown321 (Ready Delayed)
open GeneralDeclarativeOrigins321 (restriction)
open GeneralDeclarativeRecordSpine330 (Spine)
open CommonNominalFullCarrier (Ty Equivalent record mask subtype_refl)
open RetainedFull445 (liftProblem)
open Checker408 (Problem)

def aliasBackRow495 : Equation := ⟨3,.variable 2⟩
def aliasForwardRow495 : Equation := ⟨3,.variable 4⟩
def linkedTailRow495 (k : Nat) : Equation := ⟨4,cleanRecordTail495 k⟩
def actualAliasTailRows495 (k : Nat) : GeneralDeclarativeHead320.State :=
  {raw with equations := raw.equations ++ [aliasBackRow495,aliasForwardRow495,linkedTailRow495 k]}
def actualAliasMaskProblem495 (k : Nat) : Problem :=
  (build [original] (actualAliasTailRows495 k)).get rfl

def aliasLinkWire495 (k : Nat) : AliasLinkedWidthReceipt495 :=
  ⟨[⟨2,3,false⟩,⟨3,4,true⟩],4,⟨4,(pointMaskReceipt495 k).fields⟩⟩

def aliasOnlyOutputTable495 (k : Nat) (done : List Nat) : Table :=
  ⟨[aliasForwardRow495,linkedTailRow495 k],[(aliasBackRow495,77)],done⟩
def aliasOnlyOutputAttached495 (k : Nat) (done : List Nat) :
    Attached (actualAliasMaskProblem495 k).state.core.current.ordinary (aliasOnlyOutputTable495 k done) where
  authored := by
    intro e h
    change e ∈ [aliasForwardRow495,linkedTailRow495 k] at h
    rcases List.mem_cons.mp h with rfl | other
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ List.mem_cons_self))
    · cases List.mem_singleton.mp other
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  produced := by
    intro e h
    change e ∈ [(aliasBackRow495,77)] at h
    cases List.mem_singleton.mp h
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)

theorem actual_named_alias_requires_both_correct_directions_and_backing495 :
    checkOriginalAliasLinkedWidth495 (actualAliasMaskProblem495 99) pointMaskClaim495 .lower
      (aliasOnlyOutputTable495 99 []) (aliasLinkWire495 99) = false ∧
    checkOriginalAliasLinkedWidth495 (actualAliasMaskProblem495 99) pointMaskClaim495 .lower
      (aliasOnlyOutputTable495 99 [77]) (aliasLinkWire495 99) = true ∧
    checkOriginalAliasLinkedWidth495 (actualAliasMaskProblem495 99) pointMaskClaim495 .lower
      (aliasOnlyOutputTable495 99 [77]) {(aliasLinkWire495 99) with edges := [⟨2,3,true⟩,⟨3,4,true⟩]} = false ∧
    checkOriginalAliasLinkedWidth495 (actualAliasMaskProblem495 99) pointMaskClaim495 .lower
      (aliasOnlyOutputTable495 99 [77]) {(aliasLinkWire495 99) with edges := [⟨3,4,true⟩]} = false ∧
    checkOriginalAliasLinkedWidth495 (actualAliasMaskProblem495 99) pointMaskClaim495 .lower
      (aliasOnlyOutputTable495 99 [77]) {(aliasLinkWire495 99) with owner := 3} = false := by
  decide +kernel

theorem attached_back_alias_then_forward_alias_is_not_a_new_raw_tail495 :
    Ready (support (aliasOnlyOutputAttached495 99 [77]))
      (spanWhereQuery494 (liftProblem (actualAliasMaskProblem495 99)) pointMaskClaim495).demand := by
  apply backed_spine_at_the_actual_lower_makes_where_ready495
    (liftProblem (actualAliasMaskProblem495 99)) pointMaskClaim495
    (support (aliasOnlyOutputAttached495 99 [77]))
  exact linked_width_tail_reads_at_the_original_name495
    (p := actualAliasMaskProblem495 99) (a := pointMaskClaim495) (mode := .lower)
    (w := aliasLinkWire495 99) (aliasOnlyOutputAttached495 99 [77]) (by decide +kernel)

theorem actual_alias_fixture_has_a_shared_fitting_model495 (k : Nat) :
    Fits (actualAliasMaskProblem495 k).state
      (explicitPointModel495 (record k (.base .int) .emptyRecord)) := by
  refine ⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩
  · intro row mem; change row ∈ ([] : List (PresenceNormalForm.Atom Nat)) at mem; cases mem
  · intro row mem; change row ∈ ([] : List (Nat × Nat)) at mem; cases mem
  · intro row mem
    change row ∈ [openRow 0 20 1 2,intRow 1,aliasBackRow495,aliasForwardRow495,linkedTailRow495 k] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl <;> exact ⟨subtype_refl _,subtype_refl _⟩
  · intro row mem; change row ∈ [] at mem; cases mem
  · intro row mem
    change row ∈ ([⟨0,[22],openTerm 20 1 2⟩] : List Origin) at mem
    cases List.mem_singleton.mp mem
    rfl

theorem same_supported_alias_route_preserves_unshadowed_label_and_rejects_shadow495 :
    let clean := explicitPointModel495 (record 99 (.base .int) .emptyRecord)
    let shadow := explicitPointModel495 (record 20 (.base .int) .emptyRecord)
    Equivalent (mask [20] (clean.assignment 0).1) (clean.assignment 2).1 ∧
    ¬ Equivalent (mask [20] (shadow.assignment 0).1) (shadow.assignment 2).1 := by
  have clean := alias_linked_width_mask_name_agrees_exactly_if_unshadowed495
    (p := actualAliasMaskProblem495 99) (a := pointMaskClaim495) (mode := .lower)
    (w := aliasLinkWire495 99) (aliasOnlyOutputAttached495 99 [77]) (by decide +kernel)
    _ (actual_alias_fixture_has_a_shared_fitting_model495 99)
  have shadow := alias_linked_width_mask_name_agrees_exactly_if_unshadowed495
    (p := actualAliasMaskProblem495 20) (a := pointMaskClaim495) (mode := .lower)
    (w := aliasLinkWire495 20) (aliasOnlyOutputAttached495 20 [77]) (by decide +kernel)
    _ (actual_alias_fixture_has_a_shared_fitting_model495 20)
  exact ⟨clean.mpr (by decide +kernel),fun wrong => shadow.mp wrong (by decide +kernel)⟩

#print axioms check_original_backed_alias_path_exact495
#print axioms original_backed_alias_path_yields_a_real_alias495
#print axioms check_original_linked_width_read_exact495
#print axioms linked_width_tail_reads_at_the_original_name495
#print axioms alias_linked_width_mask_name_agrees_exactly_if_unshadowed495
#print axioms actual_named_alias_requires_both_correct_directions_and_backing495
#print axioms attached_back_alias_then_forward_alias_is_not_a_new_raw_tail495
#print axioms actual_alias_fixture_has_a_shared_fitting_model495
#print axioms same_supported_alias_route_preserves_unshadowed_label_and_rejects_shadow495
end Yulang.GeneralDeclarativeI65.I72.OpenTail414.SpecX4
