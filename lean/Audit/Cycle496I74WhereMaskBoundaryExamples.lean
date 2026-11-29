import Yulang.GeneralDeclarativeI65I74OriginalWhereMaskBoundary496
import Yulang.GeneralDeclarativeI65I74OriginalWhereExamplesFixture498

set_option maxHeartbeats 10000000
namespace Yulang.GeneralDeclarativeI65.I72.OpenTail414.SpecX4
open GeneralDeclarativeWitnessOrigins350 (Table Attached support)
open GeneralDeclarativeLowerKnown321 (Ready)
open CommonNominalFullCarrier (Equivalent mask record)
open GeneralNominalCenteredHeadMatPatternSemantics (eqv_trans)
open RetainedFull445 (liftProblem FullProblem)
open GeneralDeclarativeGraphRows321 (observed)
open GeneralDeclarativeK2Alias321 (AliasCycle)

theorem clean_actual_triplet_supports_the_report_and_all_three_masks496 :
    let p := tripletAliasFull495 99
    checkOriginalWhereReport496 p spanClaim494 spanMenuClaim494
      (tripletReportTable496 [77]) (.lowerReady realWhereDigest496) = true ∧
    ∀ m : I72.Model, Fits p.old.state m →
      Equivalent (mask [20] (m.assignment 0).1) (m.assignment 2).1 ∧
      Equivalent (mask [20] (m.assignment 3).1) (m.assignment 5).1 ∧
      Equivalent (mask [20] (m.assignment 6).1) (m.assignment 8).1 := by
  let p := tripletAliasFull495 99
  obtain ⟨report,_,masks⟩ := an_original_certified_mask_triplet_has_the_same_ready_report496
    (p := p) (a := spanClaim494) (c := spanMenuClaim494) (w := tripletAliasReceipt495 99)
    (tripletReportAttached496 [77]) (by decide +kernel) (by decide +kernel) _
    (original_three_named_masks_have_a_fitting_model495 99) spanArbitraryPlacement494
  exact ⟨report,fun m fit => ⟨masks m fit .lower,masks m fit .actual,masks m fit .upper⟩⟩

def shadowedReportTable496 : Table := attachFieldIntReport496 (tripletAliasTable495 20 [77])
def shadowedReportAttached496 :
    Attached (tripletAliasFull495 20).old.state.core.current.ordinary shadowedReportTable496 := by
  let att := tripletCompleteAttached495 20 [77]
  refine ⟨?_,att.produced⟩
  intro e mem
  rcases List.mem_cons.mp mem with rfl|old
  · decide +kernel
  · exact att.authored old

theorem a_shadowed_fitted_lower_is_ready_but_not_the_mask496 :
    let p := tripletAliasFull495 20
    let m := tripletAliasModel495 20
    Fits p.old.state m ∧
    checkOriginalWhereReport496 p spanClaim494 spanMenuClaim494
      shadowedReportTable496 (.lowerReady realWhereDigest496) = true ∧
    Ready (support shadowedReportAttached496) (spanWhereQuery494 p spanClaim494).demand ∧
    ¬ Equivalent (mask [20] (m.assignment 0).1) (m.assignment 2).1 ∧
    checkOriginalMaskTriplet495 p spanClaim494 spanMenuClaim494
      shadowedReportTable496 (tripletAliasReceipt495 20) = false := by
  let p := tripletAliasFull495 20
  have report : checkOriginalWhereReport496 p spanClaim494 spanMenuClaim494
      shadowedReportTable496 (.lowerReady realWhereDigest496) = true := by decide +kernel
  have fit := original_three_named_masks_have_a_fitting_model495 20
  obtain ⟨ready,bad⟩ := known_original_lower_can_be_incompatible_with_a_same_named_mask496
    (p := p) (a := spanClaim494) (c := spanMenuClaim494) (w := (tripletAliasReceipt495 20).lower)
    shadowedReportAttached496 report (by decide +kernel) (by decide +kernel)
  exact ⟨fit,report,ready,bad _ fit,by decide +kernel⟩

theorem missing_input_support_does_not_mean_the_models_disagree_on_the_tail496 :
    let p := tripletAliasFull495 99
    checkOriginalWhereReport496 p spanClaim494 spanMenuClaim494
      (tripletReportTable496 []) (.lowerDelayed realWhereDigest496) = true ∧
    (∃ m, Fits p.old.state m) ∧
    ∀ m : I72.Model, Fits p.old.state m →
      Equivalent (m.assignment 2).1 (record 99 (.base .int) .emptyRecord) := by
  let p := tripletAliasFull495 99
  refine ⟨same_fitting_original_problem_is_pending_until_the_actual_alias_is_backed496.1,
    ⟨_,original_three_named_masks_have_a_fitting_model495 99⟩,?_⟩
  intro m fit
  have link : GeneralDeclarativeLowerKnown321.Alias p.old.state.core.current.ordinary 2 9 :=
    .backward (by decide +kernel)
  have alias := GeneralDeclarativeAliasMeaning321.alias_sound link m.assignment fit.1.1
  have rawRow := fit.1.1.2 (lowerOrdinaryValue495 99) (by decide +kernel)
  change Equivalent (m.assignment 9).1 (record 99 (.base .int) .emptyRecord) at rawRow
  exact eqv_trans alias rawRow

def childOnlyCycleRows496 : GeneralDeclarativeHead320.State :=
  {spanRows494 with equations := spanRows494.equations ++ [⟨2,.variant 55 (.variable 2)⟩]}
def childOnlyCycleProblem496 : FullProblem :=
  liftProblem ((spanBuild494 childOnlyCycleRows496).get rfl)

theorem local_where_observation_does_not_replace_k2_for_an_actually_demanded_child496 :
    let p := childOnlyCycleProblem496
    checkOriginalWhereReport496 p spanClaim494 spanMenuClaim494
      rawCycleLocalTable496 (.lowerDelayed realWhereDigest496) = true ∧
    checkRawDemandCycle496 p.old.state.core.current.ordinary p.old.root.demand = false ∧
    checkRawDemandCycle496 p.old.state.core.current.ordinary
      (spanWhereQuery494 p spanClaim494).demand = true ∧
    AliasCycle p.old.state.core.current.ordinary (observed p.old.state.core.current.ordinary) 2 := by
  dsimp only
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  exact (check_raw_site_cycle_exact496 _ 2).mp (by decide +kernel)

#print axioms an_original_certified_mask_triplet_has_the_same_ready_report496
#print axioms known_original_lower_can_be_incompatible_with_a_same_named_mask496
#print axioms clean_actual_triplet_supports_the_report_and_all_three_masks496
#print axioms a_shadowed_fitted_lower_is_ready_but_not_the_mask496
#print axioms missing_input_support_does_not_mean_the_models_disagree_on_the_tail496
#print axioms local_where_observation_does_not_replace_k2_for_an_actually_demanded_child496
end Yulang.GeneralDeclarativeI65.I72.OpenTail414.SpecX4
