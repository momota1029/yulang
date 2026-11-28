import Yulang.GeneralDeclarativeI65I74OriginalWhereMeaning496
import Audit.Cycle494I74KnownFieldWhereExamples
import Audit.Cycle495I74OriginalMaskTripletExamples

set_option maxHeartbeats 10000000
namespace Yulang.GeneralDeclarativeI65.I72.OpenTail414.SpecX4
open GeneralDeclarativeI65 (AuthoredBodyFrame393 frameWhereKids400 DeepHead)
open GeneralDeclarativeHead320 (Equation)
open GeneralDeclarativeWhere319 (Capture)
open GeneralDeclarativeWitnessOrigins350 (Table Attached support)
open GeneralDeclarativeLowerKnown321 (Ready Delayed)
open RetainedFull445 (liftProblem FullProblem)
open CommonRoleOutermostResolver (All₂)

def attachFieldIntReport496 (t : Table) : Table := {t with authored := intRow 4 :: t.authored}

def tripletReportTable496 (done : List Nat) : Table :=
  attachFieldIntReport496 (tripletAliasTable495 99 done)

def tripletReportAttached496 (done : List Nat) :
    Attached (tripletAliasFull495 99).old.state.core.current.ordinary (tripletReportTable496 done) := by
  let att := tripletCompleteAttached495 99 done
  refine ⟨?_,att.produced⟩
  intro e mem
  rcases List.mem_cons.mp mem with rfl|old
  · decide +kernel
  · exact att.authored old

def realWhereDigest496 : OriginalWhereDigest496 := ⟨1,66,[61,89,0],2,5,8⟩

theorem same_fitting_original_problem_is_pending_until_the_actual_alias_is_backed496 :
    checkOriginalWhereReport496 (tripletAliasFull495 99) spanClaim494 spanMenuClaim494
      (tripletReportTable496 []) (.lowerDelayed realWhereDigest496) = true ∧
    checkOriginalWhereReport496 (tripletAliasFull495 99) spanClaim494 spanMenuClaim494
      (tripletReportTable496 [89,890]) (.lowerDelayed realWhereDigest496) = true ∧
    checkOriginalWhereReport496 (tripletAliasFull495 99) spanClaim494 spanMenuClaim494
      (tripletReportTable496 [77]) (.lowerDelayed realWhereDigest496) = false ∧
    checkOriginalWhereReport496 (tripletAliasFull495 99) spanClaim494 spanMenuClaim494
      (tripletReportTable496 [77]) (.lowerReady realWhereDigest496) = true := by decide +kernel

theorem reported_path_clause_and_all_three_positions_are_exact496 :
    let p := tripletAliasFull495 99
    let t := tripletReportTable496 []
    checkOriginalWhereReport496 p spanClaim494 spanMenuClaim494 t
      (.lowerDelayed {realWhereDigest496 with occurrence := [61,0]}) = false ∧
    checkOriginalWhereReport496 p spanClaim494 spanMenuClaim494 t
      (.lowerDelayed {realWhereDigest496 with clause := 0}) = false ∧
    checkOriginalWhereReport496 p spanClaim494 spanMenuClaim494 t
      (.lowerDelayed {realWhereDigest496 with center := 8}) = false ∧
    checkOriginalWhereReport496 p spanClaim494 spanMenuClaim494 t
      (.lowerDelayed {realWhereDigest496 with upper := 5}) = false ∧
    checkOriginalWhereReport496 p spanClaim494 spanMenuClaim494 t
      (.lowerDelayed {realWhereDigest496 with lower := 9}) = false ∧
    checkOriginalWhereReport496 p spanClaim494 spanMenuClaim494 t
      (.lowerDelayed {realWhereDigest496 with ordinal := 0}) = false := by decide +kernel

theorem relying_on_raw_int_without_support_does_not_turn_unknown_into_pending496 :
    originalWhereReport496 (tripletAliasFull495 99) spanClaim494 spanMenuClaim494
      (tripletAliasTable495 99 []) = none := by decide +kernel

theorem actual_frame_and_same_fitting_model_survive_the_change_in_readiness496 :
    let p := tripletAliasFull495 99
    let m := tripletAliasModel495 99
    Fits p.old.state m ∧
    (∃ f, OriginalWhereFrame496 p spanClaim494 spanMenuClaim494 f ∧
      frameWhereKids400 f = [⟨[61,89,0],⟨7,[⟨2,5,8⟩],[]⟩⟩]) ∧
    Delayed (support (tripletReportAttached496 [])) (spanWhereQuery494 p spanClaim494).demand ∧
    Ready (support (tripletReportAttached496 [77])) (spanWhereQuery494 p spanClaim494).demand := by
  let p := tripletAliasFull495 99
  have cases := same_fitting_original_problem_is_pending_until_the_actual_alias_is_backed496
  obtain ⟨_,_,⟨f,frame⟩,wait⟩ := original_delayed_report_keeps_the_actual_frame496
    (p := p) (att := tripletReportAttached496 []) spanArbitraryPlacement494 cases.1
  obtain ⟨_,_,_,ready⟩ := original_ready_report_keeps_the_actual_frame496
    (p := p) (att := tripletReportAttached496 [77]) spanArbitraryPlacement494 cases.2.2.2
  exact ⟨original_three_named_masks_have_a_fitting_model495 99,⟨f,frame,frame.2.2.2.2.2⟩,wait,ready⟩

def strOutputReportTable496 (done : List Nat) : Table := ⟨[],[(strRow494 1,77)],done⟩

def strOutputReportAttached496 (done : List Nat) :
    Attached fullStrProblem494.old.state.core.current.ordinary (strOutputReportTable496 done) := by
  refine ⟨by simp [strOutputReportTable496],?_⟩
  intro pair mem
  cases List.mem_singleton.mp mem
  decide +kernel

theorem backed_scalar_mismatch_takes_priority_over_the_actual_unknown_tail496 :
    let p := fullStrProblem494
    let c := actualConflictClaim494
    checkOriginalWhereReport496 p strSpan494 c (strOutputReportTable496 [77]) (.fieldMismatch 0) = true ∧
    checkOriginalWhereReport496 p strSpan494 c (strOutputReportTable496 [77])
      (.lowerDelayed (originalWhereDigest496 p strSpan494 c)) = false ∧
    originalWhereReport496 p strSpan494 c (strOutputReportTable496 [890]) = none ∧
    checkOriginalWhereReport496 p strSpan494 c (strOutputReportTable496 [77]) (.fieldMismatch 1) = false :=
  by decide +kernel

theorem actual_mismatch_with_an_unresolved_tail_is_not_vacuous496 :
    Fits fullStrProblem494.old.state realStrModel494 ∧
    Delayed (support (strOutputReportAttached496 [77]))
      (spanWhereQuery494 fullStrProblem494 strSpan494).demand ∧
    ∃ d, CandidateTape485.OriginalRosterCell485 fullStrProblem494 0 (0,d) ∧
      ∀ capture : Nat → Capture, ¬ All₂ (DeepHead fullStrProblem494.old.state.core capture)
        fullStrProblem494.old.root.demand.arguments d.head := by
  have fit := real_str_point_model_fits494
  obtain ⟨_,d,cell,noRead⟩ := checked_local_field_mismatch_excludes_exactly_the_reported_candidate_head496
    (t := strOutputReportTable496 [77]) (strOutputReportAttached496 [77])
    backed_scalar_mismatch_takes_priority_over_the_actual_unknown_tail496.1
  exact ⟨fit,(checked_projected_lower_matches_where_delay496 (strOutputReportAttached496 [77]) _).mp
    (by decide +kernel),d,cell,noRead _ fit⟩

def rawCycleLocalProblem496 : FullProblem := liftProblem ((spanBuild494 cyclicOriginalSpanRows494).get rfl)
def rawCycleLocalTable496 : Table := ⟨[intRow 4,realCenterTail494,realUpperTail494],[],[]⟩
def rawCycleLocalAttached496 :
    Attached rawCycleLocalProblem496.old.state.core.current.ordinary rawCycleLocalTable496 := by
  refine ⟨?_,by simp [rawCycleLocalTable496]⟩
  intro e within
  change e ∈ [intRow 4,realCenterTail494,realUpperTail494] at within
  simp only [List.mem_cons,List.not_mem_nil,or_false] at within
  rcases within with rfl|rfl|rfl <;> decide +kernel

theorem pending_marker_cannot_cover_original_raw_root_k2_even_when_cycle_row_has_no_provenance496 :
    checkOriginalWhereReport496 rawCycleLocalProblem496 spanClaim494 spanMenuClaim494
      rawCycleLocalTable496 (.lowerDelayed realWhereDigest496) = false ∧
    checkOriginalWhereReport496 rawCycleLocalProblem496 spanClaim494 spanMenuClaim494
      rawCycleLocalTable496 .rawRootCycle = true ∧
    ClassifiedAs rawCycleLocalProblem496.old.state rawCycleLocalProblem496.old.root
      ⟨.rejected,.rejected,[]⟩ :=
  ⟨by decide +kernel,by decide +kernel,
    raw_root_report_reconstructs_the_existing_R6_rejection496 rawCycleLocalAttached496
      (by decide +kernel : checkOriginalWhereReport496 rawCycleLocalProblem496 spanClaim494 spanMenuClaim494
        rawCycleLocalTable496 .rawRootCycle = true)⟩

def transitiveWhereSpanRows496 : GeneralDeclarativeHead320.State :=
  {spanRows494 with normal := ⟨[.tyLe (.var 2) (.var 91)],[(0,3),(3,6),(91,5),(5,8)]⟩}

def transitiveWhereSpanProblem496 : FullProblem :=
  liftProblem ((spanBuild494 transitiveWhereSpanRows496).get rfl)

theorem actual_transitive_bounds_preserve_a_span_without_adding_fake_interval_rows496 :
    let p := transitiveWhereSpanProblem496
    checkOriginalRawWhereSpan494 p.old spanClaim494 = false ∧
    checkOriginalWhereSpan496 p.old spanClaim494 = true ∧
    checkOriginalWhereReport496 p spanClaim494 spanMenuClaim494 rawCycleLocalTable496
      (.lowerDelayed realWhereDigest496) = true := by decide +kernel

#print axioms actual_transitive_bounds_preserve_a_span_without_adding_fake_interval_rows496
#print axioms same_fitting_original_problem_is_pending_until_the_actual_alias_is_backed496
#print axioms reported_path_clause_and_all_three_positions_are_exact496
#print axioms relying_on_raw_int_without_support_does_not_turn_unknown_into_pending496
#print axioms actual_frame_and_same_fitting_model_survive_the_change_in_readiness496
#print axioms backed_scalar_mismatch_takes_priority_over_the_actual_unknown_tail496
#print axioms actual_mismatch_with_an_unresolved_tail_is_not_vacuous496
#print axioms pending_marker_cannot_cover_original_raw_root_k2_even_when_cycle_row_has_no_provenance496
end Yulang.GeneralDeclarativeI65.I72.OpenTail414.SpecX4
