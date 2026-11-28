import Yulang.GeneralDeclarativeI65I74LegacyOpenPending496
import Yulang.GeneralDeclarativeI65I74OpenTailSpecX4Fixture498

namespace Yulang.GeneralDeclarativeI65.I72.OpenTail414.SpecX4
open GeneralDeclarativeWitnessOrigins350 (Table Attached)
open RetainedFull445 (liftProblem FullProblem)

def oldExactX4496 : FullProblem := liftProblem ((build).get rfl)
def oldExactX4Table496 : Table := ⟨[intRow 1],[],[]⟩
def oldExactX4Attached496 :
    Attached oldExactX4496.old.state.core.current.ordinary oldExactX4Table496 := by
  refine ⟨?_,by simp [oldExactX4Table496]⟩
  intro row hit
  cases List.mem_singleton.mp hit
  decide +kernel

def oldExactX4Claim496 : RawWhereSpan494 :=
  ⟨⟨0,0,0⟩,20,⟨1,1,1⟩,⟨2,2,2⟩,⟨0,0,0⟩⟩

def oldExactX4Roster496 : RawTailCandidateClaim493 := ⟨0,0,9,8,66⟩

theorem original_exact_x4_needs_no_reflexive_interval_rows_for_the_new_report496 :
    oldExactX4496.old.state.core.current.ordinary.normal.intervals = [] ∧
    checkOriginalRawWhereSpan494 oldExactX4496.old oldExactX4Claim496 = false ∧
    checkOriginalWhereSpan496 oldExactX4496.old oldExactX4Claim496 = true ∧
    checkOriginalWhereReport496 oldExactX4496 oldExactX4Claim496 oldExactX4Roster496 oldExactX4Table496
      (.lowerDelayed (originalWhereDigest496 oldExactX4496 oldExactX4Claim496 oldExactX4Roster496)) = true ∧
    check oldExactX4496.old pendingReport (.openTail wire) = true := by decide +kernel

theorem two_forms_of_the_actual_x4_report_retain_the_same_old_problem496 :
    let p := oldExactX4496
    ∃ scan : OpenVerified p.old,
      ClassifiedAs p.old.state p.old.root pendingReport ∧
      ∃ i,
        let a := pointWhereSpan496 scan.pending.input i
        let cand := scan.pending.candidate
        let c : RawTailCandidateClaim493 := ⟨0,0,cand.intName,cand.binder,cand.clause⟩
        checkOriginalWhereReport496 p a c oldExactX4Table496
          (.lowerDelayed (originalWhereDigest496 p a c)) = true := by
  let p := oldExactX4496
  let scan : OpenVerified p.old := (replayOpen414 p.old wire).get (by decide +kernel)
  refine ⟨scan,verified_legacy_pending_still_has_its_local_delayed_report496 p scan 0 0
      oldExactX4Attached496 ?_ ?_⟩
  · exact (CandidateTape485.roster_cell_reads_exactly_its_two_original_slots485 _ _ _).mp (by decide +kernel)
  · decide +kernel

#print axioms exact_legacy_point_is_a_general_where_span496
#print axioms every_old_exact_open_tail_is_unknown_under_any_attached_table496
#print axioms verified_legacy_pending_still_has_its_local_delayed_report496
#print axioms original_exact_x4_needs_no_reflexive_interval_rows_for_the_new_report496
#print axioms two_forms_of_the_actual_x4_report_retain_the_same_old_problem496
end Yulang.GeneralDeclarativeI65.I72.OpenTail414.SpecX4
