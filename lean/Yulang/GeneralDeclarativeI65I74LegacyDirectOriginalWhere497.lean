import Yulang.GeneralDeclarativeI65I74DirectOriginalWhereCheck497
import Yulang.GeneralDeclarativeI65I74LegacyOpenPending496

namespace Yulang.GeneralDeclarativeI65.I72.OpenTail414
open GeneralDeclarativeWitnessOrigins350 (Table Attached)
open RetainedFull445 (FullProblem)
open CandidateTape485 (OriginalRosterCell485 rosterCell485 visible485
  no_visible_slot_is_lost_in_the_exact_roster485 roster_cell_reads_exactly_its_two_original_slots485)

theorem actual_singleton_legacy_candidate_has_a_computed_authored_ordinal497
    (p : FullProblem) (old : OpenVerified p.old) :
    ∃ ordinal, rosterCell485 p 0 = some (ordinal,old.pending.candidate.decl) ∧
      OriginalRosterCell485 p 0 (ordinal,old.pending.candidate.decl) := by
  have only : visible485 p = [old.pending.candidate.decl] := old.pending.candidate.exactVisible
  have nonempty : 0 < (visible485 p).length := by simp [only]
  obtain ⟨⟨ord,d⟩,atZero⟩ := no_visible_slot_is_lost_in_the_exact_roster485 p ⟨0,nonempty⟩
  have concrete := (roster_cell_reads_exactly_its_two_original_slots485 p 0 (ord,d)).mp atZero
  have same : d = old.pending.candidate.decl := by simpa [only,eq_comm] using concrete.1
  cases same
  exact ⟨ord,atZero,concrete⟩

theorem legacy_x4_produces_a_direct_delayed_wire_at_the_actual_index497
    (p : FullProblem) (old : OpenVerified p.old) {t : Table}
    (att : Attached p.old.state.core.current.ordinary t)
    (backedInt : intRow old.pending.input.field ∈ GeneralDeclarativeWitnessOrigins350.visible t) :
    ClassifiedAs p.old.state p.old.root pendingReport ∧
    ∃ ordinal i,
      rosterCell485 p 0 = some (ordinal,old.pending.candidate.decl) ∧
      let a := pointWhereSpan496 old.pending.input i
      let cand := old.pending.candidate
      let c : RawTailCandidateClaim493 := ⟨0,ordinal,cand.intName,cand.binder,cand.clause⟩
      let key := originalWhereDigest496 p a c
      checkDirectOriginalWhereWire497 p t (.availability ⟨0,(i,i,i),.delayed,key⟩) = true ∧
      checkDirectOriginalWhereWire497 p t (.availability ⟨0,(i,i,i),.ready,key⟩) = false := by
  obtain ⟨ord,read,cell⟩ := actual_singleton_legacy_candidate_has_a_computed_authored_ordinal497 p old
  obtain ⟨existing,i,delay⟩ := verified_legacy_pending_still_has_its_local_delayed_report496 p old 0 ord att cell backedInt
  let a := pointWhereSpan496 old.pending.input i
  let cand := old.pending.candidate
  let c : RawTailCandidateClaim493 := ⟨0,ord,cand.intName,cand.binder,cand.clause⟩
  let key := originalWhereDigest496 p a c
  have candidate : OriginalRosterTailCandidate493 p (a.names .lower) c :=
    (checkOriginalRosterTailCandidate493_exact ..).mp
      (an_existing_X4_candidate_checks_at_its_original_roster_cell493 p old.pending.input cand 0 ord cell)
  have wait := (check_original_where_report_exact496 att a c (.lowerDelayed key)).mp delay
  let wire : OriginalAvailabilityWire497 := ⟨0,(i,i,i),.delayed,key⟩
  have checked : checkDirectOriginalWhereWire497 p t (.availability wire) = true :=
    (direct_original_where_check_iff_independent_meaning497 ..).mpr
      ⟨att,⟨a,c,.delayed,key⟩,⟨rfl,candidate,wait⟩,rfl⟩
  have noReady : checkDirectOriginalWhereWire497 p t (.availability {wire with state := .ready}) = false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    obtain ⟨other,r,rel,eq⟩ :=
      (direct_original_where_check_iff_independent_meaning497 ..).mp yes
    have state : r.availability = .ready := congrArg OriginalAvailabilityWire497.state eq
    have low : r.span.tail.lower = old.pending.input.tail := by
      have digest : r.digest = key := congrArg OriginalAvailabilityWire497.whereDigest eq
      have actualDigest : r.digest = originalWhereDigest496 p r.span r.claim := by
        rcases r with ⟨a,c,tag,d⟩
        cases tag <;> exact rel.2.2.2.2
      exact congrArg OriginalWhereDigest496.lower (actualDigest.symm.trans digest)
    have canRead : GeneralDeclarativeLowerKnown321.Ready
        (GeneralDeclarativeWitnessOrigins350.support other) (spanWhereQuery494 p r.span).demand := by
      rcases r with ⟨a,c,tag,d⟩
      cases tag
      · contradiction
      · exact rel.2.2.2.1
    have known := (checked_projected_lower_matches_where_readiness496 other r.span).mpr canRead
    obtain ⟨tag,knows⟩ := (check_projected_constructor_exact496 other _).mp known
    rw [low] at knows
    exact every_old_exact_open_tail_is_unknown_under_any_attached_table496 old.pending.input other tag knows
  exact ⟨existing,ord,i,read,checked,noReady⟩

end Yulang.GeneralDeclarativeI65.I72.OpenTail414
