import Yulang.GeneralDeclarativeI65I74G07ReplaySettledRoster517

set_option maxHeartbeats 22000000
namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open GeneralDeclarations (Declaration DeclarationChecked)
open GeneralDeclarativeWitnessDeclaredState357 (authoredRegistry)
open GeneralDeclarativeI65 (unfilterOrdinal395)
open RetainedFull445 (FullProblem)

def replayOriginalHeaderFromItsWinner517 {p : FullProblem} {q : I72.Request} {d : Declaration}
    (i : Nat) (candidate : AuthoredCandidate p.old.state.core q d)
    (checked : DeclarationChecked (authoredRegistry p.old.state.core.current).constructors
      (authoredRegistry p.old.state.core.current).roles d) :
    Option (OriginalHeadHeader517 p q) := do
  let tape ← checkVisibleAssessments510 (checkAtWinnerSlot517 i candidate)
  let hit ← uniqueTapeWinner510 tape
  let origin ← readPositionedOrigin510 hit.hit
  if same : hit.hit.row = d then
    let known : DeclarationChecked (authoredRegistry p.old.state.core.current).constructors
        (authoredRegistry p.old.state.core.current).roles hit.hit.row := same.symm ▸ checked
    some ⟨hit.hit.row,tape,hit.picked,origin,known⟩
  else none

theorem replay_an_original_header_from_its_real_selected_head_without_receiving_any_rival_tape517
    {p : FullProblem} {q : I72.Request} (old : OriginalHeadHeader517 p q) :
    ∃ new : OriginalHeadHeader517 p q,
      replayOriginalHeaderFromItsWinner517 old.origin.visibleOrdinal old.origin.pick old.checked = some new ∧
      ∃ same : new.decl = old.decl,
        (same ▸ new.origin.pick : AuthoredCandidate p.old.state.core q old.decl) = old.origin.pick ∧
        new.origin.visibleOrdinal = old.origin.visibleOrdinal ∧ new.origin.rawOrdinal = old.origin.rawOrdinal := by
  obtain ⟨t,run,one,quiet,store⟩ :=
    replay_settled_tape_from_one_checked_head_and_only_actual_misses517
      old.origin.stored old.picked.settled old.picked.one 0
  change checkVisibleAssessments510 _ = some t at run
  rw [Nat.zero_add] at run
  let h : PositionedHit510 t := ⟨old.decl,old.origin.pick,old.origin.visibleOrdinal,store⟩
  have hit : h ∈ positionedHits510 t := every_independent_actual_match_occurs_at_its_own_physical_slot510 store
  have sole : positionedHits510 t = [h] := by
    have rest := positioned_hits_project_to_the_entire_original_live_scan510 t
    cases hs : positionedHits510 t with
    | nil => simp [hs] at hit
    | cons a as =>
      rw [hs,one,List.map_cons] at rest
      have nil := List.map_eq_nil_iff.mp (List.cons.inj rest).2
      subst as
      have eq : h = a := List.mem_singleton.mp (hs ▸ hit)
      rw [eq]
  have clear : OpenTail414.checkRawDemandCycle496 p.old.state.core.current.ordinary q.demand = false := by
    apply Bool.eq_false_iff.mpr
    exact fun yes => old.picked.clearRoot ((OpenTail414.check_raw_demand_cycle_exact496 ..).mp yes)
  obtain ⟨u,found,hu⟩ := original_singleton_scan_builds_exactly_its_positive_winner510 t h clear quiet sole
  rcases u with ⟨u,actual,pick⟩
  change u = h at hu
  subst u
  obtain ⟨o,reads,candidate,position⟩ := each_positioned_hit_reads_the_original_unfiltered_candidate510 h
  have ord : o.rawOrdinal = old.origin.rawOrdinal := by
    have hh := o.ordinal
    change o.visibleOrdinal = old.origin.visibleOrdinal at position
    rw [position] at hh
    exact Option.some.inj (hh.symm.trans old.origin.ordinal)
  refine ⟨⟨old.decl,t,pick,o,old.checked⟩,?_,rfl,candidate,position,ord⟩
  simp [replayOriginalHeaderFromItsWinner517,run,found,reads,h]

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
