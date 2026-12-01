import Yulang.GeneralDeclarativeI65I74I107SourceNamedCentrePacket555

namespace Yulang.I107FixedGoals550

open GeneralDeclarativeI65 (AuthoredCandidate CandidateTape SourceHead TapedMatch visible)
open GeneralDeclarativeWhere319 (Capture)

def readCandidateCapture555 {s q d} (c : AuthoredCandidate s q d) (binder : Nat) : Option Capture :=
  match c.head with
  | .ordered cap _ => some (cap binder)
  | .joined _ => none

def checkCandidateRawCentre555 {s q d} (c : AuthoredCandidate s q d)
    (j : Nat) (left right : List Nat) : Bool :=
  match readPairedSourceCentre555 s q d j left right with
  | some (binder,root) =>
    match readCandidateCapture555 c binder with
    | some cap => decide (cap.center = root)
    | none => false
  | none => false

theorem accepted_candidate_centre_replays_the_physical_paths_of_its_own_declared_head555
    {s q d} (c : AuthoredCandidate s q d) (j : Nat) (left right : List Nat)
    (ok : checkCandidateRawCentre555 c j left right = true) :
    ∃ binder cap,
      readCandidateCapture555 c binder = some cap ∧
      IsPairedRawCentre555 s q d j left right binder cap.center := by
  cases got : readPairedSourceCentre555 s q d j left right with
  | none => simp [checkCandidateRawCentre555,got] at ok
  | some p =>
    obtain ⟨binder,root⟩ := p
    cases candidate : readCandidateCapture555 c binder with
    | none => simp [checkCandidateRawCentre555,got,candidate] at ok
    | some cap =>
      have exactId : cap.center = root := by
        simpa [checkCandidateRawCentre555,got,candidate] using ok
      refine ⟨binder,cap,candidate,?_⟩
      rw [exactId]
      exact (paired_source_read_matches_the_actual_binder_and_the_shared_raw_child555 _ _ _ _ _ _ _ _).mp got

namespace OriginalCapture35Fixture555
open Yulang.G20OriginalEnd534.ActualRawThree

noncomputable def reboundCandidate31_555 : AuthoredCandidate s root decl :=
  { originalCandidate with head := originalDeclaredHeadWithTheWrittenDeepReadsButAt31_555 }

noncomputable def reboundOldTape31_555 : CandidateTape s root (visible s root) :=
  exact_only_visible.symm ▸ .next (.matched reboundCandidate31_555) .nil

theorem the_rebound_candidate_passes_the_old_tape_but_fails_source_centre_readback555 :
    TapedMatch s root reboundOldTape31_555 decl ∧
    checkCandidateRawCentre555 originalCandidate 0 [0,1,2] [3,4,5] = true ∧
    checkCandidateRawCentre555 reboundCandidate31_555 0 [0,1,2] [3,4,5] = false := by
  constructor
  · have readback : ∀ roster (same : roster = [decl]),
        let t : CandidateTape s root roster := same.symm ▸ .next (.matched reboundCandidate31_555) .nil
        t.waits = false ∧ t.live = [decl] := by
      intro roster same
      cases same
      exact ⟨rfl,rfl⟩
    obtain ⟨idle,winning⟩ := readback _ exact_only_visible
    exact ⟨no_old_root_cycle_on_the_actual_lower_demand,idle,winning⟩
  · decide +kernel

end OriginalCapture35Fixture555
end Yulang.I107FixedGoals550
