import Yulang.GeneralDeclarativeI65I74G09StabilityAndOldGate522
import Yulang.GeneralDeclarativeI65I74X6AmbiguousRule417

set_option maxHeartbeats 43000000
namespace Yulang.GeneralDeclarativeI65.I72.MergedAmbiguity522

open RetainedFull445 (FullProblem)
open SourceSupport502 (SourceLedger502)
open GeneralDeclarations (Declaration)
open GeneralDeclarativeI65 (AuthoredCandidate)
open CandidateTape485 (visible485 OriginalRosterCell485 rosterCell485
  no_visible_slot_is_lost_in_the_exact_roster485 roster_cell_reads_exactly_its_two_original_slots485)

private theorem localRosterSeat522 (p : FullProblem) (i : Nat) (d : Declaration)
    (atD : (visible485 p)[i]? = some d) :
    ∃ raw, OriginalRosterCell485 p i (raw,d) := by
  have within := (List.getElem?_eq_some_iff.mp atD).1
  obtain ⟨⟨raw,old⟩,loc⟩ := no_visible_slot_is_lost_in_the_exact_roster485 p ⟨i,within⟩
  have exact := (roster_cell_reads_exactly_its_two_original_slots485 ..).mp loc
  have same : old = d := Option.some.inj (exact.1.symm.trans atD)
  exact ⟨raw,same ▸ exact⟩

private theorem castRosterKeepsMatchIds522 {p : FullProblem} {s : SourceLedger502 p} {i ds es}
    (equal : ds = es) (t : G09Roster522 s i ds) :
    (show G09Roster522 s i es from equal ▸ t).matchIds = t.matchIds := by
  cases equal
  rfl

private theorem castRosterKeepsWaiting522 {p : FullProblem} {s : SourceLedger502 p} {i ds es}
    (equal : ds = es) (t : G09Roster522 s i ds) :
    (show G09Roster522 s i es from equal ▸ t).waiting = t.waiting := by
  cases equal
  rfl

private theorem acceptedStableTwoOldMatches522
    {p : FullProblem} (s : SourceLedger502 p) {a b : Declaration}
    (atList : visible485 p = [a,b])
    (ma : AuthoredCandidate p.old.state.core p.old.root a)
    (mb : AuthoredCandidate p.old.state.core p.old.root b)
    (distinct : a.id ≠ b.id)
    (safe : ¬ RootCycle p.old.state p.old.root) :
    ∃ t : G09Roster522 s 0 (visible485 p),
      t.matchIds = [a.id,b.id] ∧
      checkStableG09Ambiguity522 t .stableFileEnd (some (.allSafe t.rawOrdinals))
        t.canonicalIds X6Ambiguous417.report417 = true := by
  obtain ⟨ra,sa⟩ := localRosterSeat522 p 0 a (by simp [atList])
  obtain ⟨rb,sb⟩ := localRosterSeat522 p 1 b (by simp [atList])
  let t₂ : G09Roster522 s 0 [a,b] :=
    .cons sa (.originalMatch (.legacy ma)) (.cons sb (.originalMatch (.legacy mb)) .nil)
  let t : G09Roster522 s 0 (visible485 p) := atList.symm ▸ t₂
  have ids : t.matchIds = [a.id,b.id] := (castRosterKeepsMatchIds522 atList.symm t₂).trans rfl
  have many : 2 ≤ t.canonicalIds.length := by
    change 2 ≤ t.matchIds.eraseDups.length
    rw [distinct_two_ids_are_exactly_the_threshold_for_nonduplicated_ambiguity522]
    exact ⟨a.id,b.id,by simp [ids],by simp [ids],distinct⟩
  exact ⟨t,ids,(stable_ambiguity_acceptance_is_exact_for_the_frozen_local_G09_judgment522 ..).mpr
    ⟨rfl,safe,rfl,(castRosterKeepsWaiting522 atList.symm t₂).trans rfl,
      many,rfl,rfl,rfl,rfl⟩⟩

/-- Preserve the original independently checked two-head X6 example on
the common core contract. This does not enable an old entry as an
automatic fallback for a failed signed observation tape. -/
theorem the_old_exact_x6_two_head_diagnostic_has_the_same_scoped_g09_result522
    {p : FullProblem} (s : SourceLedger502 p) (a : X6Ambiguous417.Ambiguous p.old.state p.old.root) :
    ∃ t : G09Roster522 s 0 (visible485 p),
      (t.matchIds = [a.plain.candidate.decl.id,a.ground.candidate.decl.id] ∨
       t.matchIds = [a.ground.candidate.decl.id,a.plain.candidate.decl.id]) ∧
      checkStableG09Ambiguity522 t .stableFileEnd (some (.allSafe t.rawOrdinals))
        t.canonicalIds X6Ambiguous417.report417 = true := by
  let plain : AuthoredCandidate p.old.state.core p.old.root a.plain.candidate.decl :=
    ⟨a.plain.candidate.found,a.plain.candidate.covered,a.plain.candidate.signature,a.plain.originalHead⟩
  let ground : AuthoredCandidate p.old.state.core p.old.root a.ground.candidate.decl :=
    ⟨a.ground.candidate.found,a.ground.candidate.covered,a.ground.candidate.signature,a.ground.originalHead⟩
  have safe := X6Ambiguous417.root_safe417 a.visits
  rcases a.ordered with direct|reverse
  · obtain ⟨t,ids,accepted⟩ := acceptedStableTwoOldMatches522 s direct plain ground a.distinct safe
    exact ⟨t,Or.inl ids,accepted⟩
  · obtain ⟨t,ids,accepted⟩ := acceptedStableTwoOldMatches522 s reverse ground plain (Ne.symm a.distinct) safe
    exact ⟨t,Or.inr ids,accepted⟩

end Yulang.GeneralDeclarativeI65.I72.MergedAmbiguity522
