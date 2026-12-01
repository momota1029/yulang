import Yulang.GeneralDeclarativeI65I74G07SplitCellReader517
import Yulang.GeneralDeclarativeI65I74G07ReadNativeRival510

set_option maxHeartbeats 19000000
namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open GeneralDeclarations (Declaration)
open GeneralDeclarativeI65 (State)

def checkAtWinnerSlot517 {s : GeneralDeclarativeI65.State} {q : I72.Request} {row : Declaration}
    (chosen : Nat) (candidate : AuthoredCandidate s q row) : AssessmentReader510 s q :=
  fun i d =>
    if i = chosen then
      if eq : row = d then some (.matched (eq ▸ candidate)) else none
    else
      (readNativeRival510 s q d).map .incompatible

theorem exact_winner_slot_checks_the_same_candidate_and_never_falls_back517
    {s : GeneralDeclarativeI65.State} {q : I72.Request} {row d : Declaration}
    (chosen : Nat) (c : AuthoredCandidate s q row) :
    checkAtWinnerSlot517 chosen c chosen row = some (.matched c) ∧
      (d ≠ row → checkAtWinnerSlot517 chosen c chosen d = none) := by
  refine ⟨by simp [checkAtWinnerSlot517],?_⟩
  intro h
  simp [checkAtWinnerSlot517,Ne.symm h]

theorem every_genuine_settled_miss_can_be_replayed_without_a_label_or_pending_bit517
    {s : GeneralDeclarativeI65.State} {q : I72.Request} {row : Declaration}
    (chosen : Nat) (c : AuthoredCandidate s q row) {i : Nat} {d : Declaration}
    (other : i ≠ chosen) (miss : RigidCandidateMiss s q d) :
    ∃ replayed, checkAtWinnerSlot517 chosen c i d = some (.incompatible replayed) := by
  obtain ⟨r,yes⟩ := Option.isSome_iff_exists.mp
    ((native_rival_search_is_complete_only_for_the_old_positive_miss_relation510 s q d).mpr ⟨miss⟩)
  exact ⟨r,by simp [checkAtWinnerSlot517,other,yes]⟩

theorem replay_empty_settled_suffix_from_actual_misses517
    {s : GeneralDeclarativeI65.State} {q : I72.Request} {rows : List Declaration}
    (t : CandidateTape s q rows) (settled : t.waits = false) (empty : t.live = [])
    {row : Declaration} (c : AuthoredCandidate s q row) (chosen i : Nat)
    (behind : chosen < i) :
    ∃ new : CandidateTape s q rows,
      replayAssessments510 (checkAtWinnerSlot517 chosen c) i rows = some new ∧
      new.live = [] ∧ new.waits = false := by
  induction t generalizing i with
  | nil => exact ⟨.nil,rfl,rfl,rfl⟩
  | @next d ds a t ih =>
    cases a with
    | matched _ => simp [CandidateTape.live] at empty
    | waiting _ => simp [CandidateTape.waits] at settled
    | incompatible old =>
      obtain ⟨r,hit⟩ := every_genuine_settled_miss_can_be_replayed_without_a_label_or_pending_bit517
        chosen c (show i ≠ chosen by omega) old
      obtain ⟨tail,run,live,wait⟩ := ih settled empty (i+1) (by omega)
      exact ⟨.next (.incompatible r) tail,
        by simp [replayAssessments510,hit,run],live,wait⟩

theorem replay_settled_tape_from_one_checked_head_and_only_actual_misses517
    {s : GeneralDeclarativeI65.State} {q : I72.Request} {rows : List Declaration} {t : CandidateTape s q rows}
    {row : Declaration} {c : AuthoredCandidate s q row} {j : Nat}
    (atI : StoredAt395 t c j) (settled : t.waits = false) (one : t.live = [row])
    (i : Nat) :
    ∃ new : CandidateTape s q rows,
      replayAssessments510 (checkAtWinnerSlot517 (i+j) c) i rows = some new ∧
      new.live = [row] ∧ new.waits = false ∧ StoredAt395 new c j := by
  induction atI generalizing i with
  | here c tail =>
    have alive : tail.live = [] := List.cons.inj (show _ :: tail.live = [_] from one) |>.2
    have quiet : tail.waits = false := settled
    obtain ⟨replayed,all,live,wait⟩ :=
      replay_empty_settled_suffix_from_actual_misses517 tail quiet alive c i (i+1) (by omega)
    refine ⟨.next (.matched c) replayed,?_,?_,wait,.here _ _⟩
    · simp [replayAssessments510,checkAtWinnerSlot517,all]
    · change _ :: replayed.live = [_]
      rw [live]
  | @later d ds row c j a tail atJ ih =>
    cases a with
    | matched _ =>
      have inside := every_independent_actual_match_occurs_at_its_own_physical_slot510 atJ
      have someLive : row ∈ tail.live := by
        rw [← positioned_hits_project_to_the_entire_original_live_scan510]
        exact List.mem_map.mpr ⟨_,inside,rfl⟩
      have impossible : tail.live = [] :=
        List.cons.inj (show d :: tail.live = [row] from one) |>.2
      rw [impossible] at someLive
      contradiction
    | waiting _ => simp [CandidateTape.waits] at settled
    | incompatible miss =>
      obtain ⟨other,yes⟩ :=
        every_genuine_settled_miss_can_be_replayed_without_a_label_or_pending_bit517
          (i+(j+1)) c (show i ≠ i+(j+1) by omega) miss
      obtain ⟨rest,ran,live,quiet,stored⟩ := ih settled one (i+1)
      have sum : i+(j+1) = i+1+j := by omega
      refine ⟨.next (.incompatible other) rest,?_,live,quiet,.later _ stored⟩
      rw [sum] at yes
      simp [replayAssessments510,yes,sum,ran]

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
