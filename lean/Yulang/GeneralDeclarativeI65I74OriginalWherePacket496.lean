import Yulang.GeneralDeclarativeI65I74OriginalWhereMeaning496

set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.OpenTail414
open GeneralDeclarativeWitnessOrigins350 (Table Attached attach)
open RetainedFull445 (FullProblem)

theorem attachment_membership_guard_is_exact496 (s : GeneralDeclarativeHead320.State) (t : Table) :
    (attach s t).isSome = true ↔ Nonempty (Attached s t) := by
  constructor
  · intro recognized
    exact ⟨(attach s t).get recognized⟩
  · rintro ⟨att⟩
    have source : t.authored.all (fun e => decide (e ∈ s.equations)) = true :=
      List.all_eq_true.mpr (fun _ h => decide_eq_true (att.authored h))
    have produced : t.produced.all (fun q => decide (q.1 ∈ s.equations)) = true :=
      List.all_eq_true.mpr (fun row h => decide_eq_true (att.produced row h))
    simp [attach,source,produced]

/-- Root K2 requires no readiness packet. Otherwise validate the
physical row membership before using the contextual provenance table. -/
def originalWherePacketReport496 (p : FullProblem) (a : RawWhereSpan494)
    (c : RawTailCandidateClaim493) (t : Table) : Option OriginalWhereReport496 :=
  let s := p.old.state.core.current.ordinary
  if checkRawDemandCycle496 s p.old.root.demand then some .rawRootCycle
  else if (attach s t).isSome then originalWhereReport496 p a c t
  else none

def checkOriginalWherePacketReport496 (p : FullProblem) (a : RawWhereSpan494)
    (c : RawTailCandidateClaim493) (t : Table) (r : OriginalWhereReport496) : Bool :=
  decide (originalWherePacketReport496 p a c t = some r)

theorem no_attachment_is_necessary_for_the_actual_raw_cycle496 (p : FullProblem)
    (a : RawWhereSpan494) (c : RawTailCandidateClaim493) (t : Table)
    (root : RootCycle p.old.state p.old.root) :
    originalWherePacketReport496 p a c t = some .rawRootCycle := by
  have seen := (check_raw_K2_is_original_RootCycle496 p).mpr root
  simp [originalWherePacketReport496,seen]

theorem packet_original_where_is_exact_off_raw_root_cycle496 (p : FullProblem)
    (a : RawWhereSpan494) (c : RawTailCandidateClaim493) (t : Table) (r : OriginalWhereReport496)
    (safe : ¬ RootCycle p.old.state p.old.root) :
    checkOriginalWherePacketReport496 p a c t r = true ↔
      ∃ att : Attached p.old.state.core.current.ordinary t, OriginalWhereReportMeaning496 att a c r := by
  have no :
      checkRawDemandCycle496 p.old.state.core.current.ordinary p.old.root.demand = false :=
    Bool.eq_false_iff.mpr fun h => safe ((check_raw_K2_is_original_RootCycle496 p).mp h)
  let g := attach p.old.state.core.current.ordinary t
  have claim : originalWherePacketReport496 p a c t =
      if g.isSome then originalWhereReport496 p a c t else none := by simp [originalWherePacketReport496,no,g]
  rw [checkOriginalWherePacketReport496,decide_eq_true_eq,claim]
  cases isPresent : g.isSome
  · simp only [Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_iff]
    rintro ⟨att,_⟩
    have yes := (attachment_membership_guard_is_exact496 _ _).mpr ⟨att⟩
    change g.isSome = true at yes
    rw [isPresent] at yes
    cases yes
  · simp only [↓reduceIte]
    have ⟨att⟩ := (attachment_membership_guard_is_exact496 _ _).mp isPresent
    constructor
    · intro yes
      exact ⟨att,(check_original_where_report_exact496 att a c r).mp (decide_eq_true yes)⟩
    · rintro ⟨att,yes⟩
      exact of_decide_eq_true ((check_original_where_report_exact496 att a c r).mpr yes)

theorem bad_physical_attachment_is_not_a_local_pending_or_mismatch496 (p : FullProblem)
    (a : RawWhereSpan494) (c : RawTailCandidateClaim493) (t : Table)
    (safe : ¬ RootCycle p.old.state p.old.root)
    (bad : ¬ Nonempty (Attached p.old.state.core.current.ordinary t)) :
    originalWherePacketReport496 p a c t = none := by
  have noCycle :
      checkRawDemandCycle496 p.old.state.core.current.ordinary p.old.root.demand = false :=
    Bool.eq_false_iff.mpr fun h => safe ((check_raw_K2_is_original_RootCycle496 p).mp h)
  have noAttach : (attach p.old.state.core.current.ordinary t).isSome = false :=
    Bool.eq_false_iff.mpr fun h => bad ((attachment_membership_guard_is_exact496 _ _).mp h)
  simp [originalWherePacketReport496,noCycle,noAttach]

end Yulang.GeneralDeclarativeI65.I72.OpenTail414
