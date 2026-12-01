import Yulang.GeneralDeclarativeI65I74FixedMixedHeadCapture505
import Yulang.GeneralDeclarativeI65I74BinderEndpointNativeWindow505

namespace Yulang.GeneralDeclarativeI65.I72.SourceSupport502
open GeneralDeclarations (Declaration)
open CandidateTape485 (OriginalRosterCell485 roster_cell_reads_exactly_its_two_original_slots485)
open RetainedFull445 (FullProblem)
open G06Scope498

/-- Separation concerns the exact independently justified clash guard,
not the C503 unrestricted source-conflict reader. The positive certificate
may come from any old source route, including a genuine mixed one. -/
theorem any_actual_g05_match_evidence_excludes_the_guarded_clash_at_that_cell505
    {p : FullProblem} (s : SourceLedger502 p) {i ord : Nat} {d : Declaration}
    (m : I72.Model) (fit : FitsFull p.state m)
    (positive : LocalModelEvidence502 s m i ord d .rigidMatch)
    (key : G06ConflictKey498) (index : key.index=i) (ordinal : key.ordinal=ord) (token : List Nat) :
    readClashWithScope504 s (checkNoActualNativeByBinderEnds505 p) key token = false := by
  cases passed : readClashWithScope504 s (checkNoActualNativeByBinderEnds505 p) key token with
  | false => rfl
  | true =>
    obtain ⟨other,otherFound,impossible⟩ :=
      (the_binder_scan_retains_both_original_model_interfaces505 s).2 key token passed m fit
    have aligned : OriginalRosterCell485 p i (ord,other) := by
      simpa only [index,ordinal] using otherFound
    have same : other=d := congrArg Prod.snd (Option.some.inj
      (((roster_cell_reads_exactly_its_two_original_slots485 ..).mpr aligned).symm.trans
        ((roster_cell_reads_exactly_its_two_original_slots485 ..).mpr positive.1)))
    subst other
    exact False.elim (impossible positive.2)

theorem any_existing_g05_source_match_excludes_the_guarded_clash_in_a_full_fit505
    {p : FullProblem} (s : SourceLedger502 p) {i ord : Nat} {d : Declaration}
    (m : I72.Model) (fit : FitsFull p.state m)
    (matched : LocalVerdict502 s i ord d .rigidMatch)
    (key : G06ConflictKey498) (idx : key.index=i) (ordEq : key.ordinal=ord) (token : List Nat) :
    readClashWithScope504 s (checkNoActualNativeByBinderEnds505 p) key token = false := by
  obtain ⟨cell,c,heads⟩ := matched
  exact any_actual_g05_match_evidence_excludes_the_guarded_clash_at_that_cell505 s m fit
    ⟨cell,c,GeneralDeclarativeI65.deep_heads_sound heads m fit.1⟩ key idx ordEq token

theorem a_checked_mixed_capture_blocks_only_the_guarded_same_cell_mismatch505
    {p : FullProblem} (s : SourceLedger502 p) {i ord : Nat} {d : Declaration}
    (cell : OriginalRosterCell485 p i (ord,d)) {ws : List G06HeadWire499}
    {fallback : Nat → GeneralDeclarativeWhere319.Capture}
    (positive : (readFixedMixedCapture505 p.old.state.core p.old.root.demand.arguments d.head ws fallback).isSome
      = true)
    (m : I72.Model) (fit : FitsFull p.state m) (key : G06ConflictKey498)
    (idx : key.index=i) (ordEq : key.ordinal=ord) (token : List Nat) :
    readClashWithScope504 s (checkNoActualNativeByBinderEnds505 p) key token = false :=
  any_actual_g05_match_evidence_excludes_the_guarded_clash_at_that_cell505 s m fit
    (fixed_mixed_capture_packet_supplies_old_g05_meaning_in_both_forms505 s cell positive m fit.1).2
    key idx ordEq token

end Yulang.GeneralDeclarativeI65.I72.SourceSupport502
