import Yulang.GeneralDeclarativeI65I74G08GuardedReadyInputMeaning520
import Yulang.GeneralDeclarativeI65I74GuardedSourceClashExact507

set_option maxHeartbeats 28000000
namespace Yulang.GeneralDeclarativeI65.I72.WholeMerge517

open RetainedFull445 (FullProblem)
open SourceSupport502
open GeneralDeclarations (Declaration)
open GeneralDeclarativeHead320 (Equation)
open GeneralDeclarativeLowerKnown321 (Ready)
open CandidateTape485

/-- Independent finite list of old positive clash keys, paired with
the real original row ordinals. This list is only a superset: the
I-103 guard, the precise outer witness, and readiness are rechecked. -/
def finiteOuterWiresFromSource520 {p : FullProblem} (s : SourceLedger502 p) : List GuardedOuterWire520 :=
  (sourceClashKeySuperset503 s).flatMap fun k =>
    (List.range p.old.state.core.current.ordinary.equations.length).map fun i => ⟨k,i,[]⟩

theorem every_guarded_outer_rival_wire_is_already_in_the_finite_original_source_inventory520
    {p : FullProblem} {s : SourceLedger502 p} {i ord d}
    (r : GuardedOuterRival520 s i ord d) :
    literalOuterWire520 r ∈ finiteOuterWiresFromSource520 s := by
  apply List.mem_flatMap.mpr
  refine ⟨r.key,all_real_source_clashes_have_keys_in_the_finite_pinned_original_catalogue503 s _ r.guarded.1,?_⟩
  exact List.mem_map.mpr ⟨r.outer.sourceOrdinal,List.mem_range.mpr
    (List.getElem?_eq_some_iff.mp r.outer.centerAt).1,rfl⟩

def synthesizeReadyOuterRival520 {p : FullProblem} (s : SourceLedger502 p) (i ord : Nat) (d : Declaration) :
    Option (GuardedOuterRival520 s i ord d) :=
  if allOriginalLowersReady520 s then
    (finiteOuterWiresFromSource520 s).findSome? (readGuardedOuterRival520 s i ord d)
  else none

theorem a_ready_outer_rival_is_synthesized_iff_independently_certified_and_supported520
    {p : FullProblem} (s : SourceLedger502 p) (i ord : Nat) (d : Declaration) :
    (synthesizeReadyOuterRival520 s i ord d).isSome = true ↔
      Nonempty (GuardedOuterRival520 s i ord d) ∧ Ready s.backed p.old.root.demand := by
  constructor
  · intro has
    obtain ⟨r,_⟩ := Option.isSome_iff_exists.mp has
    refine ⟨⟨r⟩,(checked_lower_readiness_means_every_original_lower_has_independent_known_support520 s).mp ?_⟩
    cases ready : allOriginalLowersReady520 s with
    | true => rfl
    | false => simp [synthesizeReadyOuterRival520,ready] at has
  · rintro ⟨⟨r⟩,known⟩
    have yes := (checked_lower_readiness_means_every_original_lower_has_independent_known_support520 s).mpr known
    simp only [synthesizeReadyOuterRival520,yes,ite_true,List.isSome_findSome?,List.any_eq_true]
    exact ⟨literalOuterWire520 r,every_guarded_outer_rival_wire_is_already_in_the_finite_original_source_inventory520 r,
      by simp [every_guarded_outer_rival_has_its_exact_same_center_wire520 r]⟩

abbrev ExplicitOriginalRivalRequests520 (p : FullProblem) (rows : List Equation) :=
  (i ord : Nat) → (d : Declaration) → OriginalRosterCell485 p i (ord,d) →
    Option (Sum (ActualCandidateAssessment518 p rows ord d) Unit)

def produceRequestedOuterRivalInputs520 {p : FullProblem} (s : SourceLedger502 p) {rows : List Equation}
    (requests : ExplicitOriginalRivalRequests520 p rows) : OriginalAssessmentInput520 p rows :=
  fun i ord d cell => do
    match ← requests i ord d cell with
    | .inl old => pure (.inl old)
    | .inr () => (synthesizeReadyOuterRival520 s i ord d).map (fun one => .inr (literalOuterWire520 one))

theorem finite_synthesizer_preserves_original_diagnostics_and_never_makes_up_an_unasked_rival520
    {p : FullProblem} (s : SourceLedger502 p) {rows}
    (request : ExplicitOriginalRivalRequests520 p rows) {i ord d} (cell : OriginalRosterCell485 p i (ord,d)) :
    (request i ord d cell = none → produceRequestedOuterRivalInputs520 s request i ord d cell = none) ∧
    (∀ old, request i ord d cell = some (.inl old) →
      produceRequestedOuterRivalInputs520 s request i ord d cell = some (.inl old)) := by
  exact ⟨fun none => by simp [produceRequestedOuterRivalInputs520,none],
    fun old given => by simp [produceRequestedOuterRivalInputs520,given]⟩

theorem each_synthesized_native_guarded_wire_roundtrips_at_the_same_ready_original_source_cell520
    {p : FullProblem} (s : SourceLedger502 p) {rows}
    (requests : ExplicitOriginalRivalRequests520 p rows) {i ord d} (cell : OriginalRosterCell485 p i (ord,d))
    (asked : requests i ord d cell = some (.inr ())) (r : GuardedOuterRival520 s i ord d)
    (compiled : synthesizeReadyOuterRival520 s i ord d = some r) :
    readGuardedAssessment520 s
      (requireOriginalLowersBeforeNewRivals520 s (produceRequestedOuterRivalInputs520 s requests))
      i ord d cell = some (.guarded r) := by
  have has := (a_ready_outer_rival_is_synthesized_iff_independently_certified_and_supported520 s i ord d).mp
    (by simp [compiled])
  apply (any_ready_guarded_negative_cites_an_original_same_center_wire_and_no_unknown_lower520 s _ cell r).mpr
  exact ⟨by simp [produceRequestedOuterRivalInputs520,asked,compiled],has.2⟩

theorem the_exact_new_rival_gives_the_frozen_I103_source_verdict_at_that_slot520
    {p : FullProblem} {s : SourceLedger502 p} {i ord d}
    (r : GuardedOuterRival520 s i ord d) (cell : OriginalRosterCell485 p i (ord,d)) :
    GuardedLocalVerdict507 s i ord d .rigidMismatch :=
  ⟨cell,r.key,r.sameSlot.1,r.sameSlot.2,r.guarded⟩

theorem the_frozen_source_supply_replays_the_same_guarded_negative_but_not_the_new_positive_lane520
    (supply : SourceSupply507) {p : FullProblem} {s : SourceLedger502 p} {i ord d}
    (r : GuardedOuterRival520 s i ord d) (cell : OriginalRosterCell485 p i (ord,d)) :
    ∃ rows w, readCandidateReceipt502 rows i ord d w = some .rigidMismatch ∧
      G05ExactLocalProtocol487 (readCandidateReceipt502 rows) (GuardedLocalVerdict507 s) := by
  have same : focusSource502 p p.old.root = p := by cases p; rfl
  have ctx : SourceAuthority507 s ∧ SourceCertificates507 s ∧ SourceModelSound507 s := by
    have fromSupply := supply p p.old.root .root
    rw [same] at fromSupply
    exact fromSupply s
  obtain ⟨rows,table⟩ := ctx.2.1.localReceipt
  obtain ⟨w,passed⟩ := table.2 i ord d .rigidMismatch
    (the_exact_new_rival_gives_the_frozen_I103_source_verdict_at_that_slot520 r cell)
  exact ⟨rows,w,passed,table⟩

end Yulang.GeneralDeclarativeI65.I72.WholeMerge517
