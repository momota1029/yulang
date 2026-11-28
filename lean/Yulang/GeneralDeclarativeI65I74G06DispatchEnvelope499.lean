import Yulang.GeneralDeclarativeI65I74G06LocalWire498

namespace Yulang.GeneralDeclarativeI65.I72.G06Scope498
open RetainedFull445 (FullProblem)
open GeneralDeclarativeWitnessOrigins350 (Table attach)
open GeneralDeclarativeOrigins321 (Supported)

def checkG06DispatchEnvelope499 (p : FullProblem) (t : Table) (frame : G06ReadFrame498 p)
    (conflict : G06ReadConflict498) (correlation : G06ReadCorrelation498 p) :
    Sum Flat481.FlatReport G06Report498 →
      Sum Flat481.FlatWitness G06FiniteWitness498 → Bool
  | .inl r, .inl w => Flat481.check_full_flat p r w
  | .inr r, .inr w => checkG06LocalWire498 p t frame conflict correlation r w
  | _, _ => false

/-- All former reports and witnesses retain precisely the executable Flat481 branch. -/
theorem g06_envelope_preserves_entire_flat_lane499
    (p : FullProblem) (t : Table) (frame : G06ReadFrame498 p)
    (conflict : G06ReadConflict498) (correlation : G06ReadCorrelation498 p)
    (r : Flat481.FlatReport) (w : Flat481.FlatWitness) :
    checkG06DispatchEnvelope499 p t frame conflict correlation (.inl r) (.inl w) =
      Flat481.check_full_flat p r w := rfl

/-- A witness of one lane cannot certify a report of the other, even on a raw cycle. -/
theorem g06_envelope_rejects_both_mixed_lane_directions499
    (p : FullProblem) (t : Table) (frame : G06ReadFrame498 p)
    (conflict : G06ReadConflict498) (correlation : G06ReadCorrelation498 p)
    (r : Flat481.FlatReport) (s : G06Report498) (w : Flat481.FlatWitness) (v : G06FiniteWitness498) :
    checkG06DispatchEnvelope499 p t frame conflict correlation (.inl r) (.inr v) = false ∧
    checkG06DispatchEnvelope499 p t frame conflict correlation (.inr s) (.inl w) = false :=
  ⟨rfl,rfl⟩

theorem g06_envelope_exactly_detects_raw_root_with_no_readers_or_support499
    (p : FullProblem) (t : Table) (frame : G06ReadFrame498 p)
    (conflict : G06ReadConflict498) (correlation : G06ReadCorrelation498 p) :
    (∃ w, checkG06DispatchEnvelope499 p t frame conflict correlation (.inr .rawRoot) (.inr w) = true)
      ↔ RootCycle p.old.state p.old.root := by
  rw [←g06_raw_root_test_does_not_need_a_support_table498 p]
  cases raw : checkG06ActualRawRoot498 p
  · cases attached : (attach p.old.state.core.current.ordinary t).isSome <;>
      simp [checkG06DispatchEnvelope499,checkG06LocalWire498,raw,attached]
  · exact ⟨fun _ => rfl,fun _ => ⟨⟨[],[]⟩,by simp [checkG06DispatchEnvelope499,checkG06LocalWire498,raw]⟩⟩

theorem g06_envelope_gives_actual_raw_root_priority499
    (p : FullProblem) (t : Table) (frame : G06ReadFrame498 p)
    (conflict : G06ReadConflict498) (correlation : G06ReadCorrelation498 p)
    (root : RootCycle p.old.state p.old.root)
    (r : G06Report498) (w : G06FiniteWitness498) (notRoot : r ≠ .rawRoot) :
    checkG06DispatchEnvelope499 p t frame conflict correlation (.inr r) (.inr w) = false :=
  (actual_raw_k2_overrides_local_wires_before_any_external_reader498 p t frame conflict correlation root).2
    r w notRoot

/-- The only extra hypothesis relative to the corresponding G06 goal fields
is the still-missing exact correlation verifier. This is not a proof of the goal. -/
theorem g06_envelope_sound_in_every_original_fit_given_exact_correlation499
    {p : FullProblem} {t : Table} {completed : Nat → Prop}
    {source : Supported p.old.state.core.current.ordinary completed} (support : G06SupportExact498 source t)
    {frame : G06ReadFrame498 p} {allow : G06FrameAuthority498 p}
    (authority : G06FrameInputExact498 frame allow)
    {conflict : G06ReadConflict498} {known : G06ConflictKey498 → Prop}
    (conflicts : G06ConflictInputExact498 source conflict known)
    {correlation : G06ReadCorrelation498 p} (exact : G06CorrelationInputExact498 allow correlation)
    (r : G06Report498) (w : G06FiniteWitness498)
    (accepts : checkG06DispatchEnvelope499 p t frame conflict correlation (.inr r) (.inr w) = true) :
    G06LocalMeaning498 source allow known r ∧
      ∀ m : I72.Model, Fits p.old.state m → G06OriginalModelEvidence498 m allow r := by
  have localMeaning := (g06_partial_direct_wire_exact_with_independent_correlated_reader498
    support authority conflicts exact r).mp ⟨w,accepts⟩
  exact ⟨localMeaning,fun m fit =>
    g06_independent_meaning_reflects_the_actual_frame_or_failed_head498 conflicts r localMeaning m fit⟩

theorem g06_envelope_has_finite_witness_given_exact_correlation499
    {p : FullProblem} {t : Table} {completed : Nat → Prop}
    {source : Supported p.old.state.core.current.ordinary completed} (support : G06SupportExact498 source t)
    {frame : G06ReadFrame498 p} {allow : G06FrameAuthority498 p}
    (authority : G06FrameInputExact498 frame allow)
    {conflict : G06ReadConflict498} {known : G06ConflictKey498 → Prop}
    (conflicts : G06ConflictInputExact498 source conflict known)
    {correlation : G06ReadCorrelation498 p} (exact : G06CorrelationInputExact498 allow correlation)
    (r : G06Report498) (meaning : G06LocalMeaning498 source allow known r) :
    ∃ w, checkG06DispatchEnvelope499 p t frame conflict correlation (.inr r) (.inr w) = true :=
  (g06_partial_direct_wire_exact_with_independent_correlated_reader498 support authority conflicts exact r).mpr meaning

end Yulang.GeneralDeclarativeI65.I72.G06Scope498
