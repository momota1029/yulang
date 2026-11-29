import Yulang.GeneralDeclarativeI65I74G06ExactSourceNat499

namespace Yulang.GeneralDeclarativeI65.I72.G06Scope498
open RetainedFull445 (FullProblem)
open GeneralDeclarativeOrigins321 (Supported)
open GeneralDeclarativeWitnessOrigins350 (Table)

def checkG06ConcreteEnvelope499 (p : FullProblem) (t : Table)
    (frame : G06ReadFrame498 p) (conflict : G06ReadConflict498) :
    Sum Flat481.FlatReport G06Report498 →
      Sum Flat481.FlatWitness G06FiniteWitness498 → Bool :=
  checkG06DispatchEnvelope499 p t frame conflict checkG06ExactCorrelationNat499

theorem concrete_g06_public_entry_keeps_original_flat_behavior499
    (p : FullProblem) (t : Table) (frame : G06ReadFrame498 p) (conflict : G06ReadConflict498)
    (old : Flat481.FlatReport) (w : Flat481.FlatWitness) :
    checkG06ConcreteEnvelope499 p t frame conflict (.inl old) (.inl w) =
      Flat481.check_full_flat p old w := rfl

theorem concrete_g06_public_entry_rejects_crossed_report_and_witness_tags499
    (p : FullProblem) (t : Table) (frame : G06ReadFrame498 p) (conflict : G06ReadConflict498)
    (old : Flat481.FlatReport) (w : Flat481.FlatWitness)
    (r : G06Report498) (v : G06FiniteWitness498) :
    checkG06ConcreteEnvelope499 p t frame conflict (.inl old) (.inr v) = false ∧
    checkG06ConcreteEnvelope499 p t frame conflict (.inr r) (.inl w) = false :=
  ⟨rfl,rfl⟩

/-- Raw original K2 is detected without assumptions on the physical table,
the sparse source receipt, completion, or either supplied reader. -/
theorem actual_raw_root_k2_is_both_exact_and_prioritized_by_concrete_entry499
    (p : FullProblem) (t : Table) (frame : G06ReadFrame498 p) (conflict : G06ReadConflict498) :
    ((∃ w, checkG06ConcreteEnvelope499 p t frame conflict (.inr .rawRoot) (.inr w) = true)
      ↔ RootCycle p.old.state p.old.root) ∧
    (RootCycle p.old.state p.old.root → ∀ r w, r ≠ .rawRoot →
      checkG06ConcreteEnvelope499 p t frame conflict (.inr r) (.inr w) = false) :=
  ⟨g06_envelope_exactly_detects_raw_root_with_no_readers_or_support499
      p t frame conflict checkG06ExactCorrelationNat499,
   fun actual => g06_envelope_gives_actual_raw_root_priority499
      p t frame conflict checkG06ExactCorrelationNat499 actual⟩

theorem concrete_g06_local_entry_has_exact_original_wire_iff499
    {p : FullProblem} {t : Table} {completed : Nat → Prop}
    {source : Supported p.old.state.core.current.ordinary completed} (support : G06SupportExact498 source t)
    {frame : G06ReadFrame498 p} {allowed : G06FrameAuthority498 p}
    (authority : G06FrameInputExact498 frame allowed)
    {conflict : G06ReadConflict498} {known : G06ConflictKey498 → Prop}
    (conflicts : G06ConflictInputExact498 source conflict known)
    (r : G06Report498) :
    (∃ w, checkG06ConcreteEnvelope499 p t frame conflict (.inr r) (.inr w) = true) ↔
      G06LocalMeaning498 source allowed known r :=
  g06_partial_direct_wire_exact_with_independent_correlated_reader498 support authority conflicts
    (original_g06_correlation_has_its_own_exact_finite_nat_reader499 allowed) r

theorem concrete_g06_local_entry_retains_original_where_meaning_in_each_fit499
    {p : FullProblem} {t : Table} {completed : Nat → Prop}
    {source : Supported p.old.state.core.current.ordinary completed} (support : G06SupportExact498 source t)
    {frame : G06ReadFrame498 p} {allowed : G06FrameAuthority498 p}
    (authority : G06FrameInputExact498 frame allowed)
    {conflict : G06ReadConflict498} {known : G06ConflictKey498 → Prop}
    (conflicts : G06ConflictInputExact498 source conflict known)
    (r : G06Report498) (w : G06FiniteWitness498)
    (yes : checkG06ConcreteEnvelope499 p t frame conflict (.inr r) (.inr w) = true) :
    G06LocalMeaning498 source allowed known r ∧
      ∀ m : I72.Model, Fits p.old.state m → G06OriginalModelEvidence498 m allowed r :=
  g06_envelope_sound_in_every_original_fit_given_exact_correlation499 support authority conflicts
    (original_g06_correlation_has_its_own_exact_finite_nat_reader499 allowed) r w yes

end Yulang.GeneralDeclarativeI65.I72.G06Scope498
