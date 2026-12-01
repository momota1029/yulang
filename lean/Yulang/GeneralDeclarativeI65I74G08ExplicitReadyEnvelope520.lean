import Yulang.GeneralDeclarativeI65I74G08ExactReadyMixedReport520
import Yulang.GeneralDeclarativeI65I74G08LocalEnvelope517

set_option maxHeartbeats 30000000
namespace Yulang.GeneralDeclarativeI65.I72.WholeMerge517

open RetainedFull445 (FullProblem)
open SourceSupport502 (SourceLedger502 SourceSupply507)
open CandidateTape485
open PreparedDeclarations463 (CheckedTable)
open ObservationAlternatives473 (Positions)
open TypedRootSafety482 (AllRootSafe)
open LiteralVisits473 (GuardedObservationInput)
open ResidualScope508 (ReadActualEvents509 ForestCode509 ExactResidualReport508 G07OriginalSplitSourceProducer517)

abbrev LegacyOrReadyReport520 := Sum EarlierReport517 Checker408.Result
abbrev LegacyOrReadyWire520 (n : Nat) := Sum EarlierWitness517 (G05SignedReceipt489 n × ForestCode509)

/-- The lane is written explicitly, not inferred from any failed check.
In particular this is not the old selector's new default. -/
def checkExplicitReadyEnvelope520 {p : FullProblem} (old : EarlierCheck517 p) (s : SourceLedger502 p)
    (inputs : OriginalAssessmentInput520 p (PlainSourceRows518 s)) (children : ReadActualEvents509 p)
    {n : Nat} (gd : CheckedTable p.old.state.core.current) (pos : Positions n)
    (rel : List (Fin n × Fin n)) (coords : List (Fin n)) (allow : Nat → CandidateVisitKey485 n → Bool) :
    LegacyOrReadyReport520 → LegacyOrReadyWire520 n → Bool
  | .inl original,.inl wire => old s original wire
  | .inr report,.inr (receipt,whereProof) =>
    checkReadyGuardedPlainReport520 s inputs children gd pos rel coords allow receipt report whereProof
  | _,_ => false

theorem the_explicit_ready_lane_never_retries_an_old_result_or_cross_reads_a_witness520
    {p : FullProblem} (old : EarlierCheck517 p) (s : SourceLedger502 p)
    (inputs : OriginalAssessmentInput520 p (PlainSourceRows518 s)) (children : ReadActualEvents509 p)
    {n : Nat} (gd : CheckedTable p.old.state.core.current) (pos : Positions n)
    (rel : List (Fin n × Fin n)) (coords : List (Fin n)) (allow : Nat → CandidateVisitKey485 n → Bool)
    (o : EarlierReport517) (ow : EarlierWitness517) (r : Checker408.Result)
    (rw : G05SignedReceipt489 n × ForestCode509) :
    checkExplicitReadyEnvelope520 old s inputs children gd pos rel coords allow (.inl o) (.inl ow) = old s o ow ∧
    checkExplicitReadyEnvelope520 old s inputs children gd pos rel coords allow (.inl o) (.inr rw) = false ∧
    checkExplicitReadyEnvelope520 old s inputs children gd pos rel coords allow (.inr r) (.inl ow) = false := by
  exact ⟨rfl,rfl,rfl⟩

theorem the_legacy_residual_promises_still_require_the_named_unclosed_G07_source_producer520
    (missing : G07OriginalSplitSourceProducer517) (supply : SourceSupply507)
    (p : FullProblem) (s : SourceLedger502 p)
    (inputs : OriginalAssessmentInput520 p (PlainSourceRows518 s)) (children : ReadActualEvents509 p)
    {n : Nat} (gd : CheckedTable p.old.state.core.current) (pos : Positions n)
    (rel : List (Fin n × Fin n)) (coords : List (Fin n)) (allow : Nat → CandidateVisitKey485 n → Bool) :
    ∃ old : EarlierCheck517 p,
      (∀ r w, checkExplicitReadyEnvelope520 old s inputs children gd pos rel coords allow
        (.inl (.inl r)) (.inl (.inl w)) = Flat481.check_full_flat p r w) ∧
      (∀ r, (∃ w, checkExplicitReadyEnvelope520 old s inputs children gd pos rel coords allow
        (.inl (.inr r)) (.inl (.inr w)) = true) ↔ ExactResidualReport508 p s r) := by
  obtain ⟨old,flat,residual,_⟩ :=
    original_G07_assumptions_are_explicit_in_the_combined_legacy_and_local_plain_envelope517 missing supply p
  exact ⟨old,flat s,residual s⟩

theorem on_checked_geometry_the_ready_side_of_the_explicit_envelope_has_the_original_finite_judgment520
    {p : FullProblem} (old : EarlierCheck517 p) (s : SourceLedger502 p)
    (inputs : OriginalAssessmentInput520 p (PlainSourceRows518 s)) (children : ReadActualEvents509 p)
    {n : Nat} (gd : CheckedTable p.old.state.core.current) (pos : Positions n)
    (rel : List (Fin n × Fin n)) (coords : List (Fin n))
    (allow : Nat → CandidateVisitKey485 n → Bool)
    (Authorized : Nat → CandidateVisitKey485 n → Prop)
    (law : ∀ o k, allow o k = true ↔ Authorized o k)
    (nonempty : coords ≠ [])
    (safe : AllRootSafe p.old.state.core pos (p.old.root.demand.arguments.map (·.lower)) coords)
    (guards : ∀ j ∈ coords, GuardedObservationInput p.old.state.core pos rel j)
    (starts : ∀ i : Fin (visible485 p).length, ∀ a j, coords[a]? = some j →
      Nonempty (OriginalOpenStart519 p gd pos i.val a j))
    (r : Checker408.Result) :
    (∃ receipt whereCode, produceOpenSignedReceipt519 p gd pos rel allow = some (coords,receipt) ∧
      checkExplicitReadyEnvelope520 old s inputs children gd pos rel coords allow
        (.inr r) (.inr (receipt,whereCode)) = true) ↔
      Nonempty (LiteralReadyMixedReport520 s inputs children gd pos rel coords Authorized r) :=
  ready_mixed_report_is_exactly_the_independent_source_judgment_on_the_checked_geometry520
    s inputs children gd pos rel coords allow Authorized law nonempty safe guards starts r

end Yulang.GeneralDeclarativeI65.I72.WholeMerge517
