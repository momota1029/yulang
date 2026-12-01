import Yulang.GeneralDeclarativeI65I74G10OrdinaryCheckpointBoundary525
import Yulang.GeneralDeclarativeI65I74G08MixedFrozenPostfit521
import Yulang.GeneralDeclarativeI65I74G11ElectedExplicitFrame525

set_option maxHeartbeats 65000000
set_option maxRecDepth 58000
namespace Yulang.GeneralDeclarativeI65.I72.OriginalElection524.Fixture

open WholeMerge517 WholeMerge517.Fixture
open GeneralDeclarativeWitnessDeclaredState357 (observed)
open GeneralDeclarativeHead320 (Equation environment)
open GeneralNominalCenteredHeadMatExpressions (value)
open CommonNominalFullCarrier (Equivalent Ty variant nominal)
open GeneralDictionaryInspectionHeads215 (Tagged tag_subtype tagged_scalar)
open OpenTail414 (checkRawDemandCycle496 check_raw_demand_cycle_exact496)
open RetainedFull445 (FullProblem liftProblem)
open SourceSupport502 (SourceLedger502)
open MergedAmbiguity522 (G09OriginalReader522)

def falseOrdinaryNamedLower525 : Equation := ⟨22,.variant 13 (.nominal 20 [.variable 61])⟩

/-- These are independent source channels in the *existing* model.
Promoting the genuine named view to an ordinary typed equality would
lose a real fitting model, before any G11 output is present. -/
theorem a_genuine_named_view_does_not_entail_the_fabricated_ordinary_observation_equation525
    (t80 t81 : Ty) :
    FitsFull frozenMixedProblem521.state (frozenMixedModel521 t80 t81) ∧
    (frozenMixedModel521 t80 t81).authoredValues 22 = some ⟨13,20,[.inl (.base .bool)]⟩ ∧
    ¬ Equivalent ((frozenMixedModel521 t80 t81).assignment falseOrdinaryNamedLower525.left).1
      (value (environment (frozenMixedModel521 t80 t81).assignment) .actual falseOrdinaryNamedLower525.right) := by
  refine ⟨both_mixed_output_targets_are_independent_in_the_same_old_model_before_the_original_writes521 _ _,rfl,?_⟩
  intro same
  change Equivalent (.base .bool) (variant 13 (nominal 20 [.inl (.base .bool)])) at same
  have named : Tagged (variant 13 (nominal 20 [.inl (.base .bool)])) (.variant 13) := by intro e; rfl
  have impossible := tag_subtype (tagged_scalar .bool) named same.1
  cases impossible

def changedRawOnlyMixedCore525 : GeneralDeclarativeI65.State :=
  {frozenMixedCore521 with current :=
    {frozenMixedCore521.current with ordinary :=
      {frozenMixedCore521.current.ordinary with equations :=
        frozenMixedCore521.current.ordinary.equations ++ [⟨22,.variant 13 (.variable 22)⟩]}}}

def changedRawOnlyMixedProblem525 : FullProblem :=
  liftProblem ⟨⟨changedRawOnlyMixedCore525,⟨fun _ _ _ _ => none⟩⟩,frozenMixedRequest521⟩

theorem raw_K2_changes_on_the_same_named_view_inventory_when_the_actual_raw_root_returns525 :
    changedRawOnlyMixedCore525.current.visible = frozenMixedCore521.current.visible ∧
    checkRawDemandCycle496 frozenMixedCore521.current.ordinary frozenMixedRequest521.demand = false ∧
    checkRawDemandCycle496 changedRawOnlyMixedCore525.current.ordinary frozenMixedRequest521.demand = true := by
  exact ⟨rfl,by decide +kernel,by decide +kernel⟩

theorem even_the_same_declared_views_cannot_bypass_the_returning_raw_root_in_an_explicit_emitter525
    {s : SourceLedger502 changedRawOnlyMixedProblem525} (reader : G09OriginalReader522 s)
    (raw : List Nat) :
    OriginalExplicit525.readSelectedSyntax525 reader (some (.allSafe raw)) = none := by
  apply OriginalExplicit525.source_compilation_cannot_bypass_a_real_raw_K2_even_with_a_claimed_safe_gate525
  exact (check_raw_demand_cycle_exact496 ..).mp
    raw_K2_changes_on_the_same_named_view_inventory_when_the_actual_raw_root_returns525.2.2

end Yulang.GeneralDeclarativeI65.I72.OriginalElection524.Fixture
