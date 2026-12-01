import Yulang.GeneralDeclarativeI65I74G08ExactLocalReport517

set_option maxHeartbeats 20000000
namespace Yulang.GeneralDeclarativeI65.I72.WholeMerge517
open RetainedFull445 (FullProblem)
open SourceSupport502 (SourceSupply507 SourceLedger502)
open ResidualScope508 (G07OriginalSplitSourceProducer517 G07Report508 G07Wire508
  closing_the_original_split_source_producer_closes_the_unchanged_frozen_G07_goal517)
open OpenTail414 (check_raw_K2_is_original_RootCycle496)

abbrev EarlierReport517 := Sum Flat481.FlatReport G07Report508
abbrev EarlierWitness517 := Sum Flat481.FlatWitness G07Wire508
abbrev EarlierCheck517 (p : FullProblem) :=
  SourceLedger502 p → EarlierReport517 → EarlierWitness517 → Bool

def extendByLocalPlainWhole517 (p : FullProblem) (old : EarlierCheck517 p)
    (ledger : SourceLedger502 p) :
    Sum EarlierReport517 LocalPlainWholeReport517 →
      Sum EarlierWitness517 LocalPlainWholeWitness517 → Bool
  | .inl r,.inl w => old ledger r w
  | .inr r,.inr w => checkLocalPlainWholeReport517 p.old.state p.old.root r w
  | _,_ => false

/-- This adapter changes no old default. The old G07 path is assumed
complete only under the separately named I-104 premise. The new side
is deliberately a local report, not an election or full G08 closure. -/
theorem local_plain_envelope_preserves_all_old_boolean_results_and_has_its_own_exact_contract517
    (p : FullProblem) (old : EarlierCheck517 p) (s : SourceLedger502 p) :
    (∀ r w, extendByLocalPlainWhole517 p old s (.inl r) (.inl w) = old s r w) ∧
    (∀ r nr w nw, extendByLocalPlainWhole517 p old s (.inl r) (.inr nw) = false ∧
      extendByLocalPlainWhole517 p old s (.inr nr) (.inl w) = false) ∧
    (∀ r, (∃ w, extendByLocalPlainWhole517 p old s (.inr r) (.inr w) = true) ↔
      Nonempty (OriginalPlainWholeJudgment517 p.old.state p.old.root r)) ∧
    (∀ r w, RootCycle p.old.state p.old.root →
      extendByLocalPlainWhole517 p old s (.inr r) (.inr w) = false) := by
  refine ⟨fun _ _ => rfl,fun _ _ _ _ => ⟨rfl,rfl⟩,?_,?_⟩
  · intro r
    exact general_plain_local_report_has_a_witness_iff_it_has_the_original_judgment517 _ _ r
  · intro r w raw
    have root : GeneralDeclarativePriority321.RootRecurs p.old.state.core.current.ordinary p.old.root.demand := by
      have h := (check_raw_K2_is_original_RootCycle496 p).mpr raw
      exact (OpenTail414.check_raw_demand_cycle_exact496 ..).mp h
    change checkLocalPlainWholeReport517 p.old.state p.old.root r w = false
    have h := (OpenTail414.check_raw_demand_cycle_exact496 ..).mpr root
    simp [checkLocalPlainWholeReport517,readExactPlainWhole517,h]

theorem original_G07_assumptions_are_explicit_in_the_combined_legacy_and_local_plain_envelope517
    (source : G07OriginalSplitSourceProducer517) (supply : SourceSupply507) (p : FullProblem) :
    ∃ old : EarlierCheck517 p,
      (∀ s r w, old s (.inl r) (.inl w) = Flat481.check_full_flat p r w) ∧
      (∀ s r, (∃ w, old s (.inr r) (.inr w) = true) ↔ ResidualScope508.ExactResidualReport508 p s r) ∧
      ∀ s r, (∃ w, extendByLocalPlainWhole517 p old s (.inr r) (.inr w) = true) ↔
        Nonempty (OriginalPlainWholeJudgment517 p.old.state p.old.root r) := by
  obtain ⟨old,flat,_,_,_,original⟩ :=
    closing_the_original_split_source_producer_closes_the_unchanged_frozen_G07_goal517 source supply p
  exact ⟨old,flat,fun s r => ⟨fun ⟨w,got⟩ => ((original s r).1 w got).1,(original s r).2⟩,
    fun s => (local_plain_envelope_preserves_all_old_boolean_results_and_has_its_own_exact_contract517 p old s).2.2.1⟩

end Yulang.GeneralDeclarativeI65.I72.WholeMerge517
