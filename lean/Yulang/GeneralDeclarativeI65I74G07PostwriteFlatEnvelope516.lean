import Yulang.GeneralDeclarativeI65I74G07PostwriteEpoch515
import Yulang.GeneralDeclarativeI65I74G07ProposalCatalogue509

set_option maxHeartbeats 18000000
namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open RetainedFull445 (FullProblem)
open SourceSupport502 (SourceLedger502)
open OpenTail414 (check_raw_K2_is_original_RootCycle496)

theorem every_exact_original_report_already_has_meaning_at_its_own_epoch516
    {p : FullProblem} (s : SourceLedger502 p) (r : G07Report508)
    (original : ExactResidualReport508 p s r) : AllFitAtOriginalWriteEpoch515 p s r := by
  cases r with
  | rawRoot => exact fun _ _ => original
  | values k lo hi =>
    have scope := the_raw_and_value_lanes_meet_the_original_contract508 s (.values k lo hi) trivial
    obtain ⟨w,h⟩ := scope.1.mpr original
    exact scope.2 w h
  | selected k lo hi whereKey result =>
    exact the_selected_epoch_meaning_comes_from_the_original_source_report515 s k lo hi whereKey result original

def checkPostwriteFlat516 {p : FullProblem} (s : SourceLedger502 p) (read : ReadActualEvents509 p) :
    Sum Flat481.FlatReport G07Report508 → Sum Flat481.FlatWitness G07Wire508 → Bool
  | .inl r,.inl w => Flat481.check_full_flat p r w
  | .inr .rawRoot,.inr w => checkResidualScope508 s (.inr .rawRoot) (.inr w)
  | .inr (.values k lo hi),.inr w => checkResidualScope508 s (.inr (.values k lo hi)) (.inr w)
  | .inr (.selected k lo hi use r),.inr w =>
    if rawRootBit508 p then false else (proposeFlatWrites509 s read k lo hi use r w).isSome
  | _,_ => false

theorem postwrite_flat_retains_the_old_flat_and_mixed_tag_laws516
    {p : FullProblem} (s : SourceLedger502 p) (read : ReadActualEvents509 p) :
    (∀ r w, checkPostwriteFlat516 s read (.inl r) (.inl w) = Flat481.check_full_flat p r w) ∧
    (∀ r g w v, checkPostwriteFlat516 s read (.inl r) (.inr v) = false ∧
      checkPostwriteFlat516 s read (.inr g) (.inl w) = false) := by
  refine ⟨fun _ _ => rfl, ?_⟩
  intro r g w v
  cases g <;> exact ⟨rfl,rfl⟩

theorem postwrite_flat_reads_the_original_raw_root_iff_and_raw_priority516
    {p : FullProblem} (s : SourceLedger502 p) (read : ReadActualEvents509 p) :
    ((∃ w, checkPostwriteFlat516 s read (.inr .rawRoot) (.inr w) = true) ↔
      RootCycle p.old.state p.old.root) ∧
    (∀ r w, RootCycle p.old.state p.old.root → r ≠ .rawRoot →
      checkPostwriteFlat516 s read (.inr r) (.inr w) = false) := by
  refine ⟨residual_scope_raw_iff_original_root_cycle508 s, ?_⟩
  intro r w cycle other
  cases r with
  | rawRoot => exact False.elim (other rfl)
  | values k lo hi => exact raw_priority_blocks_each_new_nonroot_report508 s (.values k lo hi) w cycle other
  | selected k lo hi use r =>
    have yes : rawRootBit508 p = true := (check_raw_K2_is_original_RootCycle496 p).mpr cycle
    simp [checkPostwriteFlat516,yes]

theorem selected_postwrite_wire_checks_exactly_the_prewrite_addressed_proposals516
    {p : FullProblem} (s : SourceLedger502 p) (read : ReadActualEvents509 p) (k : G07Key508)
    (lo hi : EndpointShape508) (use : G07UseKey508) (r : Checker408.Result) :
    (∃ w, checkPostwriteFlat516 s read (.inr (.selected k lo hi use r)) (.inr w) = true) ↔
    ∃ rows : List (RetainedEquation p.state.base), OriginalCataloguedProposal509 s read k lo hi use r rows := by
  constructor
  · rintro ⟨w,run⟩
    cases raw : rawRootBit508 p with
    | true => simp [checkPostwriteFlat516,raw] at run
    | false =>
      have got : (proposeFlatWrites509 s read k lo hi use r w).isSome = true := by
        simpa [checkPostwriteFlat516,raw] using run
      obtain ⟨rows,h⟩ := Option.isSome_iff_exists.mp got
      exact ⟨rows,(old_nat_fields_can_exactly_propose_unretained_original_writes509 ..).mp ⟨w,h⟩⟩
  · rintro ⟨rows,orig⟩
    have before := an_independent_proposal_is_the_same_original_prewrite_report509 s read k lo hi use r rows orig
    have raw : rawRootBit508 p = false := Bool.eq_false_iff.mpr
      fun b => before.1 ((check_raw_K2_is_original_RootCycle496 p).mp b)
    obtain ⟨w,run⟩ := (old_nat_fields_can_exactly_propose_unretained_original_writes509 ..).mpr orig
    exact ⟨w,by simp [checkPostwriteFlat516,raw,run]⟩

theorem every_accepted_postwrite_wire_is_original_and_meaningful_at_its_fixed_epoch516
    {p : FullProblem} (s : SourceLedger502 p) (read : ReadActualEvents509 p) (r : G07Report508)
    (w : G07Wire508) (run : checkPostwriteFlat516 s read (.inr r) (.inr w) = true) :
    ExactResidualReport508 p s r ∧ AllFitAtOriginalWriteEpoch515 p s r := by
  have before : ExactResidualReport508 p s r := by
    cases r with
    | rawRoot => exact (residual_scope_raw_iff_original_root_cycle508 s).mp ⟨w,run⟩
    | values k lo hi => exact (residual_value_envelope_iff_original_receipt508 s k lo hi).mp ⟨w,run⟩
    | selected k lo hi use r =>
      obtain ⟨rows,orig⟩ := (selected_postwrite_wire_checks_exactly_the_prewrite_addressed_proposals516 ..).mp ⟨w,run⟩
      exact an_independent_proposal_is_the_same_original_prewrite_report509 s read k lo hi use r rows orig
  exact ⟨before,every_exact_original_report_already_has_meaning_at_its_own_epoch516 s r before⟩

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
