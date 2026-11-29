import Yulang.GeneralDeclarativeI65I74G08FrozenGroupBody521
import Yulang.GeneralDeclarativeI65I74G08MixedFrozenFixture521

set_option maxHeartbeats 54000000
set_option maxRecDepth 50000
namespace Yulang.GeneralDeclarativeI65.I72.WholeMerge517
open RetainedFull445 (FullProblem liftProblem)
open SourceSupport502 (SourceLedger502)
open GeneralDeclarativeI65 (AuthoredBodyFrame393)
open GeneralDeclarativePriority321 (RootRecurs)
open OpenTail414 (checkRawDemandCycle496 check_raw_demand_cycle_exact496)

theorem no_original_positive_group_can_hide_a_raw_root_cycle521
    {p : FullProblem} {s : SourceLedger502 p} {f : AuthoredBodyFrame393 p.old.state.core p.old.root}
    {vis i report} (a : G08GroupAtFrame521 s f vis i report) :
      ¬ RootCycle p.old.state p.old.root := by
  cases a with
  | plain _ _ j _ => exact j.rawSafe
  | nominal _ _ j _ => exact j.rawSafe

theorem a_read_positive_body_for_a_nonempty_original_tape_always_retains_true_raw_K2_priority521
    {p : FullProblem} {s : SourceLedger502 p} {f : AuthoredBodyFrame393 p.old.state.core p.old.root}
    {vis reports} (b : BodyFromFrozenGroups521 s f vis reports) :
      ¬ RootCycle p.old.state p.old.root := by
  have first : 0 < reports.length := b.nonempty
  cases b.tape with
  | nil => simp at first
  | cons a _ => exact no_original_positive_group_can_hide_a_raw_root_cycle521 a

theorem a_true_raw_root_cycle_cannot_be_accepted_by_either_fixed_finite_source_route521
    (p : FullProblem) (s : SourceLedger502 p) (bad : RootCycle p.old.state p.old.root)
    (rp : G08PlainReport521) (rn : G08NominalReport521) (wp wn : List Nat) :
    checkFinitePlain521 p s rp wp = false ∧ checkFiniteNominal521 p rn wn = false := by
  constructor <;> apply Bool.eq_false_iff.mpr
  · intro yes
    obtain ⟨j⟩ := (the_finite_plain_clause_is_exact_for_the_fixed_independent_source_without_a_join_row521
      p s rp).mp ⟨wp,yes⟩
    exact j.rawSafe bad
  · intro yes
    obtain ⟨j⟩ := (the_finite_nominal_clause_is_exact_for_the_fixed_independent_original_source521
      p rn).mp ⟨wn,yes⟩
    exact j.rawSafe bad

namespace Fixture
open GeneralDeclarativeHead320 (Equation)
open GeneralDeclarativeWitnessOrigins350 (Table Attached attach support visible_iff)

def mixedCyclicNewRow521 : Equation := ⟨30,.variant 37 (.variable 10)⟩
def cyclicFrozenMixedCore521 : GeneralDeclarativeI65.State :=
  {frozenMixedCore521 with current := {frozenMixedCore521.current with ordinary :=
    {frozenMixedCore521.current.ordinary with equations :=
      frozenMixedCore521.current.ordinary.equations ++ [mixedCyclicNewRow521]}}}
def cyclicFrozenMixedProblem521 : FullProblem :=
  liftProblem ⟨⟨cyclicFrozenMixedCore521,⟨fun _ _ _ _ => none⟩⟩,frozenMixedRequest521⟩

/-- The new raw cycle is pending. The genuinely authorized input rows
are unchanged, so a detector using only the backed ledger would miss it. -/
def cyclicFrozenMixedTable521 : Table :=
  {(frozenMixedTable521 true) with produced :=
    (frozenMixedTable521 true).produced ++ [(mixedCyclicNewRow521,797)]}
def cyclicFrozenMixedAttached521 : Attached cyclicFrozenMixedCore521.current.ordinary cyclicFrozenMixedTable521 :=
  (attach _ _).get (by decide +kernel)
def cyclicFrozenMixedLedger521 : SourceLedger502 cyclicFrozenMixedProblem521 where
  done := (· ∈ cyclicFrozenMixedTable521.released)
  backed := support cyclicFrozenMixedAttached521
  table := cyclicFrozenMixedTable521
  frames := []
  tableAttached := ⟨cyclicFrozenMixedAttached521⟩
  released := by intro _ _; rfl
  visible := fun e => (visible_iff cyclicFrozenMixedAttached521 e).symm

theorem one_pending_raw_cycle_blocks_both_receipts_even_though_the_authorized_views_are_unchanged521 :
    checkRawDemandCycle496 cyclicFrozenMixedCore521.current.ordinary frozenMixedRequest521.demand = true ∧
    checkRawDemandCycle496 frozenMixedCore521.current.ordinary frozenMixedRequest521.demand = false ∧
    GeneralDeclarativeWitnessOrigins350.visible cyclicFrozenMixedTable521 =
      GeneralDeclarativeWitnessOrigins350.visible (frozenMixedTable521 true) ∧
    checkFinitePlain521 cyclicFrozenMixedProblem521 cyclicFrozenMixedLedger521
      normalizedFixedPlainReport521 [30,31,32,0] = false ∧
    checkFiniteNominal521 cyclicFrozenMixedProblem521 mixedNativeReport521 [31,32,61,70,62] = false := by
  decide +kernel

end Fixture
end Yulang.GeneralDeclarativeI65.I72.WholeMerge517
