import Yulang.GeneralDeclarativeI65I74G07C410FoldPreservesModels511
import Yulang.GeneralDeclarativeI65I74G07C415SourceFixture511

set_option maxHeartbeats 18000000

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508

open GeneralDeclarativeHead320 (Models)
open GeneralNominalCommonBridge (Assignment)
open CommonNominalFullCarrier (subtype_refl)
open List410 (checkExactEscape)
open OpenTail414 (checkRawSiteCycle496 check_raw_site_cycle_exact496)

namespace HybridRankFixture511

/-- This is explicitly a raw-input test, not a well-formed typed
constructor application. Scalar with a written child decodes a raw
edge, while its ordinary value is the existing malformed default. -/
def actualHybridRaw511 : Raw511 :=
  ⟨⟨[],[(0,1),(2,3)]⟩,[⟨1,.variable 2⟩,⟨3,.variable 0⟩,
    ⟨0,.primitive (.scalar .int) [.variable 1]⟩]⟩

def actualHybridAssignment511 : Assignment := fun _ => (.bottom,Common.rowEmpty)

theorem original_and_folded_raw_counterexample_share_a_real_ordinary_model511 :
    Models actualHybridRaw511 actualHybridAssignment511 ∧
    Models (foldFlatRowsIntoBounds511 actualHybridRaw511) actualHybridAssignment511 := by
  have fit : Models actualHybridRaw511 actualHybridAssignment511 := by
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro a seen
      cases seen
    · intro _ _
      exact subtype_refl _
    · intro e seen
      change e ∈ [⟨1,.variable 2⟩,⟨3,.variable 0⟩,
        ⟨0,.primitive (.scalar .int) [.variable 1]⟩] at seen
      simp only [List.mem_cons,List.not_mem_nil,or_false] at seen
      rcases seen with rfl|rfl|rfl <;> exact ⟨subtype_refl _,subtype_refl _⟩
  exact ⟨fit,(folded_bookkeeping_changes_neither_ordinary_equations_nor_fitting_assignments511 ..).2.mpr fit⟩

theorem raw_alias_cycle_can_change_when_folding_even_though_ordinary_models_do_not511 :
    checkRawSiteCycle496 actualHybridRaw511 0 = false ∧
      checkRawSiteCycle496 (foldFlatRowsIntoBounds511 actualHybridRaw511) 0 = true := by decide +kernel

theorem the_old_rank_witness_cannot_cover_every_exact_raw_safe_original_state511 :
    (¬ GeneralDeclarativeK2Alias321.AliasCycle actualHybridRaw511
      (GeneralDeclarativeGraphRows321.observed actualHybridRaw511) 0) ∧
      ¬∃ w, checkExactEscape actualHybridRaw511 0 w = true := by
  refine ⟨(existing_raw_site_test_is_clear_exactly_without_the_original_cycle511 ..).mp
    raw_alias_cycle_can_change_when_folding_even_though_ordinary_models_do_not511.1,?_⟩
  intro w
  exact ((an_old_C410_witness_exists_exactly_for_no_cycle_in_the_folded_rank_graph511 ..).mp w)
    ((check_raw_site_cycle_exact496 ..).mp
      raw_alias_cycle_can_change_when_folding_even_though_ordinary_models_do_not511.2)

open LegacyFixture511

def sameClosedSourceWithExtraRawProofOrder511 : Raw511 :=
  ⟨⟨[],[(0,1),(4,5)]⟩,ordinary.equations ++ [⟨1,.variable 4⟩,⟨5,.variable 0⟩]⟩

def exactClosedCandidateWithRankGap511 : Checker408.Problem :=
  (build [parent,child] sameClosedSourceWithExtraRawProofOrder511).get (by decide +kernel)

theorem a_two_field_closed_shape_can_be_read_without_any_old_root_rank_witness511 :
    (deriveClosedSourceReport511 exactClosedCandidateWithRankGap511).isSome = true ∧
      ¬∃ w, checkExactEscape sameClosedSourceWithExtraRawProofOrder511 0 w = true := by
  refine ⟨by decide +kernel,?_⟩
  intro w
  have folded : GeneralDeclarativeK2Alias321.AliasCycle (foldFlatRowsIntoBounds511 sameClosedSourceWithExtraRawProofOrder511)
      (GeneralDeclarativeGraphRows321.observed (foldFlatRowsIntoBounds511 sameClosedSourceWithExtraRawProofOrder511)) 0 :=
    (check_raw_site_cycle_exact496 ..).mp (by decide +kernel)
  exact (an_old_C410_witness_exists_exactly_for_no_cycle_in_the_folded_rank_graph511 ..).mp w folded

end HybridRankFixture511

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
