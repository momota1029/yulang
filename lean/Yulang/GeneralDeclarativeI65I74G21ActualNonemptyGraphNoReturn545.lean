import Yulang.GeneralDeclarativeI65I74G21CapturedActualGraphNoReturn545
import Yulang.GeneralDeclarativeI65I74G21ActualAnchoredGraphReplay544
import Yulang.GeneralDeclarativeI65I74G21OneOccurrenceNoSeparator545

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 24000
set_option maxHeartbeats 7000000
namespace Yulang.G21OriginalKind535.FixedEffect545
open Core.PresenceGeneration (RowTerm)
open GeneralDeclarativeI65 (State Model Fits)
open Yulang.G21OriginalKind535.Actual
open Yulang.G21OriginalKind535.Actual.Cyclic537

def literalCapture (u v : Nat) : CapturedArrow := ⟨51,31,9,42,.base .int,.base .int,.var u,.var v⟩

def capturedOriginalGraphState (u v : Nat) : State :=
  {sourceWithDifferentRowVertices539 with current := {sourceWithDifferentRowVertices539.current with
    visible := (literalCapture u v).views}}

def equalAnchorTable : List (List Common.Occurrence) := [[anchorPoint],[anchorPoint]]
def graphCaptureSeed : Model :=
  let b := exactNativeGraphSeed544
  {b with assignment := fun n => (if n = 42 then CommonNominalFullCarrier.arrow (.base .int)
    (supportRows equalAnchorTable 0) (.base .int) (supportRows equalAnchorTable 1)
    else (b.assignment n).1,(b.assignment n).2)}

def originalFixedGraphRows : List UnionRowConstraint541 := [(.var 5,.var 13)]

theorem captured_graph_reads_its_actual_value_and_row_state (u v : Nat) :
    capturedFrameData (capturedOriginalGraphState u v) =
      some (literalCapture u v,originalFixedGraphRows,[]) ∧
    (literalCapture u v).assigns graphCaptureSeed.assignment (supportRows equalAnchorTable) :=
  ⟨rfl,rfl⟩

theorem the_old_recursive_source_seed_retains_its_original_native_conditions (u v : Nat) :
    Fits (retainedValueSeedFrame543 (capturedOriginalGraphState u v) []) graphCaptureSeed := by
  have old := the_new_real_anchor_does_not_replace_original_graph_native_syntax544 forcedGraphUnion544
  refine ⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,old.1.2⟩
  · intro _ bad
    cases bad
  · intro _ bad
    cases bad
  · intro eq h
    change eq ∈ [sameNumberRaw537,secondNominalWithDifferentRow539,rawLeaf] at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl
    · exact existing_kernel_recursive_block_is_equivalent_to_its_one_step_unfolding537
    · exact existing_kernel_recursive_block_is_equivalent_to_its_one_step_unfolding537
    · exact ⟨CommonNominalFullCarrier.subtype_refl _,CommonNominalFullCarrier.subtype_refl _⟩
  · intro _ bad
    cases bad

theorem both_real_natively_typed_graphs_use_the_original_wiring :
    checkRowAwareTable539 (capturedOriginalGraphState 5 13) positions537 differentRowTopology539 differentRowWires539 = true ∧
    checkRowAwareTable539 (capturedOriginalGraphState 7 19) positions537 differentRowTopology539 differentRowWires539 = true :=
  ⟨by decide +kernel,by decide +kernel⟩

theorem executable_no_return_distinguishes_the_two_actual_original_sources_with_one_nonempty_value_seed :
    checkedNoReturnAtOneFit (capturedOriginalGraphState 5 13) equalAnchorTable positions537
       differentRowTopology539 differentRowWires539 0 = some false ∧
    checkedNoReturnAtOneFit (capturedOriginalGraphState 7 19) equalAnchorTable positions537
       differentRowTopology539 differentRowWires539 0 = some true := by
  unfold checkedNoReturnAtOneFit
  rw [both_real_natively_typed_graphs_use_the_original_wiring.1,both_real_natively_typed_graphs_use_the_original_wiring.2]
  decide

theorem the_true_no_return_sign_materializes_one_actual_old_model_with_its_nonempty_captured_payload :
    ∃ m, materializeGraphNoReturn (capturedOriginalGraphState 7 19) graphCaptureSeed equalAnchorTable
       positions537 differentRowTopology539 differentRowWires539 0 = some m ∧
      ScopedFit (capturedOriginalGraphState 7 19) graphCaptureSeed m ∧
      m.nativeSyntax = graphCaptureSeed.nativeSyntax ∧
      ¬ ReturnsInInterpretedRows539 differentRowTopology539 (fun _ => 0) (RowsOfOldModel539 m) 0 := by
  have raw := captured_graph_reads_its_actual_value_and_row_state 7 19
  obtain ⟨m,made⟩ := every_checked_graph_no_return_sign_has_executable_evidence (seed := graphCaptureSeed)
    raw.1 executable_no_return_distinguishes_the_two_actual_original_sources_with_one_nonempty_value_seed.2
  exact ⟨m,made,fixed_graph_negative_evidence_materializes_a_scoped_original_model_and_keeps_native_syntax
    raw.1 raw.2 (the_old_recursive_source_seed_retains_its_original_native_conditions 7 19) made⟩

end Yulang.G21OriginalKind535.FixedEffect545
