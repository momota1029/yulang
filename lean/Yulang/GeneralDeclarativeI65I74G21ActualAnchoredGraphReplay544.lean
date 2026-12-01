import Yulang.GeneralDeclarativeI65I74G21ActualEnforcedAnchorFixture544
import Yulang.GeneralDeclarativeI65I74G21EnforcedAnchorUnionReplay544
import Yulang.GeneralDeclarativeI65I74G21ActualModelDependentRowFixture539

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 24000
set_option maxHeartbeats 1200000
namespace Yulang.G21OriginalKind535.Actual.Cyclic537
open GeneralDeclarativeI65 (State Model Fits)
open Core.PresenceGeneration (TyTerm RowTerm)
open GeneralDeclarativeWitnessDeclaredState357 (AuthoredNominal)
open CommonRoleRegularGraph (Graph Node successors)
open CommonRoleGraphBisimulation (observe View)
open Yulang.QuotientObservation471 (Wire ExactPartition onCycle graphOf classOf projectNode)

def writtenGraphViews544 (r : RowTerm Nat) : List AuthoredNominal :=
  [⟨51,31,9,[.value (.var 42)]⟩,⟨51,31,9,[.value closedValueArrowAnchor544]⟩,
   ⟨52,31,9,[.value (.var 42)]⟩,
   ⟨52,31,9,[.value (.arrow (.base .int) r (.base .int) (.var 7))]⟩]

def anchoredGraphSource544 (r : RowTerm Nat) : State :=
  {sourceWithDifferentRowVertices539 with current :=
    {sourceWithDifferentRowVertices539.current with visible := writtenGraphViews544 r}}

def declaredGraphRows544 (r : RowTerm Nat) : List UnionRowConstraint541 :=
  [(.var 5,.var 13)] ++ unionPairInclusions542 [(.empty,r),(.empty,.var 7)]

def forcedGraphUnion544 : RowTerm Nat := .join (.var 5) (.var 13)
def freeGraphUnion544 : RowTerm Nat := .join (.var 17) (.var 19)

def exactNativeGraphSeed544 : Model :=
  let b := oldFixtureModelWithDifferentRowVertices539 (fun _ => Common.rowEmpty)
  {b with assignment := fun n => (if n = 42 then
    closedValueArrowAnchor544.eval CommonNominalFullCarrier.model b.assignment
    else (b.assignment n).1,(b.assignment n).2)}

theorem the_forced_original_graph_authenticates_all_actual_wires544 :
    checkRowAwareTable539 (anchoredGraphSource544 forcedGraphUnion544) positions537
      differentRowTopology539 differentRowWires539 = true := by decide +kernel

theorem the_free_original_graph_authenticates_all_actual_wires544 :
    checkRowAwareTable539 (anchoredGraphSource544 freeGraphUnion544) positions537
      differentRowTopology539 differentRowWires539 = true := by decide +kernel

theorem both_real_graph_anchor_programs_read_exact_original_rows544 :
    compileEnforcedAnchorUnionFrame544 (anchoredGraphSource544 forcedGraphUnion544) 0 1 0 =
      some (declaredGraphRows544 forcedGraphUnion544,[],actualEnforcedAnchorValues544) ∧
    compileEnforcedAnchorUnionFrame544 (anchoredGraphSource544 freeGraphUnion544) 0 1 0 =
      some (declaredGraphRows544 freeGraphUnion544,[],actualEnforcedAnchorValues544) :=
  ⟨rfl,rfl⟩

theorem the_new_real_anchor_does_not_replace_original_graph_native_syntax544 (r : RowTerm Nat) :
    MixedVisibleSeed544 (anchoredGraphSource544 r) [] actualEnforcedAnchorValues544 exactNativeGraphSeed544 := by
  let old := oldFixtureModelWithDifferentRowVertices539 (fun _ => Common.rowEmpty)
  have oldFit := any_allowed_rich_row_assignment_preserves_a_full_old_fitting_model_here539
    (fun _ => Common.rowEmpty) (Common.rowLe_refl _)
  refine ⟨⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,oldFit.2⟩,?_⟩
  · intro _ no
    cases no
  · intro _ no
    cases no
  · intro eq h
    change eq ∈ [sameNumberRaw537,secondNominalWithDifferentRow539,rawLeaf] at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl
    · exact existing_kernel_recursive_block_is_equivalent_to_its_one_step_unfolding537
    · exact existing_kernel_recursive_block_is_equivalent_to_its_one_step_unfolding537
    · exact ⟨CommonNominalFullCarrier.subtype_refl _,CommonNominalFullCarrier.subtype_refl _⟩
  · intro _ no
    cases no
  · intro p pm
    change p ∈ [(.var 42,closedValueArrowAnchor544)] at pm
    obtain rfl := List.mem_singleton.mp pm
    rfl

def anchoredGraph544 (r : RowTerm Nat) : Graph 6 :=
  rowAwareGraph539 differentRowTopology539 (originalUnionColors542 (declaredGraphRows544 r) differentRowTopology539)

def forcedOriginalGraphWire544 : Wire 6 4 :=
  ⟨#v[0,0,1,1,2,3],#v[.nominal 9 [1,0,2,3],.scalar 13,.scalar 20,
    .scalar (groundColorCode537 (.valueBase .int))]⟩

def freeOriginalGraphWire544 : Wire 6 6 :=
  ⟨#v[0,1,2,3,4,5],#v[.nominal 9 [2,1,4,5],.nominal 9 [3,1,4,5],
    .scalar 13,.scalar 21,.scalar 20,.scalar (groundColorCode537 (.valueBase .int))]⟩

private theorem exact_from_explicit_depth_two544 {g : Graph n} {w : Wire n k}
    (closed : ∀ i, g i ≠ .unresolved)
    (surj : ∀ j, ∃ i, classOf w i = j)
    (adj : ∀ i, graphOf w (classOf w i) = projectNode (classOf w) (g i))
    (depth : ∀ i j, observe (graphOf w) 2 i = observe (graphOf w) 2 j → i = j) :
    ExactPartition g w :=
  ⟨closed,surj,adj,fun i j h => depth i j (h 2)⟩

def concreteGraph544 (c₅ c₁₃ : Nat) : Graph 6 :=
  fun i => (#v[.nominal 9 [2,1,4,5],.nominal 9 [3,1,4,5],
    .scalar c₅,.scalar c₁₃,.scalar 20,.scalar (groundColorCode537 (.valueBase .int))] :
      Vector (Node 6) 6).get i

theorem verified_source_table_has_the_expected_forced_and_optional_effect_colors544 :
    anchoredGraph544 forcedGraphUnion544 = concreteGraph544 13 13 ∧
      anchoredGraph544 freeGraphUnion544 = concreteGraph544 13 21 := by
  constructor <;> apply funext
  all_goals decide

private def localGraphObservationCode544 : View → Nat
  | .scalar c => c
  | .nominal _ (.scalar c :: _) => 1000+c
  | _ => 100

theorem forced_anchor_has_an_explicit_exact_original_graph_partition544 :
    ExactPartition (anchoredGraph544 forcedGraphUnion544) forcedOriginalGraphWire544 := by
  rw [verified_source_table_has_the_expected_forced_and_optional_effect_colors544.1]
  apply exact_from_explicit_depth_two544
  · decide
  · decide
  · decide
  · have unique : ∀ i j : Fin 4,
        localGraphObservationCode544 (observe (graphOf forcedOriginalGraphWire544) 2 i) =
        localGraphObservationCode544 (observe (graphOf forcedOriginalGraphWire544) 2 j) → i = j := by decide
    exact fun i j eq => unique i j (congrArg localGraphObservationCode544 eq)

theorem free_anchor_has_an_explicit_exact_original_graph_partition544 :
    ExactPartition (anchoredGraph544 freeGraphUnion544) freeOriginalGraphWire544 := by
  rw [verified_source_table_has_the_expected_forced_and_optional_effect_colors544.2]
  apply exact_from_explicit_depth_two544
  · decide
  · decide
  · decide
  · have unique : ∀ i j : Fin 6,
        localGraphObservationCode544 (observe (graphOf freeOriginalGraphWire544) 2 i) =
        localGraphObservationCode544 (observe (graphOf freeOriginalGraphWire544) 2 j) → i = j := by decide
    exact fun i j eq => unique i j (congrArg localGraphObservationCode544 eq)

private theorem replay_lifts_the_explicit_semantic_answer544
    {s : State} {proofPos : GeneralDeclarativeI65.I72.ObservationAlternatives473.Positions p}
    {table : RowAwareTable539 n} {wires : Fin n → RowAwareNodeWire539 p n}
    {i j ix : Nat} {cs kept values} {root : Fin n} {partition : Wire n k} {answer : Bool}
    (read : compileEnforcedAnchorUnionFrame544 s i j ix = some (cs,kept,values))
    (source : checkRowAwareTable539 s proofPos table wires = true)
    (good : QuotientObservation471.replay (rowAwareGraph539 table (originalUnionColors542 cs table)) root partition =
      some answer) :
    replayEnforcedAnchorUnionOriginal544 s i j ix proofPos table wires root partition = some answer := by
  unfold replayEnforcedAnchorUnionOriginal544
  rw [read]
  change replayRowAwareTable539 s proofPos table wires (originalUnionColors542 cs table) root partition = _
  unfold replayRowAwareTable539
  rw [source]
  exact good

private theorem forced_wire_has_a_direct_return544 :
    onCycle (graphOf forcedOriginalGraphWire544) (classOf forcedOriginalGraphWire544 0) := by
  refine ⟨0,?_,?_⟩
  · decide
  · exact FiniteWorklist.Path.nil _

private theorem free_wire_has_no_return544 :
    ¬ onCycle (graphOf freeOriginalGraphWire544) (classOf freeOriginalGraphWire544 0) := by
  intro ⟨child,edge,path⟩
  let g := graphOf freeOriginalGraphWire544
  have root : classOf freeOriginalGraphWire544 0 = 0 := rfl
  rw [root] at edge path
  let seen : List (Fin 6) := [1,2,3,4,5]
  have first : ∀ i ∈ successors g 0, i ∈ seen := by decide
  have close : ∀ i ∈ seen, ∀ j ∈ successors g i, j ∈ seen := by decide
  have endBad := FiniteWorklist.closed_path (successors g) seen close path (first _ edge)
  exact (by decide : (0 : Fin 6) ∉ seen) endBad

theorem actual_anchor_value_controls_whether_a_written_graph_certificate_returns544 :
    replayEnforcedAnchorUnionOriginal544 (anchoredGraphSource544 forcedGraphUnion544) 0 1 0
      positions537 differentRowTopology539 differentRowWires539 0 forcedOriginalGraphWire544 = some true ∧
    replayEnforcedAnchorUnionOriginal544 (anchoredGraphSource544 freeGraphUnion544) 0 1 0
      positions537 differentRowTopology539 differentRowWires539 0 freeOriginalGraphWire544 = some false := by
  constructor
  · exact replay_lifts_the_explicit_semantic_answer544
      both_real_graph_anchor_programs_read_exact_original_rows544.1
      the_forced_original_graph_authenticates_all_actual_wires544
      (QuotientObservation471.positive_replay_exact.mpr
        ⟨forced_anchor_has_an_explicit_exact_original_graph_partition544,forced_wire_has_a_direct_return544⟩)
  · exact replay_lifts_the_explicit_semantic_answer544
      both_real_graph_anchor_programs_read_exact_original_rows544.2
      the_free_original_graph_authenticates_all_actual_wires544
      (QuotientObservation471.safe_replay_exact.mpr
        ⟨free_anchor_has_an_explicit_exact_original_graph_partition544,free_wire_has_no_return544⟩)

theorem the_negative_enforced_anchor_graph_certificate_constructs_a_genuine_old_no_return_model544 :
    let s := anchoredGraphSource544 freeGraphUnion544
    let cs := declaredGraphRows544 freeGraphUnion544
    let m := selectedEnforcedAnchorUnionFit544 s exactNativeGraphSeed544 cs (knownRowNames539 differentRowTopology539)
    Fits s m ∧ ¬ ReturnsInInterpretedRows539 differentRowTopology539 (originalUnionColors542 cs differentRowTopology539)
      (RowsOfOldModel539 m) 0 :=
  enforced_anchor_value_negative_certificate_constructs_one_actual_no_return_fit544
    both_real_graph_anchor_programs_read_exact_original_rows544.2
    (the_new_real_anchor_does_not_replace_original_graph_native_syntax544 _)
    the_free_original_graph_authenticates_all_actual_wires544 _
    actual_anchor_value_controls_whether_a_written_graph_certificate_returns544.2

end Yulang.G21OriginalKind535.Actual.Cyclic537
