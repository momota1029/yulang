import Yulang.GeneralDeclarativeI65I74G21FixedGraphBlockingBatches545

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535.FixedEffect545
open GeneralDeclarativeI65 (State Model Fits)
open GeneralDeclarativeI65.I72.ObservationAlternatives473 (Positions)
open Common (Occurrence)

def noReturnBatches (topology : RowAwareTable539 n) (root : Fin n) :=
  chooseBatches (graphReturnBlocks topology root)

def blocksAllInOne (s : State) (table : List (List Occurrence)) (qs : List SourceQuery) : Bool :=
  answerCapturedJoint s table qs == some true

def checkedNoReturnAtOneFit (s : State) (table : List (List Occurrence)) (pos : Positions p)
    (topology : RowAwareTable539 n) (wire : Fin n → RowAwareNodeWire539 p n) (root : Fin n) : Option Bool :=
  if answerCaptured s table (.empty,.empty) = some .implied ∧
     checkRowAwareTable539 s pos topology wire = true then
    some ((noReturnBatches topology root).any (blocksAllInOne s table))
  else none

def materializeGraphNoReturn (s : State) (seed : Model) (table : List (List Occurrence)) (pos : Positions p)
    (topology : RowAwareTable539 n) (wire : Fin n → RowAwareNodeWire539 p n) (root : Fin n) : Option Model := do
  if answerCaptured s table (.empty,.empty) = some .implied ∧
     checkRowAwareTable539 s pos topology wire = true then
     let qs ← (noReturnBatches topology root).find? (blocksAllInOne s table)
     materializeCapturedJoint s seed table qs
  else none

theorem fixed_captured_graph_has_an_actual_no_return_fit_iff_joint_blocking_check_succeeds
    {s : State} {seed : Model} {k : CapturedArrow} {cs kept} {table}
    {pos : Positions p} {topology : RowAwareTable539 n} {wire : Fin n → RowAwareNodeWire539 p n}
    (data : capturedFrameData s = some (k,cs,kept))
    (cap : k.assigns seed.assignment (supportRows table))
    (seedOk : Fits (retainedValueSeedFrame543 s kept) seed)
    (live : ∃ m, ScopedFit s seed m)
    (atSource : checkRowAwareTable539 s pos topology wire = true) (root : Fin n) :
    checkedNoReturnAtOneFit s table pos topology wire root = some true ↔
      ∃ m, ScopedFit s seed m ∧ ¬ ReturnsInInterpretedRows539 topology (fun _ => 0) (RowsOfOldModel539 m) root := by
  have yes := (every_scoped_captured_answer_has_the_original_source_fit_and_refutation_meaning
    data cap seedOk (.empty,.empty)).2.1.mpr ⟨live,fun _ _ => Common.rowLe_refl _⟩
  have kinds := authentic_row_aware_topology_preserves_every_child_kind539 atSource
  have computed : checkedNoReturnAtOneFit s table pos topology wire root =
      some ((noReturnBatches topology root).any (blocksAllInOne s table)) := by
    unfold checkedNoReturnAtOneFit
    rw [ite_eq_left ⟨yes,atSource⟩]
  simp only [computed,Option.some.injEq,List.any_eq_true,blocksAllInOne,beq_iff_eq]
  constructor
  · rintro ⟨qs,listed,found⟩
    obtain ⟨m,hm,blocks⟩ := (a_captured_batch_refutation_is_exactly_one_actual_original_model_refuting_every_query
      data cap seedOk qs).mp found
    exact ⟨m,hm,(one_model_has_no_return_exactly_when_it_blocks_each_viable_endpoint kinds m root).mpr
      ((selecting_a_negative_inclusion_per_reachable_endpoint_is_exact m _).mp ⟨qs,listed,blocks⟩)⟩
  · rintro ⟨m,hm,no⟩
    obtain ⟨qs,listed,neg⟩ := (selecting_a_negative_inclusion_per_reachable_endpoint_is_exact m _).mpr
      ((one_model_has_no_return_exactly_when_it_blocks_each_viable_endpoint kinds m root).mp no)
    exact ⟨qs,listed,(a_captured_batch_refutation_is_exactly_one_actual_original_model_refuting_every_query
      data cap seedOk qs).mpr ⟨m,hm,neg⟩⟩

theorem fixed_graph_negative_evidence_materializes_a_scoped_original_model_and_keeps_native_syntax
    {s : State} {seed out : Model} {k : CapturedArrow} {cs kept} {table}
    {pos : Positions p} {topology : RowAwareTable539 n} {wire : Fin n → RowAwareNodeWire539 p n} {root : Fin n}
    (data : capturedFrameData s = some (k,cs,kept))
    (cap : k.assigns seed.assignment (supportRows table))
    (seedOk : Fits (retainedValueSeedFrame543 s kept) seed)
    (got : materializeGraphNoReturn s seed table pos topology wire root = some out) :
    ScopedFit s seed out ∧ out.nativeSyntax = seed.nativeSyntax ∧
      ¬ ReturnsInInterpretedRows539 topology (fun _ => 0) (RowsOfOldModel539 out) root := by
  unfold materializeGraphNoReturn at got
  split at got
  · rename_i valid
    obtain ⟨qs,found,made⟩ := Option.bind_eq_some_iff.mp got
    have present := List.mem_of_find?_eq_some found
    have source := authentic_row_aware_topology_preserves_every_child_kind539 valid.2
    obtain ⟨f,nativeEq,neg⟩ := materialized_captured_batch_counterfit_keeps_all_original_values_and_native_syntax
      data cap seedOk made
    exact ⟨f,nativeEq,(one_model_has_no_return_exactly_when_it_blocks_each_viable_endpoint source out root).mpr
      ((selecting_a_negative_inclusion_per_reachable_endpoint_is_exact out _).mp ⟨qs,present,neg⟩)⟩
  · cases got

theorem every_checked_graph_no_return_sign_has_executable_evidence
    {s : State} {seed : Model} {k : CapturedArrow} {cs kept} {table}
    {pos : Positions p} {topology : RowAwareTable539 n} {wire : Fin n → RowAwareNodeWire539 p n} {root : Fin n}
    (data : capturedFrameData s = some (k,cs,kept))
    (yes : checkedNoReturnAtOneFit s table pos topology wire root = some true) :
    ∃ out, materializeGraphNoReturn s seed table pos topology wire root = some out := by
  unfold checkedNoReturnAtOneFit at yes
  split at yes
  · rename_i valid
    have works := Option.some.inj yes
    obtain ⟨qs,mem,found⟩ := List.any_eq_true.mp works
    have has : ∃ selected, (noReturnBatches topology root).find? (blocksAllInOne s table) = some selected := by
      cases read : (noReturnBatches topology root).find? (blocksAllInOne s table) with
      | none => exact False.elim (List.find?_eq_none.mp read qs mem found)
      | some chosen => exact ⟨chosen,rfl⟩
    obtain ⟨sel,read⟩ := has
    have test := List.find?_some (p := blocksAllInOne s table) read
    have ans : answerCapturedJoint s table sel = some true := beq_iff_eq.mp test
    obtain ⟨out,made⟩ := every_true_captured_batch_refutation_can_materialize_one_original_row_model (seed := seed) data ans
    refine ⟨out,?_⟩
    unfold materializeGraphNoReturn
    rw [ite_eq_left valid,read]
    exact made
  · cases yes

end Yulang.G21OriginalKind535.FixedEffect545
