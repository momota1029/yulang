import Yulang.GeneralDeclarativeI65I74G08MixedFrozenFixture521
import Yulang.GeneralDeclarativeI65I74G07MatchRetainedRows509

set_option maxHeartbeats 66000000
set_option maxRecDepth 51000
set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.WholeMerge517.Fixture

open ResidualScope508 (BuiltForest509 replayOriginalForest509 readOriginalEventTable509
  appendExactRows509 decodeRowWrite509 appending_original_target_rows_keeps_all_old_constraints509)
open GeneralDeclarativeWitnessReifiedViews357 (modelViews models_extend)
open GeneralNominalCommonBridge (Assignment)
open GeneralNominalCenteredHeadMatPatternSemantics (eqv_refl)
open CommonNominalFullCarrier (Ty subtype_refl)

def frozenMixedBody521 : LiteralG08Body518 frozenMixedState521 frozenMixedRequest521 :=
  ((readBodyFromFrozenGroups521 (frozenMixedLedger521 true) frozenMixedFrame521
    frozen_mixed_parent_is_a_real_ready_source_declaration521.identified 0 mixedFrozenPackets521).get
    (by decide +kernel)).body

def frozenMixedWhere521 : BuiltForest509 frozenMixedProblem521 frozenMixedBody521.kids :=
  (replayOriginalForest509 (readOriginalEventTable509 frozenMixedPhysicalChildren521)
    frozenMixedBody521.kids literalWhereCode518).get (by decide +kernel)

def frozenMixedR1_521 : RetainedEquation frozenMixedState521 :=
  ⟨frozenMixedRequest521,frozenMixedBody521.frame,⟨0,by decide +kernel⟩,
    frozenMixedBody521.outputs ⟨0,by decide +kernel⟩⟩
def frozenMixedR2_521 : RetainedEquation frozenMixedState521 :=
  ⟨frozenMixedRequest521,frozenMixedBody521.frame,⟨1,by decide +kernel⟩,
    frozenMixedBody521.outputs ⟨1,by decide +kernel⟩⟩

theorem the_original_where_child_contributes_no_extra_rows_to_the_two_distinct_mixed_writes521 :
    literalPlainRootRows518 (p:=frozenMixedProblem521) frozenMixedBody521 frozenMixedWhere521 =
      [frozenMixedR1_521,frozenMixedR2_521] := by
  change frozenMixedBody521.rows ++ (show List (RetainedEquation frozenMixedState521) from
    ResidualScope508.originalForestRows509 frozenMixedWhere521.2) = _
  have no : ResidualScope508.originalForestRows509 frozenMixedWhere521.2 = [] := by
    apply List.eq_nil_of_length_eq_zero
    decide +kernel
  rw [no,List.append_nil]
  unfold LiteralG08Body518.rows
  rw [List.ofFn_succ,List.ofFn_succ,List.ofFn_zero]
  rfl

def frozenMixedAssignment521 (t80 t81 : Ty) : Assignment := fun n =>
  if n = 80 then (t80,Common.rowEmpty)
  else if n = 81 then (t81,Common.rowEmpty)
  else if n ∈ ([20,22,23,61,62,63,64,70] : List Nat) then (.base .bool,Common.rowEmpty)
  else mergeFixtureAssignment517 n

def frozenMixedModel521 (t80 t81 : Ty) : I72.Model :=
  let a := frozenMixedAssignment521 t80 t81
  ⟨a,modelViews frozenMixedCore521.current a,mergeFixtureModel517.nativeSyntax⟩

theorem both_mixed_output_targets_are_independent_in_the_same_old_model_before_the_original_writes521
    (t80 t81 : Ty) : FitsFull frozenMixedProblem521.state (frozenMixedModel521 t80 t81) := by
  apply (fits_iff_fitsFull_liftState frozenMixedState521 _).mp
  refine ⟨models_extend (by decide +kernel) _ ⟨⟨?_,?_⟩,?_⟩,?_⟩
  · intro row mem
    change row ∈ ([] : List (PresenceNormalForm.Atom Nat)) at mem
    cases mem
  · intro row mem
    change row ∈ [(22,20),(20,23),(61,70),(70,62),(63,70),(70,64)] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl <;> exact subtype_refl _
  · intro row mem
    change row ∈ normalizedPlainRows521 at mem
    simp only [normalizedPlainRows521,wholeFixtureRows517,List.take_succ_cons,List.take_zero,
      List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl <;> exact eqv_refl _
  · intro row mem
    change row ∈ [mergeFixtureOrigin517,otherFixtureOrigin517] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl <;> rfl

theorem the_two_original_mixed_rows_read_distinct_source_values_before_the_same_targets_are_applied521
    (t80 t81 : Ty) :
    frozenMixedR1_521.output.receipt.actualEquation (frozenMixedModel521 t80 t81) = some (80,fixtureWholeTy517) ∧
    frozenMixedR2_521.output.receipt.actualEquation (frozenMixedModel521 t80 t81) = some (81,.base .bool) := by
  rw [← ResidualScope508.exact_physical_write_denotes_the_original_typed_row509,
    ← ResidualScope508.exact_physical_write_denotes_the_original_typed_row509]
  have wire1 : (decodeRowWrite509 frozenMixedR1_521).typedRhs = .node 0 [101,30,31,32] [] := by
    apply (ExplicitPick419.eq_wire419 _ _).mp
    decide +kernel
  have wire2 : (decodeRowWrite509 frozenMixedR2_521).typedRhs = .node 0 [32,63,70,64] [] := by
    apply (ExplicitPick419.eq_wire419 _ _).mp
    decide +kernel
  have at80 : (decodeRowWrite509 frozenMixedR1_521).target.target = 80 := by decide +kernel
  have at81 : (decodeRowWrite509 frozenMixedR2_521).target.target = 81 := by decide +kernel
  unfold ResidualScope508.actualWriteEquation509
  rw [wire1,wire2,at80,at81]
  exact ⟨rfl,rfl⟩

def frozenMixedAfter521 :=
  appendExactRows509 frozenMixedProblem521 (literalPlainRootRows518 (p:=frozenMixedProblem521) frozenMixedBody521 frozenMixedWhere521)

theorem the_complete_mixed_tape_with_its_real_where_and_both_original_writes_has_a_shared_postfit521 :
    FitsFull frozenMixedAfter521.state (frozenMixedModel521 fixtureWholeTy517 (.base .bool)) := by
  apply (appending_original_target_rows_keeps_all_old_constraints509 ..).mpr
  refine ⟨both_mixed_output_targets_are_independent_in_the_same_old_model_before_the_original_writes521 _ _,?_⟩
  intro row member
  rw [the_original_where_child_contributes_no_extra_rows_to_the_two_distinct_mixed_writes521] at member
  have actual := the_two_original_mixed_rows_read_distinct_source_values_before_the_same_targets_are_applied521
    fixtureWholeTy517 (.base .bool)
  rcases List.mem_cons.mp member with rfl|rest
  · exact ⟨fixtureWholeTy517,actual.1,eqv_refl _⟩
  · obtain rfl := List.mem_singleton.mp rest
    exact ⟨.base .bool,actual.2,eqv_refl _⟩

end Yulang.GeneralDeclarativeI65.I72.WholeMerge517.Fixture
